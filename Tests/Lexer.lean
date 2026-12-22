import NixLean.Syntax.Lexer

open NixLean

private inductive Mode where
  | check | reference | scans | strings | range | optimized

private structure Counts where
  files : Nat := 0
  bytes : Nat := 0
  tokens : Nat := 0
  diagnostics : Nat := 0
  punctuation : Nat := 0
  candidates : Nat := 0
  pairs : Nat := 0
  identifiers : Nat := 0
  distinct : Nat := 0
  fragments : Nat := 0
  fragmentBytes : Nat := 0
  sameLine : Nat := 0

/-- Preserve even the representation of zero and the exact binary64 rounding. -/
private def sameKind (a b : TokenKind) : Bool :=
  match a, b with
  | .decimal x, .decimal y => x.toBits == y.toBits
  | x, y => x == y

private abbrev Result := Except Diagnostic (Array Token)

private def compareTokens (name : String) (ref got : Result) : IO Unit := do
  match ref, got with
  | .ok xs, .ok ys =>
    unless xs.size == ys.size do
      throw (IO.userError s!"{name} token counts {xs.size} and {ys.size}")
    for x in xs, y in ys, i in [0:xs.size] do
      unless x.pos == y.pos && sameKind x.kind y.kind do
        throw (IO.userError s!"{name} token {i}\nreference {repr x}\noptimized {repr y}")
  | .error a, .error b =>
    unless a.pos == b.pos && a.category == b.category && a.message == b.message do
      throw (IO.userError s!"{name}\nreference {a}\noptimized {b}")
  | .error d, .ok _ => throw (IO.userError s!"{name} only reference failed with {d}")
  | .ok _, .error d => throw (IO.userError s!"{name} only optimized failed with {d}")

/-- Isolate the byte reader, single-cursor scan and shared prefix from
    the smaller change to punctuation construction. -/
private def scans (s name : String) : Result :=
  Lexer.lexWith Lexer.Scan.read Lexer.Scan.skip
    (Lexer.Scan.original Lexer.Scan.read Lexer.Scan.singleReference) Lexer.Scan.fused s name

/-- Count sites targeted by this change on the checked stream only.
    Unique spellings are counted within each file, before parsing. -/
private def census (counts : Counts) (tokens : Array Token) : Counts := Id.run do
  let mut r := counts
  let mut seen : Std.HashSet String := {}
  let mut previous : Option Nat := none
  for token in tokens do
    if previous == some token.pos.line then r := {r with sameLine := r.sameLine + 1}
    previous := some token.pos.line
    match token.kind with
    | .symbol op =>
      let c := String.Pos.Raw.get op 0
      if op.utf8ByteSize == 1 && (Lexer.Scan.single c).isSome then
        r := {r with punctuation := r.punctuation + 1}
      if Lexer.Scan.candidate c then
        r := {r with candidates := r.candidates + 1}
        if op.utf8ByteSize == 2 then r := {r with pairs := r.pairs + 1}
    | .ident key =>
      seen := seen.insert key
      r := {r with identifiers := r.identifiers + 1}
    | .fragment s =>
      r := {r with fragments := r.fragments + 1, fragmentBytes := r.fragmentBytes + s.utf8ByteSize}
    | _ => pure ()
  return {r with distinct := r.distinct + seen.size}

/-- The earlier optimized reader with dynamic token construction. -/
private def strings (s name : String) : Result :=
  Lexer.lexWith Lexer.Scan.read Lexer.Scan.skip
    (Lexer.Scan.original Lexer.Scan.read Lexer.Scan.single) Lexer.Scan.fused s name

/-- Use all optimized token scans with the reference position pass. -/
private def rangePositions (s name : String) : Result :=
  Lexer.lexWith Lexer.Scan.read Lexer.Scan.skip
    (Lexer.Scan.dispatch Lexer.Scan.read) Lexer.Scan.fused s name

private def process (counts : Counts) (mode : Mode) (s name : String) : IO Counts := do
  let (result, counts) ← match mode with
    | .reference => pure (Lexer.lexReference s name, counts)
    | .scans => pure (scans s name, counts)
    | .strings => pure (strings s name, counts)
    | .range => pure (rangePositions s name, counts)
    | .optimized => pure (Lexer.lex s name, counts)
    | .check => do
      let result := Lexer.lex s name
      let ref := Lexer.lexReference s name
      compareTokens name ref result
      compareTokens name ref (scans s name)
      compareTokens name ref (strings s name)
      compareTokens name ref (rangePositions s name)
      let counts := match ref with
        | .ok xs => census counts xs
        | .error _ => counts
      pure (result, counts)
  let counts := {counts with files := counts.files + 1, bytes := counts.bytes + s.utf8ByteSize}
  return match result with
  | .ok xs => {counts with tokens := counts.tokens + xs.size}
  | .error _ => {counts with diagnostics := counts.diagnostics + 1}

/-- Test the cursor independently of grammar decisions. Start on a
    character boundary and try every stop byte, including shortened,
    overshooting, reversed and out-of-input spans. -/
private def positionEdges : IO Unit := do
  for s in ["", "\r\n", "\x00\n", "π雪🍏", "α\r\nβ\x00ω", "a\n\n\nbc", "one line"] do
    let mut starts := #[0]
    let mut i := 0
    for ch in s do
      i := i + ch.utf8Size
      starts := starts.push i
    for offset in starts.push (i+1) do
      for stop in [:i+3] do
        for anchor in [0,offset,offset+1] do
          let ref := Lexer.Scan.rangeAdvance Lexer.Scan.atByte s offset stop 7 anchor
          let got := Lexer.Scan.advance Lexer.Scan.read s offset stop 7 anchor
          unless ref == got do
            throw <| IO.userError s!"position {repr s} {offset}..{stop}: {repr ref} vs {repr got}"

/-- Check overlapping lexical classes, rewinds after delimiters, string
    modes, escapes, mixed-width source columns, NUL and malformed input. -/
private def smoke : IO Counts := do
  positionEdges
  let mut result := {}
  let mut n := 0
  for s in ["", "1.25e-9", ".3", "0.", "1+2*3", "/* unterminated", "let x=2; in x",
      "# ø\n\t\"🍎雪${1}a\" 123", "''α\n ${ /x }''", "\"\x00\"", "# λ\x00",
      "a \x00", "foo @ foo", "abc:def/ghi", "~/foo/${bar}", "<nixpkgs/lib>",
      "x |> y", "ø", "9223372036854775808", "\"${", "''a''\\", "./abc/",
      "/**/foo\r\n#ᚠ\n\"x\\ny${\"z\"}\"", "x.a.b/c.d", "\"a\\\"b\""] do
    result ← process result .check s s!"test-{n}"
    n := n+1
  for head in ["a", "foo0", "Ab-C", "x.x", "x_", "x'", "x+", "1", "_", "if"] do
    for tail in ["", "/", "/x", "/${y}", ":x", "::", ".foo/bar", "_", "+x", "-0", "''", "#λ\n",
        "/* a */", ".x'${x}", "|>", "λ", "\x00", " \"🍒\""] do
      result ← process result .check (head ++ tail) s!"test-{n}"
      n := n+1
  for first in "=!<>&|-+/" do
    for next in ["", "=", "&", "|", "/", "+", "<", ">", "x", "λ", "雪", "🍒", "\x00", "\r\n"] do
      result ← process result .check ("# γ\n" ++ String.singleton first ++ next) s!"test-{n}"
      n := n+1
  for text in ["a", "Ω", "雪", "🍏", "α\nβ", "α\r\nβ"] do
    for extra in ["", "\x00", "\n", "\r\n", "\n\x00"] do
      for input in ["/*" ++ text ++ extra ++ "*/ 42", "\"" ++ text ++ extra ++ "\"",
          "# " ++ text ++ extra ++ "\n1", "''" ++ text ++ extra ++ "''"] do
        result ← process result .check input s!"test-{n}"
        n := n+1
  unless result.diagnostics > 0 && result.tokens > 0 do
    throw (IO.userError "the lexer fixtures must cover both outcomes")
  return result

private def tree (root : System.FilePath) (mode : Mode) : IO Counts := do
  unless (← root.symlinkMetadata).type == .dir do
    throw (IO.userError "expected a directory, excluding symbolic links")
  -- Inspect the directory entry itself before deciding to descend.
  let mut todo := [root]
  let mut files := #[]
  repeat
    let dir :: tail := todo | break
    todo := tail
    for entry in ← dir.readDir do
      let path := entry.path
      match (← path.symlinkMetadata).type with
      | .dir => todo := path :: todo
      | .file => if path.toString.endsWith ".nix" then files := files.push path
      | _ => pure ()
  let mut result := {}
  for path in files.qsort (fun a b => a.toString < b.toString) do
    let s ← IO.FS.readFile path
    result ← process result mode s path.toString
  if result.files == 0 then throw (IO.userError "no regular .nix files")
  return result

def main (args : List String) : IO UInt32 := do
  let counts ← match args with
    | [] => smoke
    | [root] => tree root .check
    | ["--reference", root] => tree root .reference
    | ["--scans-only", root] => tree root .scans
    | ["--static-strings", root] => tree root .strings
    | ["--range-positions", root] => tree root .range
    | ["--optimized", root] => tree root .optimized
    | _ => throw (IO.userError ("usage: lexer-check [[--reference|--scans-only|" ++
      "--static-strings|--range-positions|--optimized] DIRECTORY]"))
  IO.println s!"files={counts.files} bytes={counts.bytes} tokens={counts.tokens} diagnostics={counts.diagnostics}"
  if args.length ≤ 1 then
    IO.println s!"singlePunctuation={counts.punctuation} pairCandidates={counts.candidates} matchedPairs={counts.pairs}"
    IO.println s!"identifiers={counts.identifiers} distinctPerFile={counts.distinct}"
    IO.println s!"fragments={counts.fragments} fragmentBytes={counts.fragmentBytes}"
    IO.println s!"sameLineTransitions={counts.sameLine}"
  return 0
