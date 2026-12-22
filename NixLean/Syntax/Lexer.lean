import NixLean.Syntax.Advance
import NixLean.Syntax.Integer
import NixLean.Syntax.Punctuation
import NixLean.Runtime.Numbers

namespace NixLean

/- Token boundaries follow the longest-match rules of Nix 2.35.6
   (src/libexpr/lexer.l). Offsets and diagnostic columns count UTF-8 bytes.
   Every cursor is a character boundary. Only ASCII consumes one byte. -/
namespace Lexer

private inductive Mode where
  | normal | quoted | indented | path
  deriving Inhabited, BEq

private inductive Transition where
  | stay | push (mode : Mode) | pop
  deriving Inhabited

private structure Step where
  stop : Nat
  token : Option TokenKind := none
  transition : Transition := .stay
  deriving Inhabited

private def syntaxError (pos : Pos) (msg : String) : Except Diagnostic α :=
  .error ⟨"syntax", msg, pos⟩

private def unsupported (pos : Pos) (msg : String) : Except Diagnostic α :=
  .error ⟨"unsupported", msg, pos⟩

private def slice (s : String) (i j : Nat) : String :=
  String.Pos.Raw.extract s ⟨i⟩ ⟨j⟩

open Scan (pathChar idStart)
variable (atByte : Scan.Read) (skipWhile : Scan.Skip)

private def uriChar (c : Char) := c.isAlphanum || "%/?:@&=+$,-_.!~*'".contains c
@[inline] private def isHole (s : String) (i : Nat) := atByte s i == '$' && atByte s (i+1) == '{'

private def reserved : List String :=
  ["if", "then", "else", "assert", "with", "let", "in", "rec", "inherit", "or"]

@[inline] private def symbol (stop : Nat) (spelling : String) (transition : Transition := .stay) : Step :=
  ⟨stop, some (.symbol spelling), transition⟩

private def escaped : Char → Char
  | 't' => '\t'
  | 'n' => '\n'
  | 'r' => '\r'
  | c => c

@[specialize] private def number (s : String) (i : Nat) (p : Pos) : Except Diagnostic Step := do
  let dot := skipWhile s i Char.isDigit
  -- In particular, "0." is an integer followed by selection but "1." is a float.
  let isFloat := atByte s dot == '.' &&
    ((dot > i && atByte s i != '0') || (dot ≤ i+1 && (atByte s (dot+1)).isDigit))
  if !isFloat then
    let token ← Integer.literal s i (dot-i) p
    return { stop := dot, token := some token }
  let endFrac := skipWhile s (dot+1) Char.isDigit
  let mut stop := endFrac
  if atByte s stop == 'e' || atByte s stop == 'E' then
    let sign := atByte s (stop+1)
    let start := stop + (if sign == '-' || sign == '+' then 2 else 1)
    if (atByte s start).isDigit then
      stop := skipWhile s start Char.isDigit
  if stop - i > 4096 then throw ⟨"resource", "floating literal exceeds 4096 bytes", p⟩
  let some n := parseDecimal (slice s i stop)
    | return ← syntaxError p "invalid float, number out of range"
  return { stop, token := some (.decimal n) }

private def openHole (i : Nat) := symbol (i+2) "${" (.push .normal)

/-- Characters that stand for themselves in a quoted string, whatever follows. -/
@[inline] private def ordinary (c : Char) := c != '"' && c != '\\' && c != '\r' && c != '$'

/-- A pair of unescaped dollars consumes both, so a following brace
    belongs to the literal. -/
@[specialize] private def quoted (s : String) (i : Nat) (p : Pos) : Except Diagnostic Step := do
  if atByte s i == '"' then return symbol (i+1) "\"" .pop
  if isHole atByte s i then return openHole i
  let mut j := i
  let mut text := ""
  for _ in [i:s.utf8ByteSize] do
    if j >= s.utf8ByteSize then break
    let ch := atByte s j
    if ch == '"' || isHole atByte s j then break
    let after := j + ch.utf8Size
    if ch == '\\' then
      if after == s.utf8ByteSize then return ← syntaxError p "incomplete escape"
      let c := atByte s after
      text := text.push (escaped c)
      j := after + c.utf8Size
    else if ch == '\r' then
      text := text.push '\n'
      j := after + if atByte s after == '\n' then 1 else 0
    else if ch == '$' && atByte s after == '$' then
      text := text ++ "$$"
      j := after + 1
    else if ordinary ch then
      let stop := skipWhile s j ordinary
      let run := slice s j stop
      text := if text.isEmpty then run else text ++ run
      j := stop
    else
      text := text.push ch
      j := after
  return { stop := j, token := some (.fragment text) }

@[specialize] private def indented (s : String) (i : Nat) (p : Pos) : Except Diagnostic Step := do
  if isHole atByte s i then return openHole i
  if atByte s i == '\'' && atByte s (i+1) == '\'' then
    match atByte s (i+2) with
    | '$' => return { stop := i+3, token := some (.escape "$") }
    | '\'' => return { stop := i+3, token := some (.escape "''") }
    | '\\' =>
      if i+3 >= s.utf8ByteSize then return ← syntaxError p "incomplete escape"
      let ch := atByte s (i+3)
      return { stop := i+3+ch.utf8Size, token := some (.escape (String.singleton (escaped ch))) }
    | _ => return symbol (i+2) "''" .pop
  let mut j := i
  for _ in [i:s.utf8ByteSize] do
    if j >= s.utf8ByteSize then break
    let c := atByte s j
    -- In Nix 2.35.6 lexer.l the ordinary IND_STR rule consumes a
    -- dollar or a quote together with an allowed following character.
    -- A lone dollar or quote is a separate, non-indenting token.
    if c == '$' || c == '\'' then
      let next := atByte s (j+1)
      if next == '\'' || next == '\x00' || (if c == '$' then next == '{' else next == '$') then break
      j := j + 1 + next.utf8Size
    else j := j + c.utf8Size
  if j == i then return { stop := i+1, token := some (.escape (slice s i (i+1))) }
  return { stop := j, token := some (.fragment (slice s i j)) }

@[specialize] private def path (s : String) (i : Nat) (p : Pos) (first : Bool) : Except Diagnostic Step := do
  if isHole atByte s i then return openHole i
  let stop := skipWhile s i fun c => c == '/' || pathChar c
  if stop == i then return ⟨i, some .pathEnd, .pop⟩
  if atByte s (stop-1) == '/' && !isHole atByte s stop then
    return ← syntaxError { p with column := p.column + (stop-i) - 1 } "path has a trailing slash"
  let text := slice s i stop
  -- In upstream's initial path chunk, a repeated slash ends the path
  -- token and starts an extra string fragment. Exactly one such fragment
  -- is accepted before an interpolation, none before a plain path end.
  if first && text.contains "//" then
    if !isHole atByte s stop || text.contains "///" || (text.splitOn "//").length > 2 then
      return ← syntaxError p "unexpected repeated slash before path interpolation"
  return if first then ⟨stop, some (.pathStart text), .push .path⟩
    else { stop, token := some (.fragment text) }

variable (punctuation : String → Nat → Scan.Punctuation)

@[specialize] private def normal (s : String) (i slash colon ident : Nat) (p : Pos) : Except Diagnostic Step := do
  let c := atByte s i
  if c.isWhitespace then return { stop := skipWhile s i Char.isWhitespace }
  if c == '#' then return { stop := skipWhile s i fun x => x != '\r' && x != '\n' }
  let d := atByte s (i+c.utf8Size)
  if c == '/' && d == '*' then
    let mut j := i + 2
    for _ in [j:s.utf8ByteSize] do
      if j >= s.utf8ByteSize then break
      let ch := atByte s j
      if ch == '*' && atByte s (j+1) == '/' then return { stop := j+2 }
      j := j + ch.utf8Size
    return ← syntaxError p "unterminated block comment"
  if c == '"' then return symbol (i+1) "\"" (.push .quoted)
  if c == '\'' && d == '\'' then
    let j := skipWhile s (i+2) (· == ' ')
    return symbol (if atByte s j == '\n' then j+1 else i+2) "''" (.push .indented)
  if c == '{' then return symbol (i+1) "{" (.push .normal)
  if c == '}' then return symbol (i+1) "}" .pop
  if isHole atByte s i then return openHole i
  -- Preserve the token category so misplaced paths (e.g. attr selectors)
  -- can be diagnosed as syntax errors before feature checks.
  if c == '~' && d == '/' && (pathChar (atByte s (i+2)) || isHole atByte s (i+2)) then
    let stop := skipWhile s (i+1) fun x => x == '/' || pathChar x
    return ⟨stop, some (.homePath (slice s i stop)), .push .path⟩
  if c == '<' && pathChar d then
    let j := skipWhile s (i+1) fun x => pathChar x || x == '/'
    if atByte s j == '>' && atByte s (j-1) != '/' && !(slice s i j).contains "//" then
      return { stop := j+1, token := some (.searchPath (slice s (i+1) j)) }
  if c == '/' || pathChar c then
    if atByte s slash == '/' && (pathChar (atByte s (slash+1)) || isHole atByte s (slash+1)) then
      return ← path atByte skipWhile s i p true
  if idStart c then
    if c.isAlpha then
      if atByte s colon == ':' && uriChar (atByte s (colon+1)) then
        let j := skipWhile s (colon+1) uriChar
        return { stop := j, token := some (.uri (slice s i j)) }
    let j := ident
    let name := slice s i j
    return { stop := j, token := some (if reserved.contains name then .symbol name else .ident name) }
  if c.isDigit || (c == '.' && d.isDigit) then return ← number atByte skipWhile s i p
  if c == '.' && d == '.' && atByte s (i+2) == '.' then return symbol (i+3) "..."
  match punctuation s i with
  | .unknown => syntaxError p s!"unexpected character '{c}'"
  | .pipe => unsupported p "experimental pipe operators"
  | .token width k => return { stop := i+width, token := some k }

@[specialize] def lexWith (look : Scan.Lookahead) (input : String)
    (source : String := "<expr>") (move : Scan.Advance := Scan.rangeAdvance atByte) :
    Except Diagnostic (Array Token) := do
  let mut i := 0
  let mut line := 1
  let mut lineStart := 0
  let mut modes : List Mode := []
  let mut tokens := #[]
  -- A dotted selector or unspaced sum may be a prefix of a path or URI.
  -- Reuse the end of each run to avoid quadratic lookahead on x.x.x or 1+1+1.
  let mut slash := 0
  let mut colon := 0
  -- A path-end marker is the only zero-width token before EOF and must
  -- follow a nonempty path, so twice the byte length suffices.
  for _ in [0:2 * input.utf8ByteSize + 1] do
    let p : Pos := ⟨source, line, i - lineStart + 1⟩
    let mode := modes.headD .normal
    if i == input.utf8ByteSize && mode != .path then
      if mode == .quoted || mode == .indented then
        return ← syntaxError p "unterminated string"
      return tokens.push ⟨.eof, p⟩
    let mut ident := i
    if mode == .normal then
      let ends := look input i (atByte input i) slash colon
      slash := ends.1
      colon := ends.2.1
      ident := ends.2.2
    let step ← match mode with
      | .normal => normal atByte skipWhile punctuation input i slash colon ident p
      | .quoted => quoted atByte skipWhile input i p
      | .indented => indented atByte input i p
      | .path => path atByte skipWhile input i p false
    if let some k := step.token then tokens := tokens.push ⟨k, p⟩
    modes := match step.transition with
      | .stay => modes
      | .pop => modes.tail
      | .push m => m :: modes
    match move input i step.stop line lineStart with
    | .plain => i := step.stop
    | .moved next current anchor =>
      i := next
      line := current
      lineStart := anchor
    | .nul offset current anchor =>
      let here : Pos := ⟨source, current, offset - anchor + 1⟩
      if mode == .quoted || mode == .indented then
        return ← .error ⟨"serialization", "Nix strings cannot contain NUL bytes", here⟩
      return ← syntaxError here "NUL in source"
  return ← syntaxError ⟨source, line, i - lineStart + 1⟩ "invalid token boundary"

/-- The shared token grammar with the original independent range scans. -/
def lexReference (input : String) (source : String := "<expr>") : Except Diagnostic (Array Token) :=
  lexWith Scan.atByte Scan.skipWhile (Scan.original Scan.atByte Scan.singleReference)
    (Scan.separate Scan.skipWhile) input source

/-- Production scan. See `lex_eq_reference` for every input and source name. -/
def lex (input : String) (source : String := "<expr>") : Except Diagnostic (Array Token) :=
  lexWith Scan.read Scan.skip (Scan.dispatch Scan.read) Scan.fused input source
    (Scan.advance Scan.read)

end Lexer
end NixLean
