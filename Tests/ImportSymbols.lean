import NixLean.CLI.Files
import NixLean.Eval.Builtins

open NixLean NixLean.Runtime

-- Test-only instances compare the complete located AST. In particular,
-- float payloads use bits and position maps compare all their entries.
local instance (priority := high) : BEq Float := ⟨fun a b => a.toBits == b.toBits⟩
deriving instance BEq for Key, Binding, Param, FieldSites, Expr

#guard (Expr.float (Float.ofBits 0)) != .float (Float.ofBits (2 ^ 63))
#guard (Expr.loc ⟨"a", 1, 2⟩ (.int 0)) != .loc ⟨"a", 1, 3⟩ (.int 0)

/-- Parse the same file against the same table. A failure must match the
    entire diagnostic and neither implementation may affect the next file. -/
private def checkFile (base : Parser.Symbols) (input source : String) (home : Option String)
    (expected : Option String := none) : IO (Parser.Symbols × Bool) := do
  let direct := parseWithHome input source base home
  let staged := Parser.parseImport input source base home
  match direct, staged with
  | .error a, .error b =>
    unless a.category == b.category && a.pos == b.pos && a.message == b.message do
      throw (IO.userError s!"{source} direct {a}, staged {b}")
    if let some kind := expected then
      unless kind == a.category do throw (IO.userError s!"{source} expected {kind}, got {a}")
    return (base, false)
  | .ok (a, full), .ok (b, names) =>
    if expected.any (· != "ok") then throw (IO.userError s!"{source} unexpectedly parsed")
    unless a == b do throw (IO.userError s!"{source} different syntax trees")
    for x in names, i in [0:names.size] do
      unless base[x]?.isNone && full[x]? == some (base.size+i) do
        throw (IO.userError s!"{source} incorrect staged position {i} for '{x}'")
    let next := base.commit names
    unless next == full do throw (IO.userError s!"{source} different symbol assignments")
    return (next, true)
  | .error d, _ => throw (IO.userError s!"only direct parse failed with {d}")
  | _, .error d => throw (IO.userError s!"only staged parse failed with {d}")

private def tree (root : System.FilePath) : IO Unit := do
  unless (← root.symlinkMetadata).type == .dir do throw (IO.userError "expected directory")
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
  if files.isEmpty then throw (IO.userError "no regular .nix files")
  let mut ids := Parser.impureSymbols
  let mut failed := 0
  let mut added := 0
  -- Batching bounds the cost of checking all symbol IDs after every
  -- file. These are deterministic parse sequences, not evaluation order.
  for path in files.qsort (fun a b => a.toString < b.toString), i in [0:files.size] do
    if i % 64 == 0 then ids := Parser.impureSymbols
    let (next, success) ← checkFile ids (← IO.FS.readFile path) path.toString (some "/syntax-home")
    unless success do failed := failed+1
    added := added + (next.size - ids.size)
    ids := next
  IO.println s!"files={files.size} accepted={files.size-failed} diagnostics={failed} inserted={added}"

private def smoke : IO Unit := do
  let mut ids := Parser.initialSymbols
  for (input, expected) in [
      ("{ before = 1; later = 2; }", "ok"),
      ("{ rollbackName = 1; rollbackName = 2; }", "duplicate"),
      ("let failedBinding = 1; in", "syntax"),
      ("let stray = ~/text; in 42", "io"),
      ("rec { z = before; before = x: x; inherit ({}) y later; w = z; }", "ok"),
      ("{ child.a = rec { b = 1; }; child.c = 1.75; child.a.d = 0; }", "ok"),
      ("{ a, b ? a, ... }@args: [ args a b ]", "ok"),
      ("let shadow = 1; in rec { inherit shadow; ${\"dynamic\"} = shadow; }", "ok"),
      ("let rollbackName = failedBinding; failedBinding = stray; stray = 1; in rollbackName", "ok")] do
    let (next, _) ← checkFile ids input "fixture.nix" none (some expected)
    ids := next
  discard <| checkFile Parser.impureSymbols "toString ~/${\"text\"}" "fixture.nix" (some "/fixture") (some "ok")
  IO.println "import symbol tests passed"

def main (args : List String) : IO Unit := do
  match args with
  | [] => smoke
  | [root] => tree root
  | _ => throw (IO.userError "usage: import-check [DIRECTORY]")
