import NixLean.Syntax.Parser

open NixLean

/-- Count syntax acceptance only. Never resolve variables, import a path,
    modify the source tree or evaluate an expression. -/
def main (args : List String) : IO UInt32 := do
  let [root] := args | do
    IO.eprintln "usage: parse-corpus DIRECTORY"
    return 2
  let root : System.FilePath := root
  let entries ← root.walkDir fun p => do return (← p.symlinkMetadata).type == .dir
  let files := entries.filter (fun p => p.toString.endsWith ".nix")
  let mut accepted := 0
  let mut rejected := 0
  let mut unsupported := 0
  let mut unreadable := 0
  for path in files.qsort (fun a b => a.toString < b.toString) do
    unless (← path.symlinkMetadata).type == .file do continue
    let s ← try IO.FS.readFile path
      catch e =>
        IO.eprintln s!"{path} {e}"
        unreadable := unreadable + 1
        continue
    let relative := (path.toString.drop (root.toString.length + 1)).toString
    -- A fixed, absolute parser input admits HPATH without host discovery.
    match parseWithHome s relative Parser.initialSymbols (some "/syntax-home") with
    | .ok _ => accepted := accepted + 1
    | .error d =>
      IO.eprintln d
      if d.category == "unsupported" then unsupported := unsupported + 1
      else rejected := rejected + 1
  let total := accepted + rejected + unsupported + unreadable
  IO.println s!"files={total} accepted={accepted} unsupported={unsupported} rejected={rejected} unreadable={unreadable}"
  return if total == 0 || rejected + unreadable > 0 then 1 else 0
