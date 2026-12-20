import NixLean.Eval.Operators

namespace NixLean.Runtime

private def pathArg (ops : Ops) (p : Pos) (a : Addr) : EvalM String := do
  let s ← ops.coerce p false false (← ops.force p a)
  unless s.context.isEmpty do failAt p "unsupported" "realizing a string context requires a Nix store"
  unless s.text.startsWith "/" do failAt p "io" "expected an absolute path"
  return normalize "/" s.text

def fileOp (ops : Ops) (p : Pos) (name : String) (a : Addr) : EvalM Value := do
  let path ← pathArg ops p a
  let files := (← get).config.files
  let result ← files.resolve path (name == "import")
  let canonical ← ofExcept (result.mapError fun msg => Diagnostic.mk "io" msg p)
  if name == "pathExists" then return .bool canonical.isSome
  let some file := canonical | failAt p "io" s!"file not found: {path}"
  if name == "import" then
    if let some addr := (← get).imported[file]? then
      bump fun s => { s with importHits := s.importHits + 1 }
      return ← ops.force p addr
  let source ← files.read file
  let input ← ofExcept (source.mapError fun msg => Diagnostic.mk "io" msg p)
  if name == "readFile" then
    if input.contains '\x00' then failAt p "serialization" "Nix strings cannot contain NUL bytes"
    return .string input
  let expr ← ofExcept (files.parse input file)
  ofExcept (validate expr)
  let dir := ((System.FilePath.mk file).parent.getD "/").toString
  let env : Env := { frames := [(← get).globals], dir }
  let addr ← alloc (.suspended (.expr env expr)) p
  modify fun s => { s with imported := s.imported.insert file addr }
  bump fun s => { s with imports := s.imports + 1 }
  ops.force p addr

end NixLean.Runtime
