import NixLean.Eval.Operators

namespace NixLean.Runtime

private def fileResult (p : Pos) (query : IO (Except String α)) : EvalM α := do
  ofExcept ((← query).mapError fun msg => Diagnostic.mk "io" msg p)

private def pathString (ops : Ops) (p : Pos) (a : Addr) : EvalM String := do
  let s ← ops.coerce p false false (← ops.force p a)
  unless s.context.isEmpty do failAt p "unsupported" "realizing a string context requires a Nix store"
  return s.text

private def pathArg (ops : Ops) (p : Pos) (a : Addr) : EvalM String := do
  let path ← pathString ops p a
  unless path.startsWith "/" do failAt p "io" "expected an absolute path"
  return normalize "/" path

/-- Validate the complete search list first. This order matters when an
    unused entry throws. All local candidates go through the file provider. -/
def findFile (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let mut entries := #[]
  for x in ← asList p (← ops.force p a) do
    let m ← asAttrs p (← ops.force p x)
    let name ← match m.get? "prefix" with
      | none => pure ""
      | some k => do asName p (← ops.force p k)
    let path ← pathString ops p (← requireField p m "path")
    entries := entries.push (name, path)
  let key ← asName p (← ops.force p b)
  let files := (← get).config.files
  for (name, path) in entries do
    if !name.isEmpty && key != name && !key.startsWith (name ++ "/") then continue
    if path.contains "://" || path.startsWith "flake:" || path.startsWith "channel:" then
      failAt p "unsupported" "remote Nix search paths"
    let suffix := normalize "/" (key.drop name.length).toString
    let base := normalize (← get).config.cwd path
    let candidate := normalize "/" (base ++ suffix)
    if let some file ← fileResult p (files.resolve candidate false) then return .path file
  if key.startsWith "nix/" then failAt p "unsupported" "the upstream embedded core packages"
  failAt p "search" s!"file '{key}' was not found in the Nix search path"

def fileOp (ops : Ops) (p : Pos) (name : String) (a : Addr) (scope : Option Addr := none) :
    EvalM Value := do
  let files := (← get).config.files
  if name == "pathExists" then
    let value ← ops.force p a
    let s ← ops.coerce p false false value
    unless s.context.isEmpty do failAt p "unsupported" "realizing a string context requires a Nix store"
    unless s.text.startsWith "/" do failAt p "io" "expected an absolute path"
    let path := normalize "/" s.text
    -- Nix checks a final symlink itself, including a dangling one, unless
    -- a string ending in slash or slash-dot specifically names a directory.
    if value.kind == "string" && (s.text.endsWith "/" || s.text.endsWith "/.") then
      let some target ← fileResult p (files.resolve path false) | return .bool false
      return .bool ((← fileResult p (files.fileType target)) == some "directory")
    return .bool (← fileResult p (files.fileType path)).isSome
  let path ← pathArg ops p a
  if name == "readFileType" then
    let some kind ← fileResult p (files.fileType path) | failAt p "io" s!"file not found: {path}"
    return .string kind
  if name == "readDir" then
    let mut m := {}
    for (key, kind) in ← fileResult p (files.readDir path) do
      internName key
      m := (m : Attrs).insert key (← ready (.string kind))
    return ← newAttrs m
  let extra ← scope.mapM fun k => do asAttrs p (← ops.force p k)
  let resolved ← fileResult p (files.resolve path (name == "import"))
  let some file := resolved | failAt p "io" s!"file not found: {path}"
  if name == "import" then
    if file.endsWith ".drv" then failAt p "unsupported" "derivation imports need a store"
    if extra.isNone then
      if let some addr := (← get).imported[file]? then
        bump fun s => { s with importHits := s.importHits + 1 }
        return ← ops.force p addr
  let input ← fileResult p (files.read file)
  if name == "readFile" then
    if input.contains '\x00' then failAt p "serialization" "Nix strings cannot contain NUL bytes"
    return .string input
  let (expr, symbols) ← ofExcept (files.parseWithSymbols input file (← get).symbols)
  modify fun s => { s with symbols }
  let dir := ((System.FilePath.mk file).parent.getD "/").toString
  let env : Env := { frames := [(← get).globals], dir }
  bump fun s => { s with imports := s.imports + 1 }
  let names := if (← get).config.host.isSome then hostNames else []
  if let some frame := extra then
    -- A scoped import can observe caller-provided bindings. Reuse by file
    -- name alone would confuse distinct callers, even with an empty scope.
    ofExcept (validateScoped expr (names ++ frame.keys))
    return ← ops.eval (env.extend frame) expr
  ofExcept (validateScoped expr names)
  let addr ← alloc (.suspended (.expr env expr)) p
  modify fun s => { s with imported := s.imported.insert file addr }
  ops.force p addr

end NixLean.Runtime
