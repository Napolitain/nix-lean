import NixLean.Eval.Operators
import NixLean.Runtime.SourceView
import NixLean.Syntax.Settle

namespace NixLean.Runtime

private def fileResult (p : Pos) (query : IO (Except String α)) : EvalM α := do
  ofExcept ((← query).mapError fun msg => Diagnostic.mk "io" msg p)

private def pathString (ops : Ops) (p : Pos) (value : Value) : EvalM String := do
  let s ← ops.coerce p false false value
  unless s.context.isEmpty do failAt p "unsupported" "realizing a string context requires a Nix store"
  return s.text

private def pathArg (ops : Ops) (p : Pos) (value : Value) (followFinal := true) : EvalM ProjectedPath := do
  let s ← ops.coerce p false false value
  unless s.text.startsWith "/" do failAt p "io" "expected an absolute path"
  projectSource p (normalize "/" s.text) s.context value.isCorePath followFinal

/-- Like coerceToPath, inspect the result of __toString before falling
    back to ordinary text coercion. A path can designate a virtual file. -/
def sourceValue (ops : Ops) (p : Pos) : Nat → Value → EvalM Value
  | 0, _ => failAt p "resource" "source path coercion limit exceeded"
  | fuel + 1, value => do
    let .attrs fields .. := value | return value
    let some toStr := fields.get? "__toString" | return value
    let result ← ops.apply p (← ops.force p toStr) (← ready value)
    sourceValue ops p fuel result

/-- Project the budget before invoking user code. Keeping a full snapshot of
    the machine alive across a force makes the next heap write copy the array. -/
def sourceArgument (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let budget ← modifyGet fun s : Machine => (s.config.maxSteps, s)
  let value ← ops.force p a
  sourceValue ops p budget value

theorem sourceArgument_eq (ops : Ops) (p : Pos) (a : Addr) :
    sourceArgument ops p a =
      (do sourceValue ops p (← get).config.maxSteps (← ops.force p a)) := by
  rfl

def fileBytes (ops : Ops) (p : Pos) (a : Addr) : EvalM ByteArray := do
  let value ← sourceArgument ops p a
  let path ← pathArg ops p value
  let base := (← get).config.files
  let files := if value.isCorePath then CorePackage.files base else base
  fileResult p (files.readBytes path.physical)

/-- toPath preserves the spelling of a path value, including one returned
    by __toString. A string argument instead undergoes lexical normalization. -/
def toPathString (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let value ← sourceArgument ops p a
  if let .path s := value then return .string s
  let s ← ops.coerce p false false value
  unless s.text.startsWith "/" do failAt p "io" "expected an absolute path"
  return .str { s with text := normalize "/" s.text }

/-- Validate the complete search list first. This order matters when an
    unused entry throws. All local candidates go through the file provider. -/
def findFile (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let mut entries := #[]
  for x in ← asList p (← ops.force p a) do
    let m ← asAttrs p (← ops.force p x)
    let name ← match m.get? "prefix" with
      | none => pure ""
      | some k => do asName p (← ops.force p k)
    let value ← ops.force p (← requireField p m "path")
    let path ← pathString ops p value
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
  if key.startsWith "nix/" then return .corePath (normalize "/" (key.drop 3).toString)
  failAt p "search" s!"file '{key}' was not found in the Nix search path"

def fileOp (ops : Ops) (p : Pos) (name : String) (a : Addr) (scope : Option Addr := none) :
    EvalM Value := do
  let initial ← ops.force p a
  let value ← sourceValue ops p (← get).config.maxSteps initial
  let base := (← get).config.files
  let files := if value.isCorePath then CorePackage.files base else base
  if name == "pathExists" then
    let s ← ops.coerce p false false value
    unless s.text.startsWith "/" do failAt p "io" "expected an absolute path"
    let directory := initial.kind == "string" && (s.text.endsWith "/" || s.text.endsWith "/.")
    let path := (← projectSource p (normalize "/" s.text) s.context value.isCorePath directory).physical
    -- Nix checks a final symlink itself, including a dangling one, unless
    -- a string ending in slash or slash-dot specifically names a directory.
    if directory then
      let some target ← fileResult p (files.resolve path false) | return .bool false
      return .bool ((← fileResult p (files.fileType target)) == some "directory")
    return .bool (← fileResult p (files.fileType path)).isSome
  let projected ← pathArg ops p value (name != "readFileType")
  let path := projected.physical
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
  let some actual := resolved | failAt p "io" s!"file not found: {projected.logical}"
  let file ← projected.importName files p actual
  let cacheKey := CorePackage.cacheKey value.isCorePath file
  if name == "import" then
    if file.endsWith ".drv" then failAt p "unsupported" "derivation imports need a store"
    if extra.isNone then
      if let some addr := (← get).imported[cacheKey]? then
        bump fun s => { s with importHits := s.importHits + 1 }
        return ← ops.force p addr
  let enter (expr : Expr) (checked : Bool) : EvalM Value := do
    let dir := ((System.FilePath.mk file).parent.getD "/").toString
    let env : Env := { frames := .table (← get).globals .empty .full, dir }
    bump fun s => { s with imports := s.imports + 1 }
    let names := if (← get).config.host.isSome then hostNames else []
    if let some frame := extra then
      -- A scoped import can observe caller-provided bindings. Reuse by file
      -- name alone would confuse distinct callers, even with an empty scope.
      ofExcept (validateScoped expr (names ++ frame.keys))
      return ← ops.eval (env.extend frame) expr
    unless checked do ofExcept (validateScoped expr names)
    let addr ← if (← get).config.maxCells = 0 then modifyGet (·.shared (.suspended (.expr env expr)))
      else alloc (.suspended (.expr env expr)) p
    modify fun s => { s with imported := s.imported.insert cacheKey addr }
    ops.force p addr
  if let some take := (if name == "import" && extra.isNone && file == actual then files.takeParsed? else none) then
    if let some (expr, added) ← (take actual : IO _) then
      modify fun s => { s with symbols := s.symbols.commit added }
      return ← enter (Parser.settle (← get).symbols expr) true
  let read := if name == "import" && extra.isNone then files.readImport?.getD files.read else files.read
  let input ← fileResult p (read actual)
  if name == "readFile" then
    if input.contains '\x00' then failAt p "serialization" "Nix strings cannot contain NUL bytes"
    return .string input
  let expr ← match files.parseImport? with
    | some parseImport => do
      let (expr, added) ← ofExcept (parseImport input file (← get).symbols)
      modify fun s => { s with symbols := s.symbols.commit added }
      pure expr
    | none => do
      let (expr, symbols) ← ofExcept (files.parseWithSymbols input file (← get).symbols)
      modify fun s => { s with symbols }
      pure expr
  if name == "import" && extra.isNone && file == actual then (files.parsed actual expr : IO _)
  enter expr false

end NixLean.Runtime
