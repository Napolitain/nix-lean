import NixLean.Store.Digest
import NixLean.Eval.Files

namespace NixLean.Runtime

private structure SourceInput where
  files : Files
  path : String

private def sourceInput (ops : Ops) (p : Pos) (a : Addr) : EvalM SourceInput := do
  let value ← sourceArgument ops p a
  let path ← ops.coerce p false false value
  unless path.text.startsWith "/" do failAt p "io" "expected an absolute source path"
  let absolute := normalize "/" path.text
  if !path.context.isEmpty && absolute.startsWith (storeDir ++ "/") then
    failAt p "unsupported" "realizing a source context requires a Nix store"
  let base := (← get).config.files
  return ⟨if value.isCorePath then CorePackage.files base else base, absolute⟩

private def sourceFunction (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let fn ← ops.force p a
  unless fn.callable do typeError p "function" fn
  return fn

private def sourceResult (p : Pos) (result : Except String α) : EvalM α := do
  match result with
  | .ok value => return value
  | .error msg =>
    let category := if msg.contains "exceeds" then "resource"
      else if msg.contains "unsupported" || msg.contains "metadata" then "unsupported"
      else "io"
    failAt p category msg

private def sourceHash (p : Pos) (raw : String) : EvalM String := do
  match Store.FixedOutput.parse raw "sha256" .nar with
  | .ok output =>
    if raw.isEmpty then
      IO.eprintln "warning: found empty hash, assuming 'sha256-AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA='"
    return output.hash
  | .error (.invalid msg) => failAt p "store" msg
  | .error (.unsupported msg) => failAt p "unsupported" msg

/-- Only lstat-style type information is needed before applying the
    predicate. In particular a rejected directory is never entered. -/
private def keepSource (ops : Ops) (p : Pos) (files : Files) (fn : Option Value)
    (path : String) : EvalM Bool := do
  let some predicate := fn | return true
  let some kind ← sourceResult p (← files.fileType path)
    | failAt p "io" "missing source entry"
  let stage ← ops.apply p predicate (← ready (.string path))
  asBool p (← ops.apply p stage (← ready (.string kind)))

/-- The caller chooses the basename before following the final symlink.
    Read only from the selected filesystem. Do not query or populate a store. -/
private def addPath (ops : Ops) (p : Pos) (input : SourceInput) (name : String)
    (fn : Option Value) (method : Store.Ingestion) (expected : Option String) : EvalM Value := do
  let label := if name.isEmpty then (System.FilePath.mk input.path).fileName.getD "" else name
  let sha := NixLean.Store.digest
  let storePath := fun hash => ofExcept ((Store.fixedPath sha { method, hash } label).mapError fun msg =>
    Diagnostic.mk "store" msg p)
  -- Nix first computes any supplied expected store path. Without an
  -- expectation, a missing input or failing predicate precedes an illegal name.
  let target ← expected.mapM storePath
  let some path ← sourceResult p (← input.files.resolve input.path false)
    | failAt p "io" "missing source path"
  let limit := (← get).config.maxNarBytes
  let bytes ← match method with
    | .nar => do
      let keep := keepSource ops p input.files fn
      sourceResult p (← Source.archiveWith input.files.sourceReader keep path limit)
    | .flat => do sourceResult p (← input.files.readBytes path)
  if method == .flat && bytes.size > Source.maxBytes then failAt p "resource" "source exceeds byte limit"
  let hash ← ofExcept ((Store.hexBytes sha bytes).mapError fun msg => Diagnostic.mk "internal" msg p)
  let result ← storePath hash
  if let some want := target then
    unless want == result do failAt p "store" "store path mismatch for source"
  return .str ⟨result, [.path result]⟩

def sourceBuiltin (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  unless (← get).config.readOnly do failAt p "unsupported" "builtins.path requires a store"
  let (fields, sites) ← fieldsWithSites p (← ops.force p a)
  let mut input := none
  let mut name := ""
  let mut fn := none
  let mut method := Store.Ingestion.nar
  let mut expected := none
  for (key, address) in ← symbolOrder fields do
    let pos := sites.getD key p
    match key with
    | "path" => input := some (← sourceInput ops pos address)
    | "name" => name ← asName pos (← ops.force pos address)
    | "filter" => fn := some (← sourceFunction ops pos address)
    | "recursive" =>
      method := if ← asBool pos (← ops.force pos address) then .nar else .flat
    | "sha256" => expected := some (← sourceHash pos (← asName pos (← ops.force pos address)))
    | _ => failAt pos "store" s!"unsupported argument '{key}' to builtins.path"
  let some source := input | failAt p "missing" "missing required 'path' attribute in builtins.path"
  addPath ops p source name fn method expected

def filterSource (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  unless (← get).config.readOnly do failAt p "unsupported" "builtins.filterSource requires a store"
  let input ← sourceInput ops p b
  let fn ← sourceFunction ops p a
  addPath ops p input "" (some fn) .nar none

end NixLean.Runtime
