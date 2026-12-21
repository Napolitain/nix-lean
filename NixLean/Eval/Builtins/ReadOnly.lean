import Hash.Sha256.Fast
import NixLean.Store.Plan

namespace NixLean.Runtime

/-- Only use producer digests from this evaluation. Never consult a global
    cache, query the daemon or take a digest from an expression. -/
private def producers : EvalM Store.ProducerTable := do
  return (← get).derivationHashes

def describePaths (ops : Ops) (p : Pos) (input : Value) : EvalM String :=
  Store.plan Hash.Sha256.Fast.sha256 ops p input producers

def derivationStrict (ops : Ops) (p : Pos) (arg : Addr) : EvalM Value := do
  unless (← get).config.readOnly do
    failAt p "unsupported" "derivation registration requires a store"
  let d ← Store.checkedPlan Hash.Sha256.Fast.sha256 ops p (← ops.force p arg) producers
  let mut fields := ({} : Attrs)
  let drv ← ready (.str ⟨d.drvPath, [.allOutputs d.drvPath]⟩)
  fields := fields.insert "drvPath" drv
  for (name, path) in d.outputPaths do
    internName name
    fields := fields.insert name (← ready (.str ⟨path, [.output d.drvPath name]⟩))
  modify fun s => { s with derivationHashes := s.derivationHashes.insert d.drvPath d.producer }
  if (← get).config.captureGraph then
    let entry : Store.GraphNode := ⟨d.aterm, d.description.inputs.references, d.outputPaths⟩
    let key := d.drvPath
    if let some previous := (← get).plans.get? key then
      unless previous.aterm == entry.aterm do failAt p "internal" "conflicting derivation plans"
    else
      let total := (← get).planBytes + entry.aterm.utf8ByteSize
      if total > 67108864 then failAt p "resource" "graph plans exceed 64 MiB"
      modify fun s => { s with plans := s.plans.insert key entry, planBytes := total }
  newAttrs fields

def graphResult (ops : Ops) (p : Pos) (input : Value) : EvalM String := do
  let attrs ← asAttrs p input
  let root ← asStr p (← ops.force p (← requireField p attrs "drvPath"))
  unless root.context == [.allOutputs root.text] do
    failAt p "unsupported" "graph needs a drvPath carrying matching all-outputs context"
  ofExcept ((Store.graphJSON (← get).plans root.text).mapError fun msg =>
    Diagnostic.mk (if msg.contains "exceeds" then "resource" else "unsupported") msg p)

/-- Read-only text objects reference the opaque inputs of their contents.
    Return just the new dependency. No data are written or registered. -/
def textObject (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  unless (← get).config.readOnly do failAt p "unsupported" "toFile requires a store"
  let name ← asName p (← ops.force p a)
  let contents ← asStr p (← ops.force p b)
  let mut refs : Std.TreeSet String := {}
  for dep in contents.context do
    let .path path := dep | failAt p "context" "files created by builtins.toFile cannot reference derivations"
    refs := refs.insert path
  let kind := String.intercalate ":" ("text" :: refs.toList)
  let sha := Hash.Sha256.Fast.sha256
  let fingerprint ← ofExcept ((Store.hexDigest sha contents.text).mapError fun msg => Diagnostic.mk "internal" msg p)
  let path ← ofExcept ((Store.pathFor sha kind fingerprint name).mapError fun msg => Diagnostic.mk "store" msg p)
  return .str ⟨path, [.path path]⟩

end NixLean.Runtime
