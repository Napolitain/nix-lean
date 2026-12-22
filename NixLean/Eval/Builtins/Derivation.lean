import NixLean.Eval.Builtins.Attrs

namespace NixLean.Runtime

/-- The non-strict, observable layer of derivation. See Nix 2.35.6
    src/libexpr/primops/derivation.nix. Each output refers to the same set
    of named outputs. Strict fields share a single delayed plan in
    read-only mode. This wrapper never registers a store path. -/
def derivation (ops : Ops) (p : Pos) (arg : Addr) : EvalM Value := do
  let (attrs, sites) ← fieldsWithSites p (← ops.force p arg)
  let outputs ← match attrs.get? "outputs" with
    | some a => listArg ops p a
    | none => do pure #[← ready (.string "out")]
  if outputs.isEmpty then failAt p "index" "head of an empty output list"
  let job ← if (← get).config.readOnly then do
      let fn ← requireField p (← get).globals "derivationStrict"
      pure (Work.call fn [arg])
    else pure (.unavailable "derivationStrict")
  let strict ← alloc (.suspended job) p
  let mut byName := {}
  let mut all := #[]
  let mut pending := #[]
  for output in outputs do
    let name ← asName p (← ops.force p output)
    internName name
    let slot ← alloc .reserved p
    if !(byName : Attrs).contains name then byName := byName.insert name slot
    all := all.push slot
    pending := pending.push (slot, name, output)
  let sites := (sites.filter fun name _ => !byName.contains name &&
    !["drvAttrs", "all", "outPath", "drvPath", "type", "outputName"].contains name)
  let common := (updateAttrs attrs byName).insert "drvAttrs" arg
  let common := common.insert "all" (← ready (.list all))
  for (slot, name, output) in pending do
    let path ← alloc (.suspended (.field strict name)) p
    let drv ← alloc (.suspended (.field strict "drvPath")) p
    let fields := (common.insert "outPath" path).insert "drvPath" drv
    let fields := (fields.insert "type" (← ready (.string "derivation"))).insert "outputName" output
    bindCell slot (.evaluated (.ok (← newAttrs fields sites)))
  let some first := all[0]? | failAt p "internal" "empty output table"
  ops.force p first

end NixLean.Runtime
