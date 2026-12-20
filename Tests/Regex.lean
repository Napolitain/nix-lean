import NixLean.Eval.Builtins

/-! Inspect the heap directly. JSON would erase both string contexts and aliasing. -/
open NixLean NixLean.Runtime

private def files : Files where
  resolve := fun _ _ => pure (.error "unexpected resolution")
  read := fun _ => pure (.error "unexpected read")
  parse := fun _ _ => .error { category := "internal", message := "unexpected parse" }

private def ops := operations builtins 32

private def checkString (a : Addr) (expected : String) (ctx : List Dependency := []) :
    EvalM Unit := do
  let actual ← asStr {} (← ops.force {} a)
  unless actual.text == expected && actual.context == ctx do
    failAt {} "internal" s!"expected {expected} with context {repr ctx}, got {repr actual}"

private def checkContext (ctx : List Dependency) : EvalM Unit := do
  let source ← ready (.str ⟨"aba", ctx⟩)
  let runOp := fun name pattern => do
    let a ← ready (.string pattern)
    let result ← builtins ops {} name [a, source]
    return (← asList {} result).toList
  let [same] ← runOp "split" "(z)" | failAt {} "internal" "unexpected no-match result"
  unless same == source do failAt {} "internal" "no-match split copied its subject"
  checkString same "aba" ctx
  let [whole] ← runOp "match" "(.*)" | failAt {} "internal" "expected one full capture"
  checkString whole "aba"
  let [before, groups, after] ← runOp "split" "(b)" | failAt {} "internal" "expected one split"
  let [part] := (← asList {} (← ops.force {} groups)).toList
    | failAt {} "internal" "expected one split capture"
  checkString before "a"
  checkString part "b"
  checkString after "a"
  for name in ["match", "split"] do
    try
      -- A contextual pattern must be rejected before the subject is forced.
      discard <| builtins ops {} name [source, (← get).heap.size]
      failAt {} "internal" s!"{name} accepted a contextual pattern"
    catch e =>
      if e.category != "type" then throw e

def main : IO Unit := do
  let action : EvalM Unit := do
    checkContext [.path "synthetic"]
    checkContext [.output "synthetic.drv" "out", .allOutputs "synthetic.drv"]
  let (result, _) ← action.run.run { config := { files } }
  IO.ofExcept result
  IO.println "regex context and heap observations passed"
