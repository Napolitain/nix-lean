import NixLean.Eval.Builtins
import NixLean.CLI.Files

/-! Inspect the actual interpreter state across success, failure and retry.
    The CLI normally discards a heap after an uncaught diagnostic. -/

open NixLean NixLean.Runtime

#guard CLI.nixSystem "arm64" "Darwin" == some "aarch64-darwin"
#guard CLI.nixSystem "aarch64" "Linux" == some "aarch64-linux"
#guard CLI.nixSystem "x86_64" "Linux" == some "x86_64-linux"
#guard CLI.nixSystem "unknown" "Linux" == none
#guard CLI.nixSystem "arm64" "unknown" == none

private def files : Files where
  resolve := fun _ _ => pure (.error "unexpected resolution")
  read := fun _ => pure (.error "unexpected read")
  parse := fun _ _ => .error {category := "internal", message := "unexpected parse"}

private def ops := operations builtins 32

private def require (condition : Bool) (message : String) : EvalM Unit := do
  unless condition do failAt {} "internal" message

private def expectError (a : Addr) (kind : String) (run : Ops := ops) : EvalM Unit := do
  try
    discard <| run.force {} a
    failAt {} "internal" "expected an error"
  catch e =>
    require (e.category == kind) s!"expected {kind}, got {e}"

private def checkRetry : EvalM Unit := do
  let a ← alloc (.suspended (.expr {} (.int 42)))
  expectError a "resource" (operations builtins 1)
  let .suspended (.expr _ (.int 42)) ← getCell {} a
    | failAt {} "internal" "depth exhaustion poisoned the heap"
  for _ in [:2] do
    let .int 42 ← ops.force {} a | failAt {} "internal" "retry gave the wrong value"
  let stats := (← get).stats
  require (stats.forced == 2 && stats.hits == 1 && stats.expressions == 1)
    "expected one failed attempt, one evaluation and one ready read"

private def checkFailed : EvalM Unit := do
  let f ← ready (.prim "throw" 1 [])
  let msg ← ready (.string "just once")
  let a ← alloc (.suspended (.call f [msg]))
  let before := (← get).stats
  expectError a "throw"
  let .evaluated (.error d) ← getCell {} a
    | failAt {} "internal" "language exception was lost"
  require (d.message == "just once") "the wrong exception was cached"
  let middle := (← get).stats
  expectError a "throw"
  let after := (← get).stats
  require (after.forced == before.forced + 1 && after.applications == before.applications + 1 &&
    after.hits == middle.hits + 1) "replayed the suspended call on its second demand"

private def checkString : EvalM Unit := do
  let a ← ready (.str ⟨"hello", [.path "one", .path "two"]⟩)
  let b ← ready (.str ⟨"world", [.path "two", .output "d.drv" "out"]⟩)
  let sep ← ready (.str ⟨":", [.allOutputs "d.drv"]⟩)
  let joined ← asStr {} (← concatStringsSep ops {} sep (← ready (.list #[a, b])))
  require (joined.text == "hello:world" && joined.context.length == 4)
    "lost a dependency during concatenation"
  let s ← ready (.str joined)
  let i ← ready (.int 0)
  let sub ← asStr {} (← substring ops {} i i s)
  require (sub.text.isEmpty && sub.context == joined.context) "zero-length substring lost context"
  let ctx ← getContext sub
  let data ← (ops.render {} .json [] ctx).run' {}
  require (data.text ==
    "{\"d.drv\":{\"allOutputs\":true,\"outputs\":[\"out\"]},\"one\":{\"path\":true},\"two\":{\"path\":true}}")
    s!"incorrect dependency projection {data.text}"
  let json ← (ops.render {} .toJSON [] (.list #[s])).run' {}
  require (json.context == joined.context) "JSON rendering lost context"

def main : IO Unit := do
  let checks : EvalM Unit := do
    checkRetry
    checkFailed
    checkString
  let (result, _) ← checks.run.run {config := {files}}
  IO.ofExcept result
  IO.println "heap retry, exception sharing and string dependency checks passed"
