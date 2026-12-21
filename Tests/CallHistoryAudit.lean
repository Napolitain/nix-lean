import NixLean.Proofs.CallHistory
import NixLean.Eval.Interpreter

namespace NixLean.Runtime.Calls

set_option maxRecDepth 8192 in
/-- Running the same call three times distinguishes retry from a stored
    language error. The third diagnostic keeps the second demand site. -/
theorem retry_cycle (prim : Primitives) (files : Files) (p q r : Pos) (compact : Bool) :
    let s : Machine := {config := {files}, heap := #[.reserved]}
    let limit : Diagnostic := ⟨"resource", "evaluation depth exceeded", p⟩
    let cycle : Diagnostic := ⟨"recursion", "infinite recursion encountered", q⟩
    let requests := [(operations prim 0, p), (operations prim 1, q), (operations prim 0, r)]
    history 0 (normalizeAt 0) requests (install s 0 0 0 compact) =
      pure ([.error limit, .error cycle, .error cycle],
        {s with heap := #[.failed cycle], stats := {forced := 2, hits := 1}}) := by
  cases compact <;> rfl'

#print axioms force_io_error
#print axioms history_eq
#print axioms unary_history
#print axioms binary_history
#print axioms retry_cycle

end NixLean.Runtime.Calls
