import NixLean.Proofs.Calls
import NixLean.Eval.Interpreter

namespace NixLean.Runtime.Calls

set_option maxRecDepth 8192

private def identityFn : Cell := .succeeded (.closure (.simple "x") (.var "x") {})

private def genStart (files : Files) (enabled : Bool) (limit : Nat) : Machine :=
  { config := { files, maxCells := limit, batchCalls := enabled }
    heap := #[identityFn, .succeeded (.int 2)] }

/-- The ready index and its call fill the last two available slots. -/
theorem exact_fit (prim : Primitives) (files : Files) (enabled : Bool) :
    let s := genStart files enabled 6
    let final := { s with stats := { hits := 2 }, heap := #[
      identityFn, .succeeded (.int 2), .succeeded (.int 0), .suspended (.call1 0 2),
      .succeeded (.int 1), .suspended (.call1 0 4)] }
    (genList (operations prim 1) {} 0 1).run.run s = pure (.ok (.list #[3, 5]), final) := by
  rw [genList_checked]
  rfl'

/-- The final application is the first failing allocation. The diagnostic
    belongs to the call site and the preceding index remains allocated. -/
theorem last_cell_missing (prim : Primitives) (files : Files) (enabled : Bool) (p : Pos) :
    let s := genStart files enabled 5
    let final := { s with stats := { hits := 2 }, heap := #[
      identityFn, .succeeded (.int 2), .succeeded (.int 0), .suspended (.call1 0 2),
      .succeeded (.int 1)] }
    (genList (operations prim 1) p 0 1).run.run s =
      pure (.error ⟨"resource", "heap cell limit exceeded", p⟩, final) := by
  rw [genList_checked]
  rfl'

/-- Mapping an already running element twice neither demands it nor
    aliases the two result thunks. Both retain the original argument slot. -/
theorem repeated_argument (prim : Primitives) (files : Files) (enabled : Bool) :
    let s : Machine := {
      config := { files, batchCalls := enabled }
      heap := #[identityFn, .succeeded (.list #[2, 2]), .evaluating] }
    let final := { s with stats := { hits := 2 }, heap := #[
      identityFn, .succeeded (.list #[2, 2]), .evaluating,
      .suspended (.call1 0 2), .suspended (.call1 0 2)] }
    (mapOrFilter (operations prim 1) {} false 0 1).run.run s =
      pure (.ok (.list #[3, 4]), final) := by
  rw [map_checked]
  rfl'

private def pending (files : Files) (compact : Bool) : Machine :=
  { config := { files, compactCalls := compact }
    heap := #[identityFn, .succeeded (.int 42), .suspended (unary compact 0 1)] }

theorem demand_identity (prim : Primitives) (files : Files) (compact : Bool) :
    let s := pending files compact
    let final := { s with stats := { expressions := 1, applications := 1, forced := 1, hits := 2 }
                          heap := #[identityFn, .succeeded (.int 42), .succeeded (.int 42)] }
    (force (operations prim 5) {} 2).run.run s = pure (.ok (.int 42), final) := by
  cases compact <;> rfl'

theorem restore_on_exhaustion (prim : Primitives) (files : Files) (compact : Bool) (p : Pos) :
    let s := pending files compact
    (force (operations prim 0) p 2).run.run s =
      pure (.error ⟨"resource", "evaluation depth exceeded", p⟩, { s with stats := {forced := 1} }) := by
  cases compact <;> rfl'

#print axioms runWork_unary
#print axioms begin_install
#print axioms force_unary
#print axioms later_demand
#print axioms batch_fallback
#print axioms defer_checked
#print axioms map_checked
#print axioms genList_checked
#print axioms exact_fit
#print axioms last_cell_missing
#print axioms repeated_argument
#print axioms demand_identity
#print axioms restore_on_exhaustion

end NixLean.Runtime.Calls
