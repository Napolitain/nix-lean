import NixLean.Proofs.CellLayout

namespace NixLean.Heap.Nested

theorem all_cases (t : τ) (v : ν) (e : ε) :
    (#[.reserved, .suspended t, .evaluating, .evaluated (.ok v), .evaluated (.error e)] :
      Store τ ν ε).map pack =
      #[.reserved, .suspended t, .evaluating, .succeeded v, .failed e] := by
  simp [pack, Heap.Cell.evaluated]

/-- A legal history can retry before completing with either kind of result. -/
theorem retry_then_settle (t : τ) (r : Except ε ν) :
    Heap.History #[.suspended t] #[.evaluated r] ∧
    Heap.inspect (Heap.Cell.evaluated r : Heap.Cell τ ν ε) = .cached r := by
  have initial := History.refl (#[.suspended t] : Store τ ν ε)
  have started := History.update (a := 0) initial rfl (.start t)
  have restored := History.update (a := 0) started rfl (.retry t)
  have restarted := History.update (a := 0) restored rfl (.start t)
  have done := History.update (a := 0) restarted rfl (.finish r)
  refine ⟨?_, inspect_evaluated r⟩
  simpa [pack] using done.pack_steps

#print axioms Heap.inspect_evaluated
#print axioms Heap.evaluated_ne_evaluating
#print axioms unpack_evaluated
#print axioms pack_unpack
#print axioms unpack_pack
#print axioms inspect_pack
#print axioms pack_complete
#print axioms inspect_at
#print axioms pack_write
#print axioms Change.pack_step
#print axioms Change.unpack_step
#print axioms History.pack_steps
#print axioms History.unpack_steps
#print axioms history_iff
#print axioms all_cases
#print axioms retry_then_settle

end NixLean.Heap.Nested
