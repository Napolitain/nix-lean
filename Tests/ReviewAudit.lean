import NixLean.Proofs.Surface

namespace NixLean.Review

/-- Without the fragment check, simultaneous equations can have many
    distinct solutions. The executable compiler rejects this cycle. -/
def cycle : Expr :=
  .letIn [.assign (.named "x") (.var "x")] (.var "x")

theorem cycle_observes (out : Core.Outcome) :
    Surface.Observes cycle [] {} [] out := by
  let σ : Core.Env := [("x", fun _ => out)]
  unfold cycle
  rw [Surface.Observes]
  refine ⟨?_, σ, ?_, ?_, ?_⟩
  · intro b hm
    rw [List.mem_singleton] at hm
    exact ⟨"x", .var "x", hm⟩
  · intro x rhs hm q
    rw [List.mem_singleton] at hm
    cases hm
    rw [Surface.Observes]
    rfl
  · intro q x outside
    have ne : x ≠ "x" := by
      intro h
      subst x
      exact outside (.var "x") (by simp)
    simp [Core.lookup, σ, List.lookup_cons, beq_eq_false_iff_ne.mpr ne]
  · rw [Surface.Observes]
    rfl

/-- A successful lowering would force two distinct scalar outcomes to be
    equal. The underdetermined equations cannot enter this compiler. -/
theorem cycle_rejected (t : Core.Term) : Pipeline.lower cycle ≠ .ok t := by
  intro h
  have yes := (Pipeline.surface_correct h {} _).mp (cycle_observes (.ok (.bool true)))
  have no := (Pipeline.surface_correct h {} _).mp (cycle_observes (.ok (.bool false)))
  cases yes.symm.trans no

#print axioms cycle_observes
#print axioms cycle_rejected

end NixLean.Review
