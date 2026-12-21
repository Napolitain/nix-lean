import NixLean.Proofs.Lazy

namespace NixLean.Lazy

/-- Neither the argument nor its failure is forced by a constant function. -/
theorem ignores_argument (arg : Term) (n : Int64) :
    run 4 (initial (.app (.lam (.atom n)) arg)) =
      some ⟨.ret (.ok (.atom n)), #[.suspended (arg, [])], [], []⟩ := by
  rfl

theorem self_reference :
    run 6 (initial (.letRec (.var 0) (.var 0))) =
      some ⟨.ret (.error .recursion), #[.evaluated (.error .recursion)], [], [0]⟩ := by
  rfl

theorem failed_thunk_shared :
    run 12 (initial (.letRec .raise (.recover (.var 0) (.var 0)))) =
      some ⟨.ret (.error .thrown), #[.evaluated (.error .thrown)], [], [0]⟩ := by
  rfl

theorem successful_thunk_shared (n : Int64) :
    run 12 (initial (.letRec (.atom n) (.seq (.var 0) (.var 0)))) =
      some ⟨.ret (.ok (.atom n)), #[.evaluated (.ok (.atom n))], [], [0]⟩ := by
  rfl

/-- let f = x: f x; in f 0 -/
private def loopBody : Term := .app (.var 1) (.var 0)
private def loop : Term := .letRec (.lam loopBody) (.app (.var 0) (.atom 0))
private def cachedFunction : Heap.Cell Task Value Error :=
  .evaluated (.ok (.closure loopBody [0]))

private def cycleState (h : Store) (a : Heap.Addr) : State :=
  ⟨.eval loopBody [a, 0], h, [], [0]⟩

private theorem repeats (h : Store) (a : Heap.Addr) (cached : h[0]? = some cachedFunction) :
    ∀ n, run n (cycleState h a) = none
  | 0 => rfl
  | 1 => rfl
  | 2 => by simp [run, cycleState, loopBody, tick, cached, cachedFunction, Heap.inspect_evaluated]
  | 3 => by simp [run, cycleState, loopBody, tick, cached, cachedFunction, Heap.inspect_evaluated]
  | n+4 => by
    let h' := h.push (.suspended (.var 0, [a, 0]))
    have still : h'[0]? = some cachedFunction := by
      have lt := (Array.getElem?_eq_some_iff.mp cached).choose
      unfold h'
      rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt lt)]
      exact cached
    have again := repeats h' h.size still n
    simpa [run, cycleState, loopBody, tick, cached, cachedFunction, Heap.inspect_evaluated, h'] using again

/-- A function can diverge without reentering a running thunk. The proof
    covers every finite observation budget, not just a long test run. -/
theorem recursive_call_diverges : Diverges (initial loop) := by
  rw [diverges_iff]
  intro fuel
  by_cases large : fuel ≥ 7
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le large
    rw [hn, Nat.add_comm]
    exact repeats #[cachedFunction, .suspended (.atom 0, [0])] 1 rfl n
  · have casesBudget : fuel = 0 ∨ fuel = 1 ∨ fuel = 2 ∨ fuel = 3 ∨ fuel = 4 ∨ fuel = 5 ∨ fuel = 6 := by omega
    rcases casesBudget with h|h|h|h|h|h|h <;> subst fuel <;> rfl

end NixLean.Lazy
