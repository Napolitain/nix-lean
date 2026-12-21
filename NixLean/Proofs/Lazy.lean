import NixLean.Eval.Lazy
import NixLean.Proofs.Heap

namespace NixLean.Lazy

inductive Halted : State → Prop
  | done : Halted ⟨.ret r, h, [], t⟩

theorem Step.tick_eq {s u : State} (proof : Step s u) : tick s = some u := by
  cases proof with
  | var found => simp [tick, found]
  | unbound missing => simp [tick, missing]
  | force found => simp [tick, found, Heap.inspect]
  | hit cached => simp [tick, cached, Heap.inspect_evaluated]
  | cycle running => simp [tick, running, Heap.inspect]
  | absent missing => simp [tick, missing]
  | reserved pending => simp [tick, pending, Heap.inspect]
  | memo running => simp [tick, running]
  | @invalidUpdate h a _ _ _ bad =>
    simp only [tick]
  | pass uncaught =>
    simp only [tick]
  | _ => rfl

theorem Step.deterministic {s u v : State} (first : Step s u) (second : Step s v) :
    u = v :=
  Option.some.inj (first.tick_eq.symm.trans second.tick_eq)

/-- Progress covers open terms and malformed machine states as well. -/
theorem progress (s : State) : Halted s ∨ ∃ u, Step s u := by
  obtain ⟨ctrl, h, k, t⟩ := s
  cases ctrl with
  | eval e env =>
    right
    cases e with
    | var i =>
      cases found : env[i]? with
      | none => exact ⟨_, .unbound found⟩
      | some a => exact ⟨_, .var found⟩
    | atom => exact ⟨_, .atom⟩
    | lam => exact ⟨_, .lam⟩
    | app => exact ⟨_, .app⟩
    | letRec => exact ⟨_, .letRec⟩
    | seq => exact ⟨_, .seq⟩
    | raise => exact ⟨_, .raise⟩
    | recover => exact ⟨_, .recover⟩
  | demand a =>
    right
    cases found : h[a]? with
    | none => exact ⟨_, .absent found⟩
    | some c =>
      cases c with
      | reserved => exact ⟨_, .reserved found⟩
      | evaluating => exact ⟨_, .cycle found⟩
      | succeeded v => exact ⟨_, .hit (result := .ok v) found⟩
      | failed e => exact ⟨_, .hit (result := .error e) found⟩
      | suspended job =>
        obtain ⟨e, env⟩ := job
        exact ⟨_, .force found⟩
  | ret r =>
    cases k with
    | nil => exact .inl .done
    | cons f k =>
      right
      cases f with
      | update a =>
        by_cases running : h[a]? = some .evaluating
        · exact ⟨_, .memo running⟩
        · exact ⟨_, .invalidUpdate running⟩
      | arg =>
        cases r with
        | error => exact ⟨_, .appError⟩
        | ok v =>
          cases v with
          | atom => exact ⟨_, .badCall⟩
          | closure => exact ⟨_, .enter⟩
      | thenDo =>
        cases r with
        | error => exact ⟨_, .seqError⟩
        | ok => exact ⟨_, .next⟩
      | handler =>
        by_cases thrown : r = .error .thrown
        · subst r; exact ⟨_, .handle⟩
        · exact ⟨_, .pass thrown⟩

theorem tick_iff {s u : State} : tick s = some u ↔ Step s u := by
  refine ⟨fun h => ?_, Step.tick_eq⟩
  rcases progress s with terminal | ⟨next, proof⟩
  · cases terminal; contradiction
  · rw [proof.tick_eq] at h
    cases h
    exact proof

theorem stopped_iff {s : State} : tick s = none ↔ Halted s := by
  constructor
  · intro done
    rcases progress s with terminal | ⟨next, proof⟩
    · exact terminal
    · rw [proof.tick_eq] at done; contradiction
  · intro terminal; cases terminal; rfl

theorem Evaluates.complete {s u : State} {n fuel : Nat} (h : Evaluates s n u)
    (budget : n ≤ fuel) : run fuel s = some u := by
  induction h generalizing fuel with
  | done => cases fuel <;> rfl
  | step first _ ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      rw [run, first.tick_eq]
      exact ih (by omega)

theorem run_sound {s u : State} {fuel : Nat} (h : run fuel s = some u) :
    ∃ n ≤ fuel, Evaluates s n u := by
  induction fuel generalizing s with
  | zero =>
    cases step : tick s with
    | none =>
      cases stopped_iff.mp step
      cases h
      exact ⟨0, Nat.le_refl _, .done⟩
    | some next => simp [run, step] at h
  | succ k ih =>
    rw [run] at h
    cases step : tick s with
    | none =>
      rw [step] at h
      cases stopped_iff.mp step
      cases h
      exact ⟨0, Nat.zero_le _, .done⟩
    | some next =>
      rw [step] at h
      obtain ⟨n, le, rest⟩ := ih h
      exact ⟨n+1, Nat.succ_le_succ le, .step (tick_iff.mp step) rest⟩

theorem run_iff {s u : State} {fuel : Nat} :
    run fuel s = some u ↔ ∃ n ≤ fuel, Evaluates s n u :=
  ⟨run_sound, fun ⟨_, le, h⟩ => h.complete le⟩

theorem diverges_iff (s : State) : Diverges s ↔ ∀ fuel, run fuel s = none := by
  constructor
  · intro div fuel
    cases h : run fuel s with
    | none => rfl
    | some u =>
      obtain ⟨n, _, evaluation⟩ := run_sound h
      exact False.elim (div n u evaluation)
  · intro endless n u evaluation
    have result := evaluation.complete (Nat.le_refl n)
    rw [endless] at result
    contradiction

theorem Step.history {s next : State} (h : Step s next) :
    Heap.History s.heap next.heap := by
  cases h with
  | letRec | enter => exact .alloc (.refl _) _
  | force suspended => exact .update (.refl _) suspended (.start _)
  | memo running => exact .update (.refl _) running (.finish _)
  | _ => exact .refl _

theorem Evaluates.history {s u : State} {n : Nat} (evaluation : Evaluates s n u) :
    Heap.History s.heap u.heap := by
  induction evaluation with
  | done => exact .refl _
  | step first _ ih => exact first.history.trans ih

/-- A start is recorded at most once and must correspond to a running
    or completed cell. A trace contains no allocation-only entries. -/
private def marked : Heap.Cell Task Value Error → Prop
  | .evaluating | .succeeded _ | .failed _ => True
  | _ => False

private theorem marked_evaluated (r : Result) : marked (.evaluated r) := by
  cases r <;> trivial

private structure Good (h : Store) (t : List Heap.Addr) : Prop where
  unique : t.Nodup
  accounted : ∀ a ∈ t, ∃ c, h[a]? = some c ∧ marked c

private theorem Good.alloc {h : Store} {t} (good : Good h t) (fresh) :
    Good (h.push fresh) t := by
  refine ⟨good.unique, fun a mem => ?_⟩
  obtain ⟨cell, found, active⟩ := good.accounted a mem
  have lt := (Array.getElem?_eq_some_iff.mp found).choose
  exact ⟨cell, by rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt lt)]; exact found, active⟩

private theorem Good.write {h : Store} {t} (good : Good h t) (a : Heap.Addr)
    (lt : a < h.size) (c : Heap.Cell Task Value Error) (mc : marked c) :
    Good (Heap.write h a c) t := by
  refine ⟨good.unique, fun j mem => ?_⟩
  by_cases same : a = j
  · subst j
    exact ⟨c, by simp [Heap.write, lt], mc⟩
  · rw [Heap.write, Array.getElem?_setIfInBounds, ite_eq_right same]
    exact good.accounted j mem

private theorem Good.start {h : Store} {t a job} (good : Good h t)
    (found : h[a]? = some (.suspended job)) :
    Good (Heap.write h a .evaluating) (a :: t) := by
  have lt := (Array.getElem?_eq_some_iff.mp found).choose
  have fresh : a ∉ t := by
    intro mem
    obtain ⟨c, here, active⟩ := good.accounted a mem
    rw [found] at here
    cases here
    exact active
  refine ⟨List.nodup_cons.mpr ⟨fresh, good.unique⟩, fun j mem => ?_⟩
  rcases List.mem_cons.mp mem with same | earlier
  · subst j; exact ⟨.evaluating, by simp [Heap.write, lt], trivial⟩
  · exact (good.write a lt .evaluating trivial).accounted j earlier

private theorem Step.good {s u : State} (step : Step s u) (ok : Good s.heap s.starts) :
    Good u.heap u.starts := by
  cases step with
  | letRec | enter => exact ok.alloc _
  | force found => exact ok.start found
  | memo running =>
    exact ok.write _ (Array.getElem?_eq_some_iff.mp running).choose (.evaluated _) (marked_evaluated _)
  | _ => exact ok

theorem Steps.stable {s u : State} (steps : Steps s u) {a : Heap.Addr} {r : Result}
    (stored : s.heap[a]? = some (.evaluated r)) : u.heap[a]? = some (.evaluated r) := by
  induction steps with
  | refl => exact stored
  | next _ step ih => exact step.history.stable ih

private def Covered (s : State) : Prop :=
  ∀ a, s.heap[a]? = some .evaluating → Frame.update a ∈ s.stack

private theorem Step.covered {s u : State} (step : Step s u) (updates : Covered s) : Covered u := by
  cases step <;> simp only [Covered, List.mem_cons, Heap.write, Array.getElem?_setIfInBounds,
    Array.getElem?_push] at updates ⊢
  all_goals
    intro a ha
    try split at ha
  all_goals
    first
    | exact updates a ha
    | exact Or.inr (updates a ha)
    | simpa using updates a ha
    | contradiction
    | simp_all
  all_goals
    rcases updates a ha with same | below
    · subst a; contradiction
    · exact below

/-- This covers prefixes of divergent executions as well as terminating ones.
    Every start has either a pending update or a durable result. -/
theorem prefix_shares {e : Term} {u : State} (steps : Steps (initial e) u) :
    u.starts.Nodup ∧ ∀ a ∈ u.starts,
      (u.heap[a]? = some .evaluating ∧ Frame.update a ∈ u.stack) ∨
      ∃ r, u.heap[a]? = some (.evaluated r) := by
  have inv : Good u.heap u.starts ∧ Covered u := by
    induction steps with
    | refl => simp [initial, Covered]; exact ⟨by simp, by simp⟩
    | next _ step ih => exact ⟨step.good ih.1, step.covered ih.2⟩
  refine ⟨inv.1.unique, fun a mem => ?_⟩
  obtain ⟨cell, here, active⟩ := inv.1.accounted a mem
  cases cell with
  | evaluating => exact .inl ⟨here, inv.2 a here⟩
  | succeeded v => exact .inr ⟨.ok v, here⟩
  | failed e => exact .inr ⟨.error e, here⟩
  | _ => contradiction

theorem Evaluates.finishes {s u v : State} {n} (evaluation : Evaluates s n u)
    (prior : Steps v s) : Steps v u ∧ u.stack = [] := by
  induction evaluation with
  | done => exact ⟨prior, rfl⟩
  | step first _ ih => exact ih (.next prior first)

theorem run_shares {e : Term} {fuel : Nat} {u : State} (result : run fuel (initial e) = some u) :
    u.starts.Nodup ∧ ∀ a ∈ u.starts, ∃ r, u.heap[a]? = some (.evaluated r) := by
  obtain ⟨_, _, execution⟩ := run_sound result
  obtain ⟨steps, empty⟩ := execution.finishes (.refl _)
  simpa [empty] using prefix_shares steps

end NixLean.Lazy
