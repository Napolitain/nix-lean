import NixLean.Runtime.Heap

namespace NixLean.Heap

variable {τ ν ε : Type}

theorem inspect_evaluated (r : Except ε ν) :
    inspect (Cell.evaluated r : Cell τ ν ε) = .cached r := by
  cases r <;> rfl

@[simp] theorem evaluated_ne_evaluating (r : Except ε ν) :
    (Cell.evaluated r : Cell τ ν ε) ≠ .evaluating := by
  cases r <;> nofun

abbrev Store (τ ν ε : Type) := Array (Cell τ ν ε)

/-- Independent protocol for a legal history of a heap. A completed address
    has no outgoing rewrite. Fresh allocation is always at the end. -/
inductive Change : Cell τ ν ε → Cell τ ν ε → Prop
  | install (t) : Change .reserved (.suspended t)
  | constant (r) : Change .reserved (.evaluated r)
  | start (t) : Change (.suspended t) .evaluating
  | finish (r) : Change .evaluating (.evaluated r)
  | retry (t) : Change .evaluating (.suspended t)

inductive History : Store τ ν ε → Store τ ν ε → Prop
  | refl (h) : History h h
  | alloc {h h'} (pre : History h h') (c) : History h (h'.push c)
  | update {h h' a c c'} (pre : History h h') (atAddr : h'[a]? = some c)
      (step : Change c c') : History h (write h' a c')

theorem History.trans {h m n : Store τ ν ε} (left : History h m) (right : History m n) :
    History h n := by
  induction right with
  | refl => exact left
  | alloc _ c ih => exact .alloc ih c
  | update _ here change ih => exact .update ih here change

theorem History.size {h h' : Store τ ν ε} (steps : History h h') : h.size ≤ h'.size := by
  induction steps with
  | refl => exact Nat.le_refl _
  | alloc _ _ ih => rw [Array.size_push]; exact Nat.le_succ_of_le ih
  | update _ _ _ ih => simpa [write] using ih

/-- Neither forcing another address nor extending a recursive environment
    can invalidate a previously memoized value or exception. -/
theorem History.stable {h h' : Store τ ν ε} (steps : History h h')
    {a : Addr} {result : Except ε ν} (cached : h[a]? = some (.evaluated result)) :
    h'[a]? = some (.evaluated result) := by
  induction steps with
  | refl => exact cached
  | alloc _ _ ih =>
    have lt := (Array.getElem?_eq_some_iff.mp ih).choose
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt lt)]
    exact ih
  | @update _ b _ _ _ here step ih =>
    have different : b ≠ a := by
      intro same
      subst b
      rw [ih] at here
      cases here
      cases result <;> cases step
    rw [write, Array.getElem?_setIfInBounds, ite_eq_right different]
    exact ih

theorem start_marks_reentry {h : Store τ ν ε} {a : Addr} {work : τ}
    (found : h[a]? = some (.suspended work)) :
    History h (write h a .evaluating) ∧
    (write h a .evaluating)[a]?.map inspect = some .reentry := by
  have lt := (Array.getElem?_eq_some_iff.mp found).choose
  exact ⟨.update (.refl _) found (.start _), by simp [write, lt, inspect]⟩

theorem complete_legal (retry : ε → Bool) (work : τ) (result : Except ε ν) :
    Change .evaluating (complete retry work result) := by
  cases result with
  | ok v => exact .finish (.ok v)
  | error e =>
    cases h : retry e with
    | true => simpa [complete, h] using (Change.retry (ν := ν) (ε := ε) work)
    | false => simpa [complete, h, Cell.evaluated] using (Change.finish (τ := τ) (.error e : Except ε ν))

/-- For any nested work leaving the running cell in place, completion under
    a non-retryable outcome makes all subsequent legal demands cache hits. -/
theorem completion_persists {h next : Store τ ν ε} {a : Addr}
    (running : h[a]? = some .evaluating) (retry : ε → Bool) (work : τ) (result : Except ε ν)
    (permanent : ∀ e, result = .error e → retry e = false)
    (later : History (write h a (complete retry work result)) next) :
    next[a]?.map inspect = some (.cached result) := by
  have doneCell : complete retry work result = .evaluated result := by
    cases result with
    | ok => rfl
    | error e => simp [complete, Cell.evaluated, permanent e rfl]
  have lt := (Array.getElem?_eq_some_iff.mp running).choose
  have cached : (write h a (complete retry work result))[a]? = some (.evaluated result) := by
    simp [write, lt, doneCell]
  rw [later.stable cached, Option.map_some, inspect_evaluated]

theorem retry_restores {h : Store τ ν ε} {a : Addr}
    (running : h[a]? = some .evaluating) (retry : ε → Bool) (work : τ) (e : ε)
    (transient : retry e = true) :
    (write h a (complete retry work (.error e)))[a]?.map inspect = some (.run work) := by
  have lt := (Array.getElem?_eq_some_iff.mp running).choose
  simp [write, lt, complete, transient, inspect]

end NixLean.Heap
