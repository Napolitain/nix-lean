import NixLean.Semantics.Scalar

namespace NixLean.Core

/-- Conversion succeeds with an integer precisely when its signed mathematical
    interpretation is the requested value. In particular no wrapped value is
    ever accepted. -/
theorem checked_exact (p : Pos) (n : Int) (x : Int64) :
    checked p n = .ok (.int x) ↔ x.toInt = n := by
  constructor
  · intro h
    unfold checked at h
    split at h
    · rename_i hbounds
      cases h
      exact Int64.toInt_ofInt_of_le hbounds.1 hbounds.2
    · contradiction
  · intro h
    subst n
    rw [checked, ite_eq_left (And.intro x.le_toInt x.toInt_lt), Int64.ofInt_toInt]

theorem checked_overflow (p : Pos) (n : Int) :
    checked p n = .error ⟨"overflow", "integer overflow", p⟩ ↔
      n < -(2^63) ∨ 2^63 ≤ n := by
  unfold checked
  split
  · simp only [reduceCtorEq, false_iff]
    omega
  · simp only [true_iff]
    omega

theorem append_exact (p : Pos) (x y z : String) :
    appendString p x y = .ok (.str z) ↔
      x.utf8ByteSize + y.utf8ByteSize ≤ maxStringBytes ∧ x ++ y = z := by
  unfold appendString
  split <;> simp_all <;> omega

theorem div_exact (p : Pos) (x y z : Int64) :
    binary p .div (.int x) (.int y) = .ok (.int z) ↔
      y ≠ 0 ∧ z.toInt = x.toInt.tdiv y.toInt := by
  by_cases h : y = 0
  · simp [binary, h]
  · simp [binary, h, checked_exact]

/-- Environments can differ in order, number of bindings and delayed work.
    Only the outcomes obtained from free names need to agree. -/
def Agree (t : Term) (ρ σ : Env) : Prop :=
  ∀ p x, t.free x → lookup p x ρ = lookup p x σ

theorem eval_congr (t : Term) {ρ σ : Env} (h : Agree t ρ σ) :
    eval t ρ = eval t σ := by
  induction t generalizing ρ σ with
  | literal | fail => rfl
  | var p x => exact h p x (by simp [Term.free])
  | unary p op arg ih =>
    have ha := ih (ρ := ρ) (σ := σ) (by simpa [Agree, Term.free] using h)
    simp only [eval, ha]
  | binary p op l r ihl ihr =>
    have hl := ihl (ρ := ρ) (σ := σ) fun q x hx => h q x (by simp [Term.free, hx])
    have hr := ihr (ρ := ρ) (σ := σ) fun q x hx => h q x (by simp [Term.free, hx])
    simp only [eval, hl, hr]
  | branch p c y n ihc ihy ihn =>
    have hc := ihc (ρ := ρ) (σ := σ) fun q x hx => h q x (by simp [Term.free, hx])
    have hy := ihy (ρ := ρ) (σ := σ) fun q x hx => h q x (by simp [Term.free, hx])
    have hn := ihn (ρ := ρ) (σ := σ) fun q x hx => h q x (by simp [Term.free, hx])
    simp only [eval, hc, hy, hn]
  | let1 x r b ihr ihb =>
    have hr := ihr (ρ := ρ) (σ := σ) fun q y hy => h q y (by simp [Term.free, hy])
    rw [eval, eval]
    apply ihb
    intro q y hy
    by_cases hxy : y = x
    · simp [lookup, hxy, hr]
    · have h' := h q y (by simp [Term.free, hxy, hy])
      simpa [lookup, List.lookup_cons, beq_eq_false_iff_ne.mpr hxy] using h'

theorem unused_let (x : String) (r b : Term) (ρ : Env) (hx : b.free x = false) :
    eval (.let1 x r b) ρ = eval b ρ := by
  rw [eval]
  apply eval_congr
  intro p y hy
  have hxy : y ≠ x := by
    intro h
    simp [h, hx] at hy
  simp [lookup, List.lookup_cons, beq_eq_false_iff_ne.mpr hxy]

end NixLean.Core
