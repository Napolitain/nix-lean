import NixLean.Store.Plan

namespace NixLean.Store

private theorem next_ok {x : Except ε α} {k : α → Except ε β} {v : β}
    (h : (x >>= k) = .ok v) : ∃ a, x = .ok a ∧ k a = .ok v := by
  cases x with
  | error msg => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem same_algorithm {x y : DeclaredHash} (h : ¬ (x != y) = true) : x = y := by
  cases x <;> cases y <;> first | rfl | contradiction

/-- Every successfully decoded declaration respects a recognized hint and
    has exactly the declared width in canonical hexadecimal digits. -/
theorem parsed_fixed_digest {raw hint : String} {method : Ingestion} {f : FixedOutput}
    (h : FixedOutput.parse raw hint method = .ok f) :
    f.hash.length = 2 * f.algorithm.bytes ∧
    f.hash.all "0123456789abcdef".toList.toArray.contains = true ∧
    (∀ a, DeclaredHash.ofLabel hint = some a → f.algorithm = a) := by
  unfold FixedOutput.parse at h
  obtain ⟨cand, _, result⟩ := next_ok h
  have digits (v : FixedOutput) (hv : v.canonical = true) :
      v.hash.length = 2 * v.algorithm.bytes ∧
      v.hash.all "0123456789abcdef".toList.toArray.contains = true := by
    rw [FixedOutput.canonical, Bool.and_eq_true, beq_iff_eq] at hv
    exact hv
  cases hs : DeclaredHash.ofLabel hint with
  | none =>
    rw [hs] at result
    dsimp only at result
    split at result
    · rename_i valid
      cases result
      exact ⟨(digits f valid).1, (digits f valid).2, by simp⟩
    · cases result
  | some a =>
    rw [hs] at result
    dsimp only at result
    split at result
    · cases result
    · rename_i compatible
      split at result
      · rename_i valid
        cases result
        exact ⟨(digits f valid).1, (digits f valid).2, by
          intro b eq
          cases eq
          exact (same_algorithm compatible).symm⟩
      · cases result

/-- A fixed output's consumer identity and path do not depend on which
    builder, arguments, inputs or environment produced it. The derivation
    file paths themselves may differ. Both computations must succeed. -/
theorem fixed_identity {sha : SHA256} {a b : Description} {x y : Plan}
    {left right : ProducerTable} {f : FixedOutput} (name : a.name = b.name)
    (fa : a.fixed = some f) (fb : b.fixed = some f)
    (ha : a.planUsing sha left = .ok x) (hb : b.planUsing sha right = .ok y) :
    x.outputPaths = y.outputPaths ∧ x.moduloHash = y.moduloHash := by
  unfold Description.planUsing at ha hb
  obtain ⟨_, _, ha⟩ := next_ok ha
  obtain ⟨_, _, hb⟩ := next_ok hb
  simp only [fa] at ha
  simp only [fb] at hb
  obtain ⟨pa, ah, ha⟩ := next_ok ha
  obtain ⟨pb, bh, hb⟩ := next_ok hb
  rw [name] at ah
  have eq := Except.ok.inj (ah.symm.trans bh)
  subst pb
  obtain ⟨_, _, ha⟩ := next_ok ha
  obtain ⟨_, _, hb⟩ := next_ok hb
  obtain ⟨_, _, ha⟩ := next_ok ha
  obtain ⟨_, _, hb⟩ := next_ok hb
  obtain ⟨_, _, ha⟩ := next_ok ha
  obtain ⟨_, _, hb⟩ := next_ok hb
  obtain ⟨ma, ae, ha⟩ := next_ok ha
  obtain ⟨mb, be, hb⟩ := next_ok hb
  have h := Except.ok.inj (ae.symm.trans be)
  subst mb
  cases ha
  cases hb
  exact ⟨rfl, rfl⟩

/-- Every successful plan fills every declared output and no others. -/
theorem plan_output_names {sha : SHA256} {d : Description} {x : Plan} {known : ProducerTable}
    (h : d.planUsing sha known = .ok x) :
    x.outputPaths.keys = d.outputs.toList ∧ ∀ value ∈ x.outputPaths.values, value ≠ "" := by
  unfold Description.planUsing at h
  obtain ⟨_, _, h⟩ := next_ok h
  obtain ⟨paths, _, h⟩ := next_ok h
  obtain ⟨_, filled, h⟩ := next_ok h
  obtain ⟨_, _, h⟩ := next_ok h
  obtain ⟨_, _, h⟩ := next_ok h
  obtain ⟨_, _, h⟩ := next_ok h
  cases h
  simp only [Description.unmaskedATerm] at filled
  split at filled
  · rename_i valid
    simpa [String.isEmpty_iff] using valid
  · cases filled

end NixLean.Store
