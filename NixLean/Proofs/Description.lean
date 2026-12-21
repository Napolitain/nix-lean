import NixLean.Store.ATerm

namespace NixLean.Store

/-- Masking changes exactly the named output variables, including variables
    absent in the original environment. -/
theorem maskEnv_lookup (env : Environment) (outputs : List String) (key : String) :
    (maskEnv env outputs)[key]? = if key ∈ outputs then some "" else env[key]? := by
  induction outputs generalizing env with
  | nil => simp [maskEnv]
  | cons name tail ih =>
    change (maskEnv (env.insert name "") tail)[key]? = _
    rw [ih, Std.TreeMap.getElem?_insert]
    by_cases h : name = key
    · subst name; simp
    · simp [h, Ne.symm h]

/-- The ATerm renderer merges a separate output table, while the JSON
    description masks environment variables in place. Both yield the same
    sorted sequence of name/value pairs for arbitrary inputs. -/
theorem masked_environment_agreement (env : Environment) (outputs : List String) :
    (env ∪ maskEnv {} outputs).toList = (maskEnv env outputs).toList := by
  apply Std.TreeMap.equiv_iff_toList_eq.mp
  apply Std.TreeMap.Equiv.of_forall_constGet?_eq
  intro key
  rw [Std.TreeMap.getElem?_union, maskEnv_lookup, maskEnv_lookup]
  by_cases h : key ∈ outputs <;> simp [h]

private theorem insert_fold (paths : Names) (keys : List String) (p : String) :
    p ∈ keys.foldl (fun acc k => acc.insert k) paths ↔ p ∈ paths ∨ p ∈ keys := by
  induction keys generalizing paths with
  | nil => simp
  | cons key tail ih =>
    rw [List.foldl_cons, ih]
    simp only [Std.TreeSet.mem_insert, Std.compare_eq_iff_eq, List.mem_cons]
    grind

theorem Inputs.references_exact (r : Inputs) (p : String) :
    p ∈ r.references ↔ p ∈ r.sources ∨ p ∈ r.producers := by
  rw [references, insert_fold, Std.TreeMap.mem_keys]

/-- No deep dependency can silently collapse into an opaque source. -/
theorem Inputs.record_none_iff (r : Inputs) (deps : List Dependency) :
    r.record deps = none ↔ ∃ p, Dependency.allOutputs p ∈ deps := by
  induction deps generalizing r with
  | nil => simp [record]
  | cons dep rest ih =>
    cases dep <;> simp [record, ih]

theorem Inputs.record_sources {before after : Inputs} {deps : List Dependency}
    (h : before.record deps = some after) (p : String) :
    p ∈ after.sources ↔ p ∈ before.sources ∨ Dependency.path p ∈ deps := by
  induction deps generalizing before with
  | nil =>
    simp [record] at h
    subst after
    simp
  | cons dep rest ih =>
    cases dep with
    | allOutputs => simp [record] at h
    | path path =>
      rw [ih (before := before.addSource path) h]
      simp only [addSource, Std.TreeSet.mem_insert, Std.compare_eq_iff_eq, List.mem_cons,
        Dependency.path.injEq]
      grind
    | output path name =>
      rw [ih (before := before.addOutput path name) h]
      simp [addOutput]

/-- Repeated outputs are idempotent and outputs with the same spelling
    from different producers stay distinct. -/
theorem Inputs.record_outputs {before after : Inputs} {deps : List Dependency}
    (h : before.record deps = some after) (p n : String) :
    n ∈ after.producers.getD p {} ↔
      n ∈ before.producers.getD p {} ∨ Dependency.output p n ∈ deps := by
  induction deps generalizing before with
  | nil =>
    simp [record] at h
    subst after
    simp
  | cons dep rest ih =>
    cases dep with
    | allOutputs => simp [record] at h
    | path path =>
      rw [ih (before := before.addSource path) h]
      simp [addSource]
    | output path name =>
      rw [ih (before := before.addOutput path name) h]
      simp only [addOutput, Std.TreeMap.getD_insert, Std.compare_eq_iff_eq, List.mem_cons,
        Dependency.output.injEq]
      by_cases hp : path = p
      · subst path
        simp only [ite_true, Std.TreeSet.mem_insert, Std.compare_eq_iff_eq]
        grind
      · simp [hp, Ne.symm hp]

theorem Inputs.record_references {before after : Inputs} {deps : List Dependency}
    (h : before.record deps = some after) (p : String) :
    p ∈ after.references ↔ p ∈ before.references ∨ Dependency.path p ∈ deps ∨
      ∃ name, Dependency.output p name ∈ deps := by
  induction deps generalizing before with
  | nil =>
    simp [record] at h
    subst after
    simp
  | cons dep rest ih =>
    cases dep with
    | allOutputs => simp [record] at h
    | path path =>
      rw [ih (before := before.addSource path) h]
      simp [references_exact, addSource]
      grind
    | output path name =>
      rw [ih (before := before.addOutput path name) h]
      simp [references_exact, addOutput]
      grind

end NixLean.Store
