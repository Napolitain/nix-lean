import NixLean.Proofs.StringContext

namespace NixLean.NixString

/-- Only references to all outputs become plain paths. The selected
    outputs and unrelated paths retain their identity. -/
theorem discardOutputs_exact (s : NixString) (d : Dependency) :
    s.discardOutputs.text = s.text ∧
    (d ∈ s.discardOutputs.context ↔
      (d ∈ s.context ∧ (∀ key, d ≠ .allOutputs key)) ∨
      ∃ key, d = .path key ∧ Dependency.allOutputs key ∈ s.context) := by
  constructor
  · rfl
  simp only [discardOutputs, Context.mem_distinct, List.mem_map]
  constructor
  · rintro ⟨dep, mem, rfl⟩
    cases dep with
    | path key => exact .inl ⟨mem, by simp [Dependency.asPath]⟩
    | output key name => exact .inl ⟨mem, by simp [Dependency.asPath]⟩
    | allOutputs key => exact .inr ⟨key, rfl, mem⟩
  · rintro (⟨mem, keep⟩ | ⟨key, rfl, mem⟩)
    · refine ⟨d, mem, ?_⟩
      cases d with
      | allOutputs key => exact False.elim (keep key rfl)
      | _ => rfl
    · exact ⟨.allOutputs key, mem, rfl⟩

/-- The transformation may only deepen a single derivation dependency or
    reuse a dependency which is already deep. Duplicate entries count once. -/
theorem addOutputs_iff (s out : NixString) :
    s.addOutputs = some out ↔
    ∃ drv, (s.context.eraseDups = [.allOutputs drv] ∨
        (s.context.eraseDups = [.path drv] ∧ drv.endsWith ".drv" = true)) ∧
      out = ⟨s.text, [.allOutputs drv]⟩ := by
  cases h : s.context.eraseDups with
  | nil => simp [addOutputs, h]
  | cons d ds =>
    cases ds with
    | cons => simp [addOutputs, h]
    | nil =>
      cases d with
      | output => simp [addOutputs, h]
      | allOutputs drv => simp [addOutputs, h] <;> exact eq_comm
      | path drv =>
        cases suffix : drv.endsWith ".drv" <;> simp [addOutputs, h, suffix, and_assoc] <;> exact eq_comm

theorem addOutputs_idempotent {s out : NixString} (h : s.addOutputs = some out) :
    out.addOutputs = some out := by
  obtain ⟨drv, _, rfl⟩ := (addOutputs_iff s out).mp h
  exact (addOutputs_iff _ _).mpr ⟨drv, Or.inl rfl, rfl⟩

end NixLean.NixString
