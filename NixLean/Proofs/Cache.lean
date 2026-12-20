import NixLean.Runtime.Cache
import NixLean.Proofs.Scalar

namespace NixLean.Cache
open Core

private theorem occurrences_iff (term : Term) (x : String) :
    x ∈ occurrences term ↔ term.free x := by
  induction term <;> simp_all [occurrences, Term.free, and_comm, or_assoc]

/-- The snapshot contains exactly the names with at least one free occurrence. -/
theorem dependencies_exact (term : Term) (x : String) :
    x ∈ dependencies term ↔ term.free x := by
  rw [dependencies, List.mem_eraseDups, occurrences_iff]

/-- The executable comparison distinguishes absent inputs, successful scalars
    and diagnostics that differ only in their source positions. -/
theorem same_exact (a b : Option Outcome) : same a b ↔ a = b := by
  cases a with
  | none => cases b <;> simp [same]
  | some a =>
    cases b with
    | none => simp [same]
    | some b =>
      cases a with
      | ok x => cases b <;> simp [same]
      | error d =>
        cases b with
        | ok _ => simp [same]
        | error f =>
          obtain ⟨_, _, ⟨_, _, _⟩⟩ := d
          obtain ⟨_, _, ⟨_, _, _⟩⟩ := f
          simp [same, and_assoc]

/-- This predicate compares only the first visible input for each free name. -/
def AgreeInputs (term : Term) (old new : Inputs) : Prop :=
  ∀ x, term.free x → old.lookup x = new.lookup x

theorem matches_snapshot (term : Term) (old new : Inputs) :
    matchesInputs (snapshot term old) new ↔ AgreeInputs term old new := by
  simp [matchesInputs, snapshot, List.all_eq_true, same_exact, dependencies_exact, AgreeInputs]

theorem snapshot_exact (term : Term) (old new : Inputs) :
    snapshot term old = snapshot term new ↔ AgreeInputs term old new := by
  simp [snapshot, List.map_inj_left, dependencies_exact, AgreeInputs]

private theorem lookup_environment (p : Pos) (x : String) (inputs : Inputs) :
    lookup p x (environment inputs) =
      match inputs.lookup x with
      | some v => v
      | none => .error ⟨"undefined", s!"undefined variable '{x}'", p⟩ := by
  induction inputs with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨y, v⟩ := pair
    cases h : x == y <;> simp only [lookup, environment, List.map_cons, List.lookup_cons, h]
    exact ih

/-- Input agreement implies equality of the complete semantic outcomes.
    In particular an absent name still fails at the relevant use site. -/
theorem eval_eq_of_agree {term : Term} {old new : Inputs} (h : AgreeInputs term old new) :
    eval term (environment old) = eval term (environment new) := by
  apply eval_congr
  intro p x hx
  rw [lookup_environment, lookup_environment, h x hx]

/-- The executable guard is equivalent to validity at the new inputs under
    the entry's sole invariant, a valid origin in some previous environment. -/
theorem guard_exact {term : Term} (entry : Entry term) (new : Inputs) :
    matchesInputs entry.saved new ↔ entry.current new := by
  obtain ⟨prior, hs, ha⟩ := entry.origin
  rw [Entry.current, ValidAt, hs, ha, matches_snapshot, snapshot_exact]
  exact ⟨fun h => ⟨h, eval_eq_of_agree h⟩, And.left⟩

theorem refresh_valid (term : Term) (prior : Option (Entry term)) (new : Inputs) :
    (refresh term prior new).entry.current new := by
  cases prior with
  | none => exact ⟨rfl, rfl⟩
  | some entry =>
    rw [refresh]
    split
    · rename_i h
      exact (guard_exact entry new).mp h
    · exact ⟨rfl, rfl⟩

/-- Incremental evaluation agrees with fresh evaluation for every terminating
    scalar term and every input sequence. Prior entries carry their invariant
    in Prop, so successful reevaluation is never needed as a premise. -/
theorem refresh_correct (term : Term) (prior : Option (Entry term)) (new : Inputs) :
    (refresh term prior new).entry.answer = eval term (environment new) :=
  (refresh_valid term prior new).2

/-- A hit happens exactly when all free inputs are unchanged. Coincidentally
    equal outputs after a dependency changed are still recomputed. -/
theorem hit_exact {term : Term} (entry : Entry term) (old new : Inputs)
    (current : entry.current old) :
    (refresh term (some entry) new).hit ↔ AgreeInputs term old new := by
  rw [refresh, current.1, ← matches_snapshot]
  split <;> simp_all

theorem repeat_hit (term : Term) (prior : Option (Entry term)) (inputs : Inputs) :
    let entry := (refresh term prior inputs).entry
    refresh term (some entry) inputs = ⟨entry, true⟩ := by
  have h := (guard_exact _ _).mpr (refresh_valid term prior inputs)
  generalize he : (refresh term prior inputs).entry = entry at h ⊢
  simp only [refresh, h, ↓reduceIte]

/-- All keys survive in order, all results match fresh evaluation and every
    resulting entry is valid for reuse after the batch. -/
theorem batch_correct (items : List Item) (inputs : Inputs) :
    (refreshBatch items inputs).map Item.term = items.map Item.term ∧
    answers (refreshBatch items inputs) =
      items.map (fun i => eval i.term (environment inputs)) ∧
    ∀ i ∈ refreshBatch items inputs, i.update.entry.current inputs := by
  constructor
  · simp [refreshBatch, Function.comp_def]
  constructor
  · simp [answers, refreshBatch, Function.comp_def, refresh_correct]
  · intro i hi
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp hi
    exact refresh_valid old.term (some old.update.entry) inputs

end NixLean.Cache
