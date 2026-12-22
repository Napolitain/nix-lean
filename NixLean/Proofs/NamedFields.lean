import NixLean.Eval.Builtins.Attrs
import NixLean.Proofs.EvalState

/-! The input to this specification is the finite stream of entries
    produced by successful name inspections. It need not have unique names,
    complete entries or consistent source metadata. -/
namespace NixLean.Runtime.NamedFields
open Std TreeMap

structure Row where
  name : String
  entry : Attrs
  positions : Positions

/-- Look directly in the original sequence, independently of the output maps. -/
def first (xs : List Row) (k : String) : Option Row :=
  xs.find? (fun r => r.name == k)

def MissingWinner (xs : List Row) : Prop :=
  ∃ k r, first xs k = some r ∧ r.entry["value"]? = none

/-- This adapter is proof-only. The builtin passes each row's components
    directly to step and never constructs a second list. -/
def add (s : NamedFields) (r : Row) : NamedFields :=
  s.step r.name r.entry r.positions

def collect (xs : List Row) : NamedFields := xs.foldl add {}

private def Matches (s : NamedFields) (k : String) : Option Row → Prop
  | none => s.fields[k]? = none ∧ s.positions[k]? = none
  | some r => ∃ a, r.entry["value"]? = some a ∧ s.fields[k]? = some a ∧
      s.positions[k]? = r.positions["value"]?

/-- A missing winner makes both maps unobservable. -/
private inductive Correct (s : NamedFields) (xs : List Row) : Prop where
  | success (ok : s.missing = false) (reads : ∀ k, Matches s k (first xs k))
  | failure (err : s.missing = true) (bad : MissingWinner xs)

private theorem first_snoc (xs : List Row) (r : Row) (k : String) :
    first (xs ++ [r]) k = (first xs k).or (if r.name = k then some r else none) := by
  simp [first, List.find?_append]

private theorem step_correct (s : NamedFields) (xs : List Row) (r : Row)
    (h : Correct s xs) : Correct (add s r) (xs ++ [r]) := by
  cases h with
  | failure err bad =>
    have unchanged : add s r = s := by simp [add, step, err]
    rw [unchanged]
    obtain ⟨k, old, found, missing⟩ := bad
    exact .failure err ⟨k, old, by simp [first_snoc, found], missing⟩
  | success ok reads =>
    have atName := reads r.name
    cases seen : first xs r.name with
    | some old =>
      rw [seen] at atName
      obtain ⟨a, _, stored, _⟩ := atName
      have unchanged : add s r = s := by
        simp [add, step, contains_eq_isSome_getElem?, stored]
      rw [unchanged]
      apply Correct.success ok
      intro k
      by_cases same : r.name = k
      · subst k
        simpa [first_snoc, seen] using reads r.name
      · simpa [first_snoc, same] using reads k
    | none =>
      rw [seen] at atName
      obtain ⟨empty, blank⟩ := atName
      cases value : r.entry["value"]? with
      | none =>
        apply Correct.failure
        · simp [add, step, ok, contains_eq_isSome_getElem?, empty, value]
        · exact ⟨r.name, r, by simp [first_snoc, seen], value⟩
      | some a =>
        apply Correct.success
        · simp [add, step, ok, contains_eq_isSome_getElem?, empty, value]
        intro k
        by_cases same : r.name = k
        · subst k
          cases site : r.positions["value"]? <;>
            simp [first_snoc, seen, Matches, add, step, ok, contains_eq_isSome_getElem?,
              empty, blank, value, site]
        · cases site : r.positions["value"]? <;>
            simpa [first_snoc, same, Matches, add, step, ok,
              contains_eq_isSome_getElem?, getElem?_insert, empty, value, site] using reads k

private theorem correct (xs : List Row) : Correct (collect xs) xs := by
  suffices ∀ (s : NamedFields) (pre : List Row), Correct s pre →
      Correct (xs.foldl add s) (pre ++ xs) by
    simpa [collect] using this {} [] (.success rfl (by intro k; simp [first, Matches]))
  induction xs with
  | nil => simp
  | cons r rs ih =>
    intro s pre h
    simpa using ih _ _ (step_correct s pre r h)

/-- The only reason for a missing-value error in an inspected stream is
    that the first entry for some name lacks a value address. -/
theorem missing_iff (xs : List Row) : (collect xs).missing = true ↔ MissingWinner xs := by
  cases correct xs with
  | failure err bad => exact ⟨fun _ => bad, fun _ => err⟩
  | success ok reads =>
    rw [ok]
    refine ⟨by intro h; contradiction, ?_⟩
    rintro ⟨k, r, found, missing⟩
    have read := reads k
    rw [found] at read
    obtain ⟨a, value, _⟩ := read
    rw [missing] at value
    contradiction

/-- On success, the first row alone determines both lookups. A name with
    no row has no address or position. -/
theorem first_wins (xs : List Row) (ok : (collect xs).missing = false) (k : String) :
    (collect xs).fields[k]? = (first xs k).bind (fun r => r.entry["value"]?) ∧
    (collect xs).positions[k]? = (first xs k).bind (fun r => r.positions["value"]?) := by
  cases correct xs with
  | failure err _ => rw [ok] at err; contradiction
  | success _ reads =>
    have read := reads k
    cases found : first xs k with
    | none => rw [found] at read; exact read
    | some r =>
      rw [found] at read
      obtain ⟨a, value, addr, site⟩ := read
      exact ⟨addr.trans value.symm, site⟩

/-- Arbitrary later duplicates cannot repair a missing first value. -/
theorem cannot_repair (pre post : List Row) (r : Row)
    (fresh : first pre r.name = none) (missing : r.entry["value"]? = none) :
    (collect (pre ++ r :: post)).missing = true := by
  apply (missing_iff _).mpr
  refine ⟨r.name, r, ?_, missing⟩
  unfold first at fresh ⊢
  rw [List.find?_append, fresh]
  simp

attribute [local instance] EvalState.laws

/-- Reference inspection reads the name and interns it, without reading a
    value or consulting earlier entries. -/
def inspectRow (ops : Ops) (p : Pos) (item : Addr) : EvalM Row := do
  let (entry, positions) ← fieldsWithSites p (← ops.force p item)
  let site := positions.getD "name" p
  let name ← asName site (← ops.force site (← requireField p entry "name"))
  internName name
  return ⟨name, entry, positions⟩

private def visit (ops : Ops) (p : Pos) (item : Addr) (s : NamedFields) :
    EvalM (ForInStep NamedFields) := do
  let r ← inspectRow ops p item
  pure (.yield (add s r))

private theorem inspect_all (ops : Ops) (p : Pos) (xs : List Addr) (s : NamedFields) :
    forIn xs s (visit ops p) = (do
      let rows ← xs.mapM (inspectRow ops p)
      pure (rows.foldl add s) : EvalM NamedFields) := by
  induction xs generalizing s with
  | nil => simp
  | cons i xs ih =>
    rw [List.forIn_cons, List.mapM_cons]
    simp only [visit, bind_assoc, pure_bind, List.foldl_cons]
    apply congrArg (Bind.bind _)
    funext r
    exact ih _

/-- The production loop agrees with inspecting and interning all names
    before deciding whether a winning value was missing. A later name
    failure is therefore observed even if an earlier winner lacks a value. -/
theorem listToAttrs_staged (ops : Ops) (p : Pos) (a : Addr) :
    listToAttrs ops p a = (do
      let xs ← listArg ops p a
      let rows ← xs.toList.mapM (inspectRow ops p)
      let out := collect rows
      if out.missing then failAt p "missing" "attribute 'value' missing"
      else newAttrs out.fields out.positions : EvalM Value) := by
  unfold listToAttrs
  apply congrArg (Bind.bind _)
  funext xs
  have h := inspect_all ops p xs.toList {}
  rw [Array.forIn_toList] at h
  unfold visit at h
  simp only [inspectRow, add, bind_assoc, pure_bind] at h
  rw [h]
  simp [collect]
  apply congrArg (Bind.bind _)
  funext rows
  by_cases missing : (rows.foldl add ({} : NamedFields)).missing = true <;> simp [missing]
  rfl

/-- Observe the identity and every ordinary lookup, without exposing
    details of the balanced tree representing the set. -/
inductive View where
  | attrs (lookup : String → Option Addr × Option Pos) (identity : Nat)
  | other

def view : Value → View
  | .attrs m sites id => .attrs (fun k => (m[k]?, sites[k]?)) id
  | _ => .other

open scoped Classical in
/-- This specification uses only source rows. It never constructs the
    winner maps and looks up each name from the beginning of the stream. -/
noncomputable def answer (p : Pos) (rows : List Row) : EvalM View :=
  if MissingWinner rows then failAt p "missing" "attribute 'value' missing"
  else do
    let lookup := fun k => ((first rows k).bind (fun r => r.entry["value"]?),
      (first rows k).bind (fun r => r.positions["value"]?))
    if rows.isEmpty then return .attrs lookup 1
    let fresh := (← get).nextAttrs
    modify fun s => {s with nextAttrs := fresh + 1}
    return .attrs lookup fresh

private theorem empty_exact (xs : List Row) (ok : (collect xs).missing = false) :
    (collect xs).fields.isEmpty = xs.isEmpty := by
  cases xs with
  | nil => rfl
  | cons r rs =>
    cases correct (r :: rs) with
    | failure err _ => rw [ok] at err; contradiction
    | success _ reads =>
      have read := reads r.name
      simp only [first, List.find?_cons, beq_self_eq_true, Matches] at read
      obtain ⟨_, _, stored, _⟩ := read
      apply Bool.eq_false_iff.mpr
      intro empty
      rw [getElem?_eq_none (isEmpty_iff_forall_not_mem.mp empty r.name)] at stored
      contradiction

/-- The production operation agrees with the direct first-row specification,
    including names, source sites, allocation of an identity and all earlier
    evaluator effects. No premise about the success of inspection is needed. -/
theorem listToAttrs_view (ops : Ops) (p : Pos) (a : Addr) :
    (listToAttrs ops p a >>= fun v => pure (view v)) = (do
      let xs ← listArg ops p a
      let rows ← xs.toList.mapM (inspectRow ops p)
      answer p rows : EvalM View) := by
  rw [listToAttrs_staged]
  simp only [bind_assoc]
  apply congrArg (Bind.bind _)
  funext xs
  apply congrArg (Bind.bind _)
  funext rows
  unfold answer
  by_cases bad : MissingWinner rows
  · have missing := (missing_iff rows).mpr bad
    simp only [bad, missing, ↓reduceIte]
    rfl
  · have ok := Bool.eq_false_iff.mpr (mt (missing_iff rows).mp bad)
    have reads : (fun k => ((collect rows).fields[k]?, (collect rows).positions[k]?)) =
        (fun k => ((first rows k).bind (fun r => r.entry["value"]?),
          (first rows k).bind (fun r => r.positions["value"]?))) :=
      funext fun k => Prod.ext (first_wins rows ok k).1 (first_wins rows ok k).2
    simp only [bad, ok, Bool.false_eq_true, ↓reduceIte, newAttrs, empty_exact rows ok]
    cases rows.isEmpty <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind,
      view, reads]

end NixLean.Runtime.NamedFields
