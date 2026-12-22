import NixLean.Runtime.FieldUpdates

namespace NixLean.Runtime.FieldUpdates
open Std TreeMap

private theorem erase_read (xs : List String) (p : Positions) (k : String) :
    (xs.foldl TreeMap.erase p)[k]? = if k ∈ xs then none else p[k]? := by
  induction xs generalizing p with
  | nil => simp
  | cons n xs ih =>
    rw [List.foldl_cons, ih, getElem?_erase]
    by_cases h : k ∈ xs
    · simp [h]
    · simp [h, eq_comm (a := k)]

theorem retain_read (sparse : Bool) (left : Positions) (right : Fields) (k : String) :
    (retain sparse left right)[k]? = if k ∈ right then none else left[k]? := by
  unfold retain
  split
  · simp only [foldl_eq_foldl_keys (f := TreeMap.erase), erase_read, mem_keys]
  · rw [getElem?_filter']
    simp only [← contains_iff_mem]
    cases right.contains k <;> cases left[k]? <;> rfl

theorem update_read (sparse : Bool) (left : Positions) (right : Fields) (sites : Positions)
    (k : String) :
    (update sparse left right sites)[k]? =
      sites[k]?.or (if k ∈ right then none else left[k]?) := by
  unfold update
  split
  · rename_i h
    have e : left[k]? = none := getElem?_eq_none ((isEmpty_iff_forall_not_mem.mp h) k)
    simp [e]
  · rw [getElem?_union, retain_read]

theorem update_preserves (left : Positions) (right : Fields) (sites : Positions) :
    (update true left right sites).toList = (update false left right sites).toList := by
  apply TreeMap.Equiv.toList_eq
  exact .of_forall_constGet?_eq fun k => by rw [update_read, update_read]

theorem add_read (single : Bool) (g : Groups) (x : String) (v : Nat) (k : String) :
    (add single g x v)[k]? =
      if x = k then some (v :: g[k]?.getD []) else g[k]? := by
  cases single <;> simp only [add, Bool.false_eq_true, ite_true, ite_false, getElem?_alter,
    getElem?_insert, getD_eq_getD_getElem?] <;> by_cases h : x = k <;> simp [h]

private def push (single : Bool) (g : Groups) (p : String × Nat) : Groups :=
  add single g p.1 p.2

private theorem absent (single : Bool) (g : Groups) (xs : List (String × Nat)) (k : String)
    (h : k ∉ xs.map Prod.fst) : (xs.foldl (push single) g)[k]? = g[k]? := by
  induction xs generalizing g with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, ih _ h.2, push, add_read, ite_eq_right (Ne.symm h.1)]

private theorem present (single : Bool) (g : Groups) (xs : List (String × Nat))
    (k : String) (v : Nat) (unique : (xs.map Prod.fst).Nodup) (h : (k,v) ∈ xs) :
    (xs.foldl (push single) g)[k]? = some (v :: g[k]?.getD []) := by
  induction xs generalizing g with
  | nil => cases h
  | cons p xs ih =>
    rw [List.map_cons, List.nodup_cons] at unique
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | rest
    · rw [absent _ _ _ _ unique.1, push, add_read, ite_eq_left rfl]
    · have ne : p.1 ≠ k := fun he => unique.1 (he ▸ List.mem_map.mpr ⟨(k,v), rest, rfl⟩)
      rw [ih _ unique.2 rest, push, add_read, ite_eq_right ne]

/-- Every input contributes at most one element to a given output.
    No test of the element or of the function is needed to group it. -/
theorem collect_read (reuse single : Bool) (g : Groups) (fields : Fields) (k : String) :
    (collect reuse single g fields)[k]? =
      match fields[k]? with
      | none => g[k]?
      | some v => some (v :: g[k]?.getD []) := by
  unfold collect
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    have eg : g[k]? = none :=
      getElem?_eq_none (isEmpty_iff_forall_not_mem.mp h.2 k)
    rw [getElem?_map, eg]
    cases fields[k]? <;> rfl
  · rw [foldl_eq_foldl_toList]
    change (fields.toList.foldl (push single) g)[k]? = _
    cases h : fields[k]? with
    | none =>
      apply absent
      rw [map_fst_toList_eq_keys, mem_keys]
      intro hm
      simpa [h] using (getElem?_eq_some_getElem hm)
    | some v =>
      apply present
      · rw [map_fst_toList_eq_keys]
        exact nodup_keys
      · exact mem_toList_iff_getElem?_eq_some.mpr h

/-- Reversing the stored group produces exactly the addresses found in
    the operand sets in source order. Missing keys make no contribution. -/
theorem collect_order (reuse single : Bool) (inputs : List Fields) (k : String) :
    (((inputs.foldl (collect reuse single) ({} : Groups))[k]?).getD []).reverse =
      inputs.filterMap (fun fields => fields[k]?) := by
  suffices ∀ g : Groups,
      (((inputs.foldl (collect reuse single) g)[k]?).getD []).reverse =
        (g[k]?.getD []).reverse ++ inputs.filterMap (fun fields => fields[k]?) by
    simpa using this {}
  induction inputs with
  | nil => simp
  | cons m xs ih =>
    intro g
    rw [List.foldl_cons, ih, collect_read]
    cases h : m[k]? <;> simp [h]

/-- Sorted traversal includes the complete ordered list of addresses
    for each name, including repeats. The balance of the trees may vary. -/
theorem collect_preserves (reuse single : Bool) (g : Groups) (inputs : List Fields) :
    (inputs.foldl (collect reuse single) g).toList =
      (inputs.foldl (collect false false) g).toList := by
  apply TreeMap.Equiv.toList_eq
  apply TreeMap.Equiv.of_forall_constGet?_eq
  intro k
  suffices ∀ a b : Groups, a[k]? = b[k]? →
      (inputs.foldl (collect reuse single) a)[k]? =
      (inputs.foldl (collect false false) b)[k]? from this g g rfl
  induction inputs with
  | nil => exact fun _ _ h => h
  | cons m xs ih =>
    intro a b h
    rw [List.foldl_cons, List.foldl_cons]
    apply ih
    rw [collect_read, collect_read, h]

end NixLean.Runtime.FieldUpdates
