import NixLean.Runtime.FieldIndex

namespace NixLean.Runtime
open Std Std.DTreeMap.Internal

namespace FieldIndex

private theorem walk_model {α : Type} (tree : Tree α) (start stride : Nat)
    (balanced : tree.Balanced) :
    ((walk start stride tree).toListModel.map fun item => (item.1, item.2)) =
      (tree.toListModel.map fun item => (item.1, item.2)).mapIdx
        (fun i item => (item.1, start + stride * i)) := by
  induction tree generalizing start with
  | leaf => simp [walk]
  | inner sz key v left right ihl ihr =>
    simp only [walk, Impl.toListModel_inner, List.map_append, List.map_cons,
      List.mapIdx_append, List.mapIdx_cons, List.length_map,
      ihl _ balanced.left, ihr _ balanced.right, ← Impl.size_eq_length left balanced.left]
    simp only [Nat.zero_add, Nat.mul_add, Nat.mul_one, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

end FieldIndex

theorem fieldIndex_toList {α : Type} (fields : Std.TreeMap String α) (start stride : Nat) :
    (fieldIndex fields start stride).toList =
      fields.toList.mapIdx (fun i item => (item.1, start + stride * i)) := by
  change Impl.Const.toList (FieldIndex.walk start stride fields.inner.inner) =
    (Impl.Const.toList fields.inner.inner).mapIdx _
  rw [Impl.Const.toList_eq_toListModel_map, Impl.Const.toList_eq_toListModel_map]
  exact FieldIndex.walk_model fields.inner.inner start stride fields.inner.wf.balanced

/-- Exact shape and key preservation includes every cached subtree size. -/
theorem fieldIndex_sameKeys {α : Type} (fields : Std.TreeMap String α) (start stride : Nat) :
    fields.inner.inner.SameKeys (fieldIndex fields start stride).inner.inner :=
  FieldIndex.same _ _ _

theorem fieldIndex_size {α : Type} (fields : Std.TreeMap String α) (start stride : Nat) :
    (fieldIndex fields start stride).size = fields.size :=
  (fieldIndex_sameKeys fields start stride).size_eq.symm

theorem fieldIndex_keys {α : Type} (fields : Std.TreeMap String α) (start stride : Nat) :
    (fieldIndex fields start stride).keys = fields.keys := by
  rw [← TreeMap.map_fst_toList_eq_keys, fieldIndex_toList, ← TreeMap.map_fst_toList_eq_keys]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, List.getElem?_mapIdx, Option.map_map]
  rfl

theorem fieldIndex_lookup {α : Type} (fields : Std.TreeMap String α) (start stride : Nat)
    (key : String) (addr : Nat) :
    (fieldIndex fields start stride)[key]? = some addr ↔
      ∃ (i : Nat) (hi : i < fields.toList.length), fields.toList[i].1 = key ∧ start + stride * i = addr := by
  rw [← TreeMap.mem_toList_iff_getElem?_eq_some, fieldIndex_toList, List.mem_mapIdx]
  simp only [Prod.mk.injEq]

theorem fieldIndex_missing {α : Type} (fields : Std.TreeMap String α) (start stride : Nat)
    (key : String) (absent : key ∉ fields) :
    (fieldIndex fields start stride)[key]? = none := by
  apply TreeMap.getElem?_eq_none
  rw [← TreeMap.mem_keys, fieldIndex_keys, TreeMap.mem_keys]
  exact absent

theorem FieldIndex.rebuild (m : TreeMap String Nat) :
    m.Equiv (m.toList.foldl (fun acc p => acc.insert p.1 p.2) ∅) := by
  have fromList : m.Equiv (TreeMap.ofList m.toList) := by
    refine TreeMap.Equiv.of_forall_constGet?_eq fun key => ?_
    by_cases h : key ∈ m
    · have value := TreeMap.getElem?_eq_some_getElem h
      rw [value]
      exact (TreeMap.getElem?_ofList_of_mem compare_self m.distinct_keys_toList
        (TreeMap.mem_toList_iff_getElem?_eq_some.mpr value)).symm
    · rw [TreeMap.getElem?_eq_none h, TreeMap.getElem?_ofList_of_contains_eq_false]
      simp [h]
  exact fromList.trans TreeMap.ofList_equiv_foldl

/-- Reference builder. Insert each key in sorted order and advance by one
    fixed-size group of cells. The final counter is the next free address. -/
def FieldIndex.insertAll {α : Type} (fields : Std.TreeMap String α) (start stride : Nat) :
    Std.TreeMap String Nat × Nat :=
  fields.foldl (fun (acc : Std.TreeMap String Nat × Nat) key _ =>
    (acc.1.insert key acc.2, acc.2 + stride)) (∅, start)

private theorem list_insert {α : Type} (xs : List (String × α))
    (start stride : Nat) (m : TreeMap String Nat) :
    xs.foldl (fun acc item => (acc.1.insert item.1 acc.2, acc.2 + stride)) (m, start) =
      ((xs.mapIdx fun i item => (item.1, start + stride * i)).foldl
        (fun acc item => acc.insert item.1 item.2) m, start + stride * xs.length) := by
  induction xs generalizing m start with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.mapIdx_cons, List.foldl_cons, List.length_cons]
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_zero, Nat.add_zero, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc]

/-- Every lookup agrees with the incremental insertion loop. The concrete
    balanced trees may differ in shape. -/
theorem fieldIndex_equiv_insertAll {α : Type} (fields : Std.TreeMap String α)
    (start stride : Nat) :
    let result := FieldIndex.insertAll fields start stride
    (fieldIndex fields start stride).Equiv result.1 ∧ result.2 = start + stride * fields.size := by
  simp only [FieldIndex.insertAll, TreeMap.foldl_eq_foldl_toList, list_insert, TreeMap.length_toList]
  rw [← fieldIndex_toList]
  exact ⟨FieldIndex.rebuild _, True.intro⟩

/-- Distinct keys occupy disjoint groups when the stride is positive.
    A zero stride deliberately maps every key to the same address. -/
theorem fieldIndex_separate {α : Type} {fields : Std.TreeMap String α}
    {start stride a b : Nat} {x y : String} (first : (fieldIndex fields start stride)[x]? = some a)
    (second : (fieldIndex fields start stride)[y]? = some b) (different : x ≠ y) :
    a + stride ≤ b ∨ b + stride ≤ a := by
  obtain ⟨i, hi, rfl, rfl⟩ := (fieldIndex_lookup fields _ _ x a).mp first
  obtain ⟨j, hj, rfl, rfl⟩ := (fieldIndex_lookup fields _ _ y b).mp second
  have ne : i ≠ j := by intro h; subst j; contradiction
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · left
    have le := Nat.mul_le_mul_left stride lt
    rw [Nat.mul_succ] at le
    omega
  · right
    have le := Nat.mul_le_mul_left stride gt
    rw [Nat.mul_succ] at le
    omega

/-- Each address falls within the allocated span for positive strides. -/
theorem fieldIndex_bounds {α : Type} {fields : Std.TreeMap String α}
    {start stride a : Nat} {key : String} (found : (fieldIndex fields start stride)[key]? = some a)
    (positive : 0 < stride) : start ≤ a ∧ a < start + stride * fields.size := by
  obtain ⟨i, hi, _, rfl⟩ := (fieldIndex_lookup fields _ _ key a).mp found
  rw [TreeMap.length_toList] at hi
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hi positive) _⟩

theorem fieldIndex_injective {α : Type} {fields : Std.TreeMap String α}
    {start stride a : Nat} {x y : String} (first : (fieldIndex fields start stride)[x]? = some a)
    (second : (fieldIndex fields start stride)[y]? = some a) (positive : 0 < stride) : x = y := by
  by_cases ne : x = y
  · exact ne
  · have := fieldIndex_separate first second ne
    omega

/-- Address the same offset in each group of newly appended cells. -/
theorem fieldIndex_offset {α : Type} {fields : Std.TreeMap String α}
    {base offset stride a : Nat} {key : String}
    (found : (fieldIndex fields (base + offset) stride)[key]? = some a)
    (within : offset < stride) : base ≤ a ∧ a < base + stride * fields.size := by
  obtain ⟨i, hi, _, rfl⟩ := (fieldIndex_lookup fields _ _ key a).mp found
  rw [TreeMap.length_toList] at hi
  have bound := Nat.mul_le_mul_left stride hi
  rw [Nat.mul_succ] at bound
  omega

namespace FieldIndex

variable {α σ : Type}

/-- An ordered traversal that collects each field address while updating
    arbitrary pure state. The step cannot inspect the result map. -/
def collect (step : σ → String → α → σ) (next : σ → Nat) (offset : Nat)
    (acc : σ × TreeMap String Nat) (key : String) (value : α) : σ × TreeMap String Nat :=
  (step acc.1 key value, acc.2.insert key (next acc.1 + offset))

private theorem split (step : σ → String → α → σ) (next : σ → Nat)
    (offset stride : Nat) (fixed : ∀ s k v, next (step s k v) = next s + stride)
    (xs : List (String × α)) (s : σ) (m : TreeMap String Nat) :
    let result := xs.foldl (fun acc e => collect step next offset acc e.1 e.2) (s, m)
    result.1 = xs.foldl (fun st e => step st e.1 e.2) s ∧
      (result.2, next result.1 + offset) =
        xs.foldl (fun acc e => (acc.1.insert e.1 acc.2, acc.2 + stride)) (m, next s + offset) := by
  induction xs generalizing s m with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    simp only [List.foldl_cons, collect]
    have h := ih (step s x.1 x.2) (m.insert x.1 (next s + offset))
    simp only [fixed, Nat.add_right_comm (next s) stride offset] at h
    exact h

end FieldIndex

/-- For a fixed-width state update, separating address assignment from the
    ordered fold preserves the final state and every map lookup. -/
theorem fieldIndex_equiv_collect {α σ : Type} (fields : Std.TreeMap String α)
    (step : σ → String → α → σ) (next : σ → Nat) (initial : σ) (offset stride : Nat)
    (fixed : ∀ s k v, next (step s k v) = next s + stride) :
    let result := fields.foldl (FieldIndex.collect step next offset) (initial, ∅)
    let final := fields.foldl step initial
    final = result.1 ∧
      (fieldIndex fields (next initial + offset) stride).Equiv result.2 ∧
      next final = next initial + stride * fields.size := by
  have h := FieldIndex.split step next offset stride fixed fields.toList initial ∅
  have spec := fieldIndex_equiv_insertAll fields (next initial + offset) stride
  simp only [FieldIndex.insertAll, TreeMap.foldl_eq_foldl_toList, ← h.2] at spec
  simp only [TreeMap.foldl_eq_foldl_toList]
  refine ⟨h.1.symm, spec.1, ?_⟩
  have n := spec.2
  rw [h.1] at n
  omega

end NixLean.Runtime
