import NixLean.Proofs.FieldIndex
import NixLean.Proofs.PackedCell
import NixLean.Runtime.MappedFields
import NixLean.Eval.Force

/-! Address correctness of the fixed-width mapAttrs and zipAttrsWith batches. -/
namespace NixLean.Runtime

theorem fieldCell_canonical (key : String) (table : FieldNames) :
    (fieldCell key table).1 = .evaluated (.ok (.string key)) := by
  unfold fieldCell
  split
  · rename_i cell _
    exact cell.property
  · rfl

theorem nameCell_canonical (compact : Bool) (key : String) (table : FieldNames) :
    (nameCell compact key table).1 = .evaluated (.ok (.string key)) := by
  cases compact
  · rfl
  · exact fieldCell_canonical key table

theorem runWork_mappedCall (ops : Ops) (p : Pos) (compact : Bool) (f x y : Addr) :
    runWork ops p (mappedCall compact f x y) = runWork ops p (.call f [x, y]) := by
  cases compact <;> rfl

/-- Declining the batch leaves even the name cache untouched. The checked
    allocation loop is then free to process the original input. -/
theorem mappedBatch_fallback {α : Type} (fields : Std.TreeMap String α) (stride : Nat)
    (step : MappedBatch → String → α → MappedBatch) (s : Machine) :
    mappedBatch fields stride step s = (none, s) ↔
      s.config.linearFields = false ∨ s.config.maxCells < s.heap.size + stride * fields.size := by
  cases h : s.config.linearFields <;> simp [mappedBatch, h]

namespace FieldIndex

structure Extends (before after : Array Cell) : Prop where
  legal : Cell.History before after
  kept : ∀ {i : Nat} {c : Cell}, before[i]? = some c → after[i]? = some c

theorem Extends.push (heap : Array Cell) (cell : Cell) : Extends heap (heap.push cell) := by
  refine ⟨.alloc (.refl _) _, ?_⟩
  intro i c read
  have lt := (Array.getElem?_eq_some_iff.mp read).choose
  rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt lt)]
  exact read

theorem Extends.trans {h t u : Array Cell} (a : Extends h t) (b : Extends t u) : Extends h u :=
  ⟨a.legal.trans b.legal, fun h => b.kept (a.kept h)⟩

abbrev Step (α : Type) := MappedBatch → String → α → MappedBatch
abbrev Content (α : Type) := Array Cell → Nat → String → α → Prop

/-- Local obligations on one append. Content relates the output cells
    at the old heap boundary to the exact key and input value. -/
structure Layout {α : Type} (step : Step α) (stride : Nat) (content : Content α) : Prop where
  fixed : ∀ s k v, (step s k v).heap.size = s.heap.size + stride
  grows : ∀ s k v, Extends s.heap (step s k v).heap
  write : ∀ s k v, content (step s k v).heap s.heap.size k v
  stable : ∀ {h t a k v}, Extends h t → content h a k v → content t a k v

variable {α : Type} {step : Step α} {stride : Nat} {content : Content α}

private theorem writes (layout : Layout step stride content)
    (xs : List (String × α)) (s : MappedBatch) :
    let out := xs.foldl (fun st e => step st e.1 e.2) s
    Extends s.heap out.heap ∧ ∀ (i : Nat) (hi : i < xs.length),
      content out.heap (s.heap.size + stride * i) xs[i].1 xs[i].2 := by
  induction xs generalizing s with
  | nil => exact ⟨⟨.refl _, fun a => a⟩, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | cons e xs ih =>
    obtain ⟨more, later⟩ := ih (step s e.1 e.2)
    refine ⟨(layout.grows _ _ _).trans more, ?_⟩
    intro i hi
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero]
      exact layout.stable more (layout.write s e.1 e.2)
    | succ i =>
      have h := later i (Nat.lt_of_succ_lt_succ hi)
      rw [layout.fixed, Nat.add_right_comm] at h
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact h

/-- Compare the production batch to inserting each address during the
    allocation fold. Each indexed cell also has an independent content
    specification, and all prior addresses keep their original contents. -/
def Correct (fields : Std.TreeMap String α) (step : Step α) (stride : Nat)
    (content : Content α) (s : Machine) : Prop :=
  let offset := stride - 1
  let before : MappedBatch := ⟨s.heap, s.fieldNames⟩
  let ref := fields.foldl (collect step (fun t => t.heap.size) offset) (before, ∅)
  let final := {s with heap := ref.1.heap, fieldNames := ref.1.names}
  let idx := fieldIndex fields (s.heap.size + offset) stride
  mappedBatch fields stride step s = (some idx, final) ∧
    idx.Equiv ref.2 ∧
    Extends s.heap final.heap ∧
    final.heap.size = s.heap.size + stride * fields.size ∧
    final.heap.size ≤ s.config.maxCells ∧
    ∀ (key : String) (addr : Addr), idx[key]? = some addr →
      ∃ (base : Nat) (value : α), fields[key]? = some value ∧
        s.heap.size ≤ base ∧ base + stride ≤ final.heap.size ∧ addr = base + offset ∧
        content final.heap base key value

theorem batch_correct (layout : Layout step stride content) (fields : Std.TreeMap String α)
    (s : Machine) (enabled : s.config.linearFields)
    (space : s.heap.size + stride * fields.size ≤ s.config.maxCells) :
    Correct fields step stride content s := by
  let start : MappedBatch := ⟨s.heap, s.fieldNames⟩
  have indexed := fieldIndex_equiv_collect fields step (fun t => t.heap.size)
    start (stride - 1) stride layout.fixed
  obtain ⟨same, eq, total⟩ := indexed
  have exactCells := writes layout fields.toList start
  rw [← Std.TreeMap.foldl_eq_foldl_toList] at exactCells
  obtain ⟨grows, reads⟩ := exactCells
  unfold Correct
  dsimp only
  unfold start at same eq total grows reads
  rw [← same]
  refine ⟨?_, eq, grows, total, (by rw [total]; exact space), ?_⟩
  · simp [mappedBatch, enabled, space]
  intro key addr read
  obtain ⟨i, hi, rfl, rfl⟩ := (fieldIndex_lookup fields _ _ key addr).mp read
  let item := fields.toList[i]
  have present : (item.1, item.2) ∈ fields.toList := List.getElem_mem _
  refine ⟨s.heap.size + stride * i, item.2, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp present,
    Nat.le_add_right _ _, ?_, Nat.add_right_comm _ _ _, reads i hi⟩
  have limit := Nat.mul_le_mul_left stride (show i < fields.size by simpa using hi)
  rw [Nat.mul_succ] at limit
  rw [total]
  dsimp only
  omega

def pair (compact : Bool) (f : Addr) : Content Addr := fun h a k v =>
  h[a]? = some (.evaluated (.ok (.string k))) ∧
  h[a + 1]? = some (.suspended (mappedCall compact f a v))

def triple (compact : Bool) (f : Addr) : Content (List Addr) := fun h a k vs =>
  h[a]? = some (.evaluated (.ok (.string k))) ∧
  h[a + 1]? = some (.evaluated (.ok (.list vs.reverse.toArray))) ∧
  h[a + 2]? = some (.suspended (mappedCall compact f a (a + 1)))

theorem pair_layout (compact : Bool) (f : Addr) :
    Layout (appendMapped compact f) 2 (pair compact f) := by
  constructor
  · intro s k v
    simp [appendMapped, Nat.add_assoc]
  · intro s k v
    exact (Extends.push _ _).trans (Extends.push _ _)
  · intro s k v
    simp only [pair, appendMapped, Array.getElem?_push, Array.size_push, nameCell_canonical]
    simp
  · exact fun ext holds => ⟨ext.kept holds.1, ext.kept holds.2⟩

theorem triple_layout (compact : Bool) (f : Addr) :
    Layout (appendZipped compact f) 3 (triple compact f) := by
  constructor
  · intro s k vs
    simp [appendZipped, Nat.add_assoc]
  · intro s k vs
    exact (Extends.push _ _).trans ((Extends.push _ _).trans (Extends.push _ _))
  · intro s k vs
    simp only [triple, appendZipped, Array.getElem?_push, Array.size_push, nameCell_canonical]
    simp [Nat.add_assoc]
  · exact fun ext holds => ⟨ext.kept holds.1, ext.kept holds.2.1, ext.kept holds.2.2⟩

end FieldIndex

theorem mappedBatch_pairs (compact : Bool) (f : Addr) (fields : Attrs)
    (s : Machine) (enabled : s.config.linearFields)
    (space : s.heap.size + 2 * fields.size ≤ s.config.maxCells) :
    FieldIndex.Correct fields (appendMapped compact f) 2 (FieldIndex.pair compact f) s :=
  FieldIndex.batch_correct (FieldIndex.pair_layout compact f) fields s enabled space

theorem mappedBatch_triples (compact : Bool) (f : Addr) (groups : Std.TreeMap String (List Addr))
    (s : Machine) (enabled : s.config.linearFields)
    (space : s.heap.size + 3 * groups.size ≤ s.config.maxCells) :
    FieldIndex.Correct groups (appendZipped compact f) 3 (FieldIndex.triple compact f) s :=
  FieldIndex.batch_correct (FieldIndex.triple_layout compact f) groups s enabled space

end NixLean.Runtime
