import NixLean.Proofs.FieldIndexContext
import NixLean.Eval.Interpreter

namespace NixLean.Runtime

#print axioms FieldIndex.rebuild
#print axioms FieldIndex.same
#print axioms fieldIndex_sameKeys
#print axioms fieldIndex_size
#print axioms fieldIndex_keys
#print axioms fieldIndex_toList
#print axioms fieldIndex_lookup
#print axioms fieldIndex_missing
#print axioms fieldIndex_equiv_insertAll
#print axioms fieldIndex_separate
#print axioms fieldIndex_bounds
#print axioms fieldIndex_injective
#print axioms fieldIndex_offset
#print axioms fieldIndex_equiv_collect
#print axioms fieldCell_canonical
#print axioms nameCell_canonical
#print axioms runWork_mappedCall
#print axioms mappedBatch_fallback
#print axioms FieldIndex.Extends.push
#print axioms FieldIndex.Extends.trans
#print axioms FieldIndex.batch_correct
#print axioms FieldIndex.pair_layout
#print axioms FieldIndex.triple_layout
#print axioms mappedBatch_pairs
#print axioms mappedBatch_triples
#print axioms FieldIndex.ioLaws
#print axioms FieldIndex.checkedPair_iteration
#print axioms FieldIndex.checkedTriple_iteration
#print axioms FieldIndex.mapAttrs_equiv_checked
#print axioms FieldIndex.zipAttrsWith_equiv_checked
#print axioms FieldIndex.bind_equiv
#print axioms FieldIndex.project_select
#print axioms FieldIndex.project_equiv
#print axioms FieldIndex.select_equiv
#print axioms FieldIndex.project_mapAttrs
#print axioms FieldIndex.project_zipAttrsWith

namespace FieldIndex.Examples

private def mixed : Std.TreeMap String Nat :=
  .ofList [("d", 3), ("b", 9), ("f", 0), ("a", 9), ("e", 11), ("b", 5), ("c", 1)]

theorem empty (start stride : Nat) :
    (fieldIndex (∅ : Std.TreeMap String String) start stride).toList = [] := rfl

/-- Key b is overwritten. Offsets follow the sorted tree independently
    of the input insertion order and values. -/
theorem pairs :
    (fieldIndex mixed 12 2).toList =
      [("a", 12), ("b", 14), ("c", 16), ("d", 18), ("e", 20), ("f", 22)] := by
  rfl'

theorem triples :
    (fieldIndex mixed 13 3)["d"]? = some 22 ∧
    (fieldIndex mixed 13 3)["f"]? = some 28 ∧
    (fieldIndex mixed 13 3)["g"]? = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- Without positive stride distinct keys can share an address. -/
theorem zero_stride :
    (fieldIndex mixed 13 0)["b"]? = some 13 ∧ (fieldIndex mixed 13 0)["f"]? = some 13 := by
  exact ⟨rfl, rfl⟩

theorem pair_fold {α β : Type} (fields : Std.TreeMap String α) (heap : Array β)
    (name : String → β) (call : String → Nat → α → β) :
    let step := fun (h : Array β) k v => (h.push (name k)).push (call k h.size v)
    let result := fields.foldl (collect step Array.size 1) (heap, ∅)
    let final := fields.foldl step heap
    final = result.1 ∧ (fieldIndex fields (heap.size + 1) 2).Equiv result.2 ∧
      final.size = heap.size + 2 * fields.size := by
  apply fieldIndex_equiv_collect
  intro h k v
  simp [Nat.add_assoc]

theorem triple_fold {α β : Type} (fields : Std.TreeMap String α) (heap : Array β)
    (name : String → β) (args : α → β) (call : Nat → Nat → β) :
    let step := fun (h : Array β) k v =>
      ((h.push (name k)).push (args v)).push (call h.size (h.size + 1))
    let result := fields.foldl (collect step Array.size 2) (heap, ∅)
    let final := fields.foldl step heap
    final = result.1 ∧ (fieldIndex fields (heap.size + 2) 3).Equiv result.2 ∧
      final.size = heap.size + 3 * fields.size := by
  apply fieldIndex_equiv_collect
  intro h k v
  simp [Nat.add_assoc]

private def busy (files : Files) (limit : Nat) (enabled : Bool := true) : Machine :=
  {config := {files, maxCells := limit, linearFields := enabled}, heap := #[.evaluating]}

private def attrs : Attrs := .ofList [("z", 0), ("a", 0)]
private def groups : Std.TreeMap String (List Addr) := .ofList [("z", [0]), ("a", [0, 0])]

theorem pairs_fit (compact : Bool) (files : Files) :
    let s := busy files 5
    Correct attrs (appendMapped compact 0) 2 (pair compact 0) s ∧
    (mappedBatch attrs 2 (appendMapped compact 0) s).1.map Std.TreeMap.toList =
      some [("a", 2), ("z", 4)] := by
  exact ⟨mappedBatch_pairs compact 0 attrs _ rfl (Nat.le_refl _), rfl⟩

theorem triples_fit (compact : Bool) (files : Files) :
    let s := busy files 7
    Correct groups (appendZipped compact 0) 3 (triple compact 0) s ∧
    (mappedBatch groups 3 (appendZipped compact 0) s).1.map Std.TreeMap.toList =
      some [("a", 3), ("z", 6)] := by
  exact ⟨mappedBatch_triples compact 0 groups _ rfl (Nat.le_refl _), rfl⟩

theorem one_short (compact : Bool) (files : Files) :
    let s := busy files 6
    mappedBatch groups 3 (appendZipped compact 0) s = (none, s) := by
  exact (mappedBatch_fallback _ _ _ _).mpr (.inr (Nat.lt_succ_self _))

theorem disabled (compact : Bool) (files : Files) :
    let s := busy files 7 false
    mappedBatch groups 3 (appendZipped compact 0) s = (none, s) := by
  exact (mappedBatch_fallback _ _ _ _).mpr (.inl rfl)

private def mapSource (files : Files) (limit : Nat) (enabled : Bool) : Machine :=
  {config := {files, maxCells := limit, linearFields := enabled, compactFields := false}
   heap := #[.evaluating, .evaluated (.ok (.attrs attrs))]}

private def mapPrefix (heap : Array Cell) : Array Cell :=
  ((heap.push (.evaluated (.ok (.string "a")))).push (.suspended (.call 0 [2, 0]))).push
    (.evaluated (.ok (.string "z")))

set_option maxRecDepth 8192

/-- Neither the busy function nor its arguments are forced. -/
theorem mapped (prim : Primitives) (files : Files) (enabled : Bool) :
    let s := mapSource files 6 enabled
    let final := {s with heap := (mapPrefix s.heap).push (.suspended (.call 0 [4, 0]))
                         stats := {hits := 1}, nextAttrs := 3}
    (observe (mapAttrs (operations prim 1) {} 0 1)).run.run s =
      pure (.ok (.fields [("a", 3), ("z", 5)] {} 2), final) := by
  rw [mapAttrs_equiv_checked]
  rfl'

/-- The precheck is not itself a heap error. The checked loop reaches
    the error after retaining the exact successful prefix. -/
theorem partial_map (prim : Primitives) (files : Files) (enabled : Bool) (p : Pos) :
    let s := mapSource files 5 enabled
    let final := {s with heap := mapPrefix s.heap, stats := {hits := 1}}
    (observe (mapAttrs (operations prim 1) p 0 1)).run.run s =
      pure (.error ⟨"resource", "heap cell limit exceeded", p⟩, final) := by
  rw [mapAttrs_equiv_checked]
  rfl'

private def zipSource (files : Files) (limit : Nat) (enabled : Bool) : Machine :=
  {config := {files, maxCells := limit, linearFields := enabled, compactFields := false}
   heap := #[
    .evaluated (.ok (.closure (.simple "x") (.var "x") {} {})),
    .evaluated (.ok (.list #[2, 3])),
    .evaluated (.ok (.attrs (.ofList [("a", 5), ("z", 4)]))),
    .evaluated (.ok (.attrs (.ofList [("a", 4)]))),
    .evaluating, .evaluating]}

private def zipPrefix (h : Array Cell) : Array Cell :=
  let names := h.push (.evaluated (.ok (.string "a")))
  let values := names.push (.evaluated (.ok (.list #[5, 4])))
  let apps := values.push (.suspended (.call 0 [6, 7]))
  (apps.push (.evaluated (.ok (.string "z")))).push (.evaluated (.ok (.list #[4])))

theorem zipped (prim : Primitives) (files : Files) (enabled : Bool) :
    let s := zipSource files 12 enabled
    let final := {s with heap := (zipPrefix s.heap).push (.suspended (.call 0 [9, 10]))
                         stats := {hits := 4}, nextAttrs := 3}
    (observe (zipAttrsWith (operations prim 1) {} 0 1)).run.run s =
      pure (.ok (.fields [("a", 8), ("z", 11)] {} 2), final) := by
  rw [zipAttrsWith_equiv_checked]
  rfl'

theorem partial_zip (prim : Primitives) (files : Files) (enabled : Bool) (p : Pos) :
    let s := zipSource files 11 enabled
    let final := {s with heap := zipPrefix s.heap, stats := {hits := 4}}
    (observe (zipAttrsWith (operations prim 1) p 0 1)).run.run s =
      pure (.error ⟨"resource", "heap cell limit exceeded", p⟩, final) := by
  rw [zipAttrsWith_equiv_checked]
  rfl'

/-- A present application that fails cannot be masked by a default.
    The failure is memoized on just the selected field. -/
theorem select_failed_map (prim : Primitives) (files : Files) (enabled : Bool) (p : Pos) :
    let s := mapSource files 6 enabled
    let ops := operations prim 2
    let d : Diagnostic := ⟨"recursion", "infinite recursion encountered", p⟩
    let out := (mapPrefix s.heap).push (.suspended (.call 0 [4, 0]))
    let final := {s with heap := Heap.write out 3 (.evaluated (.error d))
                         stats := {hits := 1, forced := 1}, nextAttrs := 3}
    (project ops p {} "a" [] (some (.int 37)) false (mapAttrs ops {} 0 1)).run.run s =
      pure (.error d, final) := by
  dsimp only
  rw [project_mapAttrs]
  rfl'

theorem missing_map (prim : Primitives) (files : Files) (enabled : Bool) :
    let s := mapSource files 6 enabled
    let ops := operations prim 2
    let final := {s with heap := (mapPrefix s.heap).push (.suspended (.call 0 [4, 0]))
                         stats := {hits := 1, expressions := 1}, nextAttrs := 3}
    (project ops {} {} "b" [] (some (.int 37)) false (mapAttrs ops {} 0 1)).run.run s =
      pure (.ok (.int 37), final) := by
  dsimp only
  rw [project_mapAttrs]
  rfl'

theorem has_zipped (prim : Primitives) (files : Files) (enabled : Bool) :
    let s := zipSource files 12 enabled
    let ops := operations prim 2
    let final := {s with heap := (zipPrefix s.heap).push (.suspended (.call 0 [9, 10]))
                         stats := {hits := 4}, nextAttrs := 3}
    (project ops {} {} "a" [] none true (zipAttrsWith ops {} 0 1)).run.run s =
      pure (.ok (.bool true), final) := by
  dsimp only
  rw [project_zipAttrsWith]
  rfl'

#print axioms select_failed_map
#print axioms missing_map
#print axioms has_zipped
#print axioms mapped
#print axioms partial_map
#print axioms zipped
#print axioms partial_zip
#print axioms pairs_fit
#print axioms triples_fit
#print axioms one_short
#print axioms disabled
#print axioms empty
#print axioms pairs
#print axioms triples
#print axioms zero_stride
#print axioms pair_fold
#print axioms triple_fold

end FieldIndex.Examples

end NixLean.Runtime
