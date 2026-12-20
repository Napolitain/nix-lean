import NixLean.Eval.Intersection

namespace NixLean.Runtime

private theorem filter_right {α} (left : Attrs) (right : Std.TreeMap String α) (k : String) :
    (right.filter fun name _ => left.contains name).get? k =
      if k ∈ left then right.get? k else none := by
  simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_filter']
  by_cases h : k ∈ left
  · have yes := Std.TreeMap.contains_iff_mem.mpr h
    cases right[k]? <;> simp [h, yes]
  · have no : left.contains k = false := Bool.eq_false_iff.mpr (fun x => h (Std.TreeMap.contains_iff_mem.mp x))
    cases right[k]? <;> simp [h, no]

theorem intersect_fields (fast : Bool) (left right : Attrs) (k : String) :
    (intersectFields fast left right).get? k = if k ∈ left then right.get? k else none := by
  unfold intersectFields
  split
  · simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_inter]
  · exact filter_right left right k

theorem intersect_sites (fast : Bool) (left : Attrs) (right : Positions) (k : String) :
    (intersectSites fast left right).get? k = if k ∈ left then right.get? k else none := by
  unfold intersectSites
  split
  · simp only [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_filterMap']
    by_cases h : k ∈ left
    · simp [h]
    · simp [h]
  · exact filter_right left right k

/-- The transformation preserves both observations, including the absence
    of a source location on synthesized bindings. -/
theorem intersection_preserves (left right : Attrs) (sites : Positions) (k : String) :
    (intersectFields true left right).get? k = (intersectFields false left right).get? k ∧
    (intersectSites true left sites).get? k = (intersectSites false left sites).get? k := by
  simp only [intersect_fields, intersect_sites, and_self]

end NixLean.Runtime
