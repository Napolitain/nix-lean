import NixLean.Runtime.Types

namespace NixLean

theorem NixString.append_dependencies (a b : NixString) (d : Dependency) :
    d ∈ (a ++ b).context ↔ d ∈ a.context ∨ d ∈ b.context := by
  change d ∈ (NixString.append a b).context ↔ _
  cases a; cases b
  simp only [NixString.append]
  split
  · rename_i h
    simp [List.isEmpty_iff.mp h]
  · simp

theorem NixString.join_dependencies (parts : Array NixString) (sep : String) (d : Dependency) :
    d ∈ (NixString.join sep parts).context ↔ ∃ part ∈ parts, d ∈ part.context := by
  simp [NixString.join, List.mem_flatMap]

namespace Runtime

theorem update_lookup (left right : Attrs) (k : String) :
    (updateAttrs left right).get? k = (right.get? k).or (left.get? k) := by
  simp only [updateAttrs, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_union]

theorem lookup_extended (env : Env) (frame : Attrs) (x : String) :
    (env.extend frame).lookup x = (frame.get? x).or (env.lookup x) := by
  simp only [Env.extend, Env.lookup, List.findSome?_cons]
  cases frame.get? x <;> rfl

theorem lookup_shadowed (env : Env) (frame : Attrs) (x : String) (a : Addr) :
    (env.extend (frame.insert x a)).lookup x = some a := by
  rw [lookup_extended, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert_self]
  rfl

theorem lookup_unshadowed (env : Env) (x y : String) (a : Addr) (different : x ≠ y) :
    (env.extend (({} : Attrs).insert x a)).lookup y = env.lookup y := by
  rw [lookup_extended, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
  simp [different]

end Runtime
end NixLean

namespace NixLean.Runtime

/-- A replacement without a recorded site erases any shadowed site.
    The public lookup theorem works even for sparse source maps. -/
theorem update_site (left : Positions) (right : Attrs) (sites : Positions) (k : String) :
    (updateSites left right sites).get? k =
    (sites.get? k).or (if k ∈ right then none else left.get? k) := by
  simp only [updateSites, Std.TreeMap.get?_eq_getElem?]
  split
  · rename_i h
    simp [Std.TreeMap.getElem?_of_isEmpty h]
  · simp only [Std.TreeMap.getElem?_union, Std.TreeMap.getElem?_filter']
    by_cases h : k ∈ right
    · have yes := Std.TreeMap.contains_iff_mem.mpr h
      cases left[k]? <;> simp [h, yes]
    · have no : right.contains k = false :=
        Bool.eq_false_iff.mpr (fun x => h (Std.TreeMap.contains_iff_mem.mp x))
      cases left[k]? <;> cases sites[k]? <;> simp [h, no]

end NixLean.Runtime
