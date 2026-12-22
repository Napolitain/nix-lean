import NixLean.Proofs.FieldUpdates
import NixLean.Proofs.StringContext
import NixLean.Runtime.Types

namespace NixLean

theorem NixString.append_dependencies (a b : NixString) (d : Dependency) :
    d ∈ (a ++ b).context ↔ d ∈ a.context ∨ d ∈ b.context :=
  Context.mem_merge a.context b.context d

theorem NixString.join_dependencies (parts : Array NixString) (sep : String) (d : Dependency) :
    d ∈ (NixString.join sep parts).context ↔ ∃ part ∈ parts, d ∈ part.context := by
  simp only [NixString.join, Context.mem_gather, List.mem_map, Array.mem_toList_iff]
  constructor
  · rintro ⟨_, ⟨part, mem, rfl⟩, hd⟩
    exact ⟨part, mem, hd⟩
  · rintro ⟨part, mem, hd⟩
    exact ⟨_, ⟨part, mem, rfl⟩, hd⟩

namespace Runtime

theorem update_lookup (left right : Attrs) (k : String) :
    (updateAttrs left right).get? k = (right.get? k).or (left.get? k) := by
  simp only [updateAttrs, Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_union]

theorem lookup_extended (env : Env) (frame : Attrs) (x : String) :
    (env.extend frame).lookup x = (frame.get? x).or (env.lookup x) := by
  simp only [Env.extend, Env.lookup, Frames.lookup]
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
theorem update_site (left : Positions) (right : Attrs) (sites : Positions) (k : String)
    (sparse : Bool) :
    (updateSites left right sites sparse).get? k =
    (sites.get? k).or (if k ∈ right then none else left.get? k) :=
  FieldUpdates.update_read sparse left right sites k

end NixLean.Runtime
