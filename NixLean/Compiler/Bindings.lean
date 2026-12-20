import NixLean.Semantics.Bindings

namespace NixLean.Core

/-- A definition is ready when its RHS does not mention any name still in
    the group. Self-edges count, even in statically dead code. -/
def ready (ds : List Defn) (d : Defn) : Bool :=
  ds.all fun other => !(d.2.free other.1)

/-- Check all still-blocked names in one traversal of the expression. -/
def independent (blocked : Std.HashSet String) : Term → Bool
  | .literal _ | .fail _ => true
  | .var _ x => !blocked.contains x
  | .unary _ _ a => independent blocked a
  | .binary _ _ l r => independent blocked l && independent blocked r
  | .branch _ c y n => independent blocked c && independent blocked y && independent blocked n
  | .let1 x r b => independent blocked r && independent (blocked.erase x) b

def remaining (name : String) (ds : List Defn) : List Defn :=
  ds.filter fun d => d.1 != name

/-- Each recursive call has at least one fewer definition. The blocked set
    shrinks as bindings move from the simultaneous group into the outer scope. -/
def schedulePending (blocked : Std.HashSet String) (ds : List Defn) : Option (List Defn) :=
  if ds.isEmpty then some []
  else
    match _h : ds.find? (fun d => independent blocked d.2) with
    | none => none
    | some d => (schedulePending (blocked.erase d.1) (remaining d.1 ds)).map (d :: ·)
termination_by ds.length
decreasing_by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨d, List.mem_of_find?_eq_some _h, by simp⟩

def schedule (ds : List Defn) : Option (List Defn) :=
  let names := ds.map Prod.fst
  if names.Nodup then schedulePending (Std.HashSet.ofList names) ds else none

def nest (order : List Defn) (body : Term) : Term :=
  order.foldr (fun d b => .let1 d.1 d.2 b) body

end NixLean.Core
