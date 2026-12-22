import NixLean.Runtime.Types

namespace NixLean.Runtime

/-- Selection keeps the addresses in the right set, including any delayed
    failures. TreeMap.inter traverses the smaller of the two maps. -/
def intersectFields (fast : Bool) (left right : Attrs) : Attrs :=
  if fast then right ∩ left else right.filter fun k _ => left.contains k

def intersectFieldsFast (fast : Bool) (left right : Attrs) : Attrs :=
  if fast then Trees.inter right left else right.filter fun k _ => left.contains k

@[csimp] theorem intersectFields_eq_fast : @intersectFields = @intersectFieldsFast := rfl

/-- Positions use a different value type. For a small set of selected names,
    probe just these names in the potentially much larger source map. -/
def intersectSites (fast : Bool) (left : Attrs) (right : Positions) : Positions :=
  if fast && left.size < right.size then left.filterMap fun k _ => right.get? k
  else right.filter fun k _ => left.contains k

end NixLean.Runtime
