import NixLean.Eval.Intersection
import NixLean.Eval.Operators

open NixLean NixLean.Runtime

/-! The compiler replaces the left side of each equation by the right. -/

#print axioms inIntRange_eq_fast
#print axioms alloc_eq_fast
#print axioms resolveSlot_eq_fast
#print axioms bump_eq_fast
#print axioms appMany_eq_fast
#print axioms arithmetic_eq_fast
#print axioms updateAttrs_eq_fast
#print axioms FieldUpdates.update_eq_fast
#print axioms intersectFields_eq_fast
