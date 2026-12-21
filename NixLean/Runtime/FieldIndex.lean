import Std

/-! Address assignment for one fixed-width allocation per sorted field. -/
namespace NixLean.Runtime
open Std Std.DTreeMap.Internal

namespace FieldIndex

abbrev Tree (α : Type) := Impl String (fun _ => α)

/-- The first address of the right subtree follows this node. Reading
    the cached left size avoids a second traversal or a running counter. -/
def walk {α : Type} (start stride : Nat) (tree : Tree α) : Tree Nat :=
  match tree with
  | .leaf => .leaf
  | .inner n key _ left right =>
    let here := start + stride * left.size
    .inner n key here (walk start stride left) (walk (here + stride) stride right)

theorem same {α : Type} (start stride : Nat) (tree : Tree α) :
    tree.SameKeys (walk start stride tree) := by
  induction tree generalizing start with
  | leaf => exact .leaf
  | inner n key value left right ihl ihr =>
    rw [walk]
    exact .inner _ _ _ _ _ _ _ _ (ihr _) (ihl _)

end FieldIndex

/-- Assign the kth key in ascending order to `start + stride * k`.
    The input values are ignored and the shape and keys are preserved. -/
def fieldIndex {α : Type} (fields : Std.TreeMap String α) (start stride : Nat) :
    Std.TreeMap String Nat :=
  ⟨⟨FieldIndex.walk start stride fields.inner.inner,
    (FieldIndex.same start stride fields.inner.inner).wf fields.inner.wf⟩⟩

end NixLean.Runtime
