import NixLean.Runtime.Trees
import NixLean.Syntax.AST

namespace NixLean.Runtime.FieldUpdates

abbrev Fields := Std.TreeMap String Nat
abbrev Groups := Std.TreeMap String (List Nat)

/-- Drop positions hidden by the right operand, even for generated
    attributes with no position of their own. -/
def retain (sparse : Bool) (left : Positions) (right : Fields) : Positions :=
  if sparse && 4 * right.size ≤ left.size then
    right.foldl (fun old k _ => old.erase k) left
  else left.filter (fun k _ => !right.contains k)

def update (sparse : Bool) (left : Positions) (right : Fields) (sites : Positions) : Positions :=
  if left.isEmpty then sites else retain sparse left right ∪ sites

def updateFast (sparse : Bool) (left : Positions) (right : Fields) (sites : Positions) : Positions :=
  if left.isEmpty then sites else Trees.union (retain sparse left right) sites

@[csimp] theorem update_eq_fast : @update = @updateFast := rfl

@[inline] def add (single : Bool) (groups : Groups) (k : String) (addr : Nat) : Groups :=
  if single then groups.alter k fun old => some (addr :: old.getD [])
  else groups.insert k (addr :: groups.getD k [])

/-- The first nonempty input is already a balanced tree with all
    distinct keys. Later inputs prepend one address per present key. -/
def collect (reuse single : Bool) (groups : Groups) (fields : Fields) : Groups :=
  if reuse && groups.isEmpty then fields.map (fun _ x => [x])
  else fields.foldl (add single) groups

end NixLean.Runtime.FieldUpdates
