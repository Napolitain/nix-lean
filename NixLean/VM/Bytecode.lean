import NixLean.Semantics.Scalar

namespace NixLean.VM
open Core

/-- Structured stack bytecode. A branch contains two blocks that join at
    next. A bind contains a suspended producer and a scope with one extra
    lexical slot. Blocks end with halt. There is no embedded source term. -/
inductive Code where
  | halt
  | fail (err : Diagnostic)
  | push (value : Scalar) (next : Code)
  | load (slot : Nat) (next : Code)
  | unary (p : Pos) (op : Unary) (next : Code)
  | binary (p : Pos) (op : Binary) (next : Code)
  | branch (p : Pos) (yes no next : Code)
  | bind (rhs body next : Code)
  deriving Inhabited, Repr

end NixLean.VM
