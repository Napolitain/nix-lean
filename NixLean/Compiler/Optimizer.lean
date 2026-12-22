import NixLean.Semantics.Scalar

namespace NixLean.Core

structure Optimizations where
  foldConstants : Bool := true
  pruneBranches : Bool := true
  deriving Repr, Inhabited

def Optimizations.disabled : Optimizations := ⟨false, false⟩

/-- Only replace successful operations. An overflow or a type error remains
    attached to the original operator, to be raised if the expression is used. -/
def foldResult (original : Term) (out : Outcome) : Term :=
  match out with
  | .ok v => .literal v
  | .error _ => original

def foldUnary (p : Pos) (op : Unary) (a : Term) : Term :=
  match a with
  | .literal v => foldResult (.unary p op a) (unary p op v)
  | _ => .unary p op a

/-- Bound both scanning and allocation per fold using the combined size
    of the inputs. Larger literals retain the runtime operation. -/
def maxFoldStringBytes : Nat := 256

def foldBinary (p : Pos) (op : Binary) (a b : Term) : Term :=
  match a, b, op with
  | .literal (.int x), .literal (.int y), _ =>
    foldResult (.binary p op a b) (binary p op (.int x) (.int y))
  | .literal (.bool x), .literal (.bool y), .eq =>
    foldResult (.binary p op a b) (binary p .eq (.bool x) (.bool y))
  | .literal (.str x), .literal (.str y), .add
  | .literal (.str x), .literal (.str y), .eq
  | .literal (.str x), .literal (.str y), .lt =>
    if x.utf8ByteSize + y.utf8ByteSize ≤ maxFoldStringBytes then
      foldResult (.binary p op a b) (binary p op (.str x) (.str y))
    else .binary p op a b
  | _, _, _ => .binary p op a b

/-- One bottom-up pass. A statically unchosen branch is never visited by the
    optimizer. Name validation and lowering have already checked both arms. -/
def optimize (opts : Optimizations) : Term → Term
  | .literal v => .literal v
  | .var p x => .var p x
  | .fail err => .fail err
  | .unary p op arg =>
    let a := optimize opts arg
    if opts.foldConstants then foldUnary p op a else .unary p op a
  | .binary p op lhs rhs =>
    let a := optimize opts lhs
    let b := optimize opts rhs
    if opts.foldConstants then foldBinary p op a b else .binary p op a b
  | .branch p cond yes no =>
    let c := optimize opts cond
    match c with
    | .literal (.bool true) =>
      let y := optimize opts yes
      if opts.pruneBranches then y else .branch p c y no
    | .literal (.bool false) =>
      let n := optimize opts no
      if opts.pruneBranches then n else .branch p c yes n
    | .literal _ | .fail _ => .branch p c yes no
    | _ => .branch p c (optimize opts yes) (optimize opts no)
  | .let1 x rhs body => .let1 x (optimize opts rhs) (optimize opts body)

end NixLean.Core
