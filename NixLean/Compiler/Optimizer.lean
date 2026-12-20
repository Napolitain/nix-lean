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

/-- Restrict folding of binary operators to integer literals. In particular
    this never materializes a large concatenated string during compilation. -/
def foldBinary (p : Pos) (op : Binary) (a b : Term) : Term :=
  match a, b with
  | .literal (.int x), .literal (.int y) =>
    foldResult (.binary p op a b) (binary p op (.int x) (.int y))
  | _, _ => .binary p op a b

def choice (opts : Optimizations) (cond : Term) : Option Bool :=
  if opts.pruneBranches then
    match cond with
    | .literal (.bool b) => some b
    | _ => none
  else none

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
    match choice opts c with
    | some true => optimize opts yes
    | some false => optimize opts no
    | none => .branch p c (optimize opts yes) (optimize opts no)
  | .let1 x rhs body => .let1 x (optimize opts rhs) (optimize opts body)

end NixLean.Core
