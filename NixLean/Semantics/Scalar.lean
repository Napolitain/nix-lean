import NixLean.Syntax.AST

/-!
A finite, first-order Nix fragment with lexical shadowing and lazy bindings.
The semantics uses names and immutable delayed denotations. No bytecode, heap
addresses, instruction budgets or VM invariants appear in the definition.
-/

namespace NixLean.Core

inductive Scalar where
  | int (n : Int64)
  | bool (b : Bool)
  | str (s : String)
  | null
  deriving BEq, DecidableEq, Repr, Inhabited

abbrev Outcome := Except Diagnostic Scalar

/-- Arithmetic is performed in ℤ. Every result must fit the signed Nix range. -/
def checked (p : Pos) (n : Int) : Outcome :=
  if -(2^63) ≤ n ∧ n < 2^63 then
    .ok (.int (Int64.ofInt n))
  else
    .error ⟨"overflow", "integer overflow", p⟩

inductive Unary where
  | neg | not | requireBool | requireAddend | throwMsg | abortMsg
  deriving Repr, Inhabited

/-- All of these operations are strict in both operands. Short-circuiting
    operators are represented by branches and an explicit Boolean check. -/
inductive Binary where
  | add | sub | mul | div | eq | lt
  deriving Repr, Inhabited

def typeError (p : Pos) (msg : String) : Diagnostic := ⟨"type", msg, p⟩

def unary (p : Pos) (op : Unary) (v : Scalar) : Outcome :=
  match op, v with
  | .neg, .int x => checked p (-x.toInt)
  | .not, .bool b => .ok (.bool (!b))
  | .requireBool, .bool _ => .ok v
  | .requireAddend, .int _ | .requireAddend, .str _ => .ok v
  | .throwMsg, .str s => .error ⟨"throw", s, p⟩
  | .abortMsg, .str s => .error ⟨"abort", s, p⟩
  | .throwMsg, _ | .abortMsg, _ => .error (typeError p "expected a string message")
  | .requireAddend, _ => .error (typeError p "expected an integer or string for addition")
  | .neg, _ => .error (typeError p "expected an integer for negation")
  | _, _ => .error (typeError p "expected a Boolean")

/-- A host resource bound on a *single* concatenation. Return an explicit
    resource failure before allocating an oversized string. -/
def maxStringBytes : Nat := 16 * 1024 * 1024

def appendString (p : Pos) (x y : String) : Outcome :=
  if x.utf8ByteSize + y.utf8ByteSize ≤ maxStringBytes then .ok (.str (x ++ y))
  else .error ⟨"resource", "scalar string exceeds 16 MiB", p⟩

def binary (p : Pos) (op : Binary) (a b : Scalar) : Outcome :=
  match op, a, b with
  | .eq, _, _ => .ok (.bool (a == b))
  | .lt, .int x, .int y => .ok (.bool (decide (x < y)))
  | .lt, .str x, .str y => .ok (.bool (decide (x < y)))
  | .add, .str x, .str y => appendString p x y
  | .add, .int x, .int y => checked p (x.toInt + y.toInt)
  | .sub, .int x, .int y => checked p (x.toInt - y.toInt)
  | .mul, .int x, .int y => checked p (x.toInt * y.toInt)
  | .div, _, .int y =>
    if y == 0 then .error ⟨"division", "division by zero", p⟩
    else match a with
      | .int x => checked p (x.toInt.tdiv y.toInt)
      | _ => .error (typeError p "expected an integer dividend")
  | _, _, _ => .error (typeError p "incompatible scalar operands")

inductive Term where
  | literal (v : Scalar)
  | fail (err : Diagnostic)
  | var (pos : Pos) (name : String)
  | unary (pos : Pos) (op : Unary) (arg : Term)
  | binary (pos : Pos) (op : Binary) (lhs rhs : Term)
  | branch (pos : Pos) (cond yes no : Term)
  | let1 (name : String) (rhs body : Term)
  deriving Repr, Inhabited

/-- A variable denotes a delayed result, including a possible error. Binders
    capture the environment at the definition site. -/
abbrev Env := List (String × (Unit → Outcome))

def lookup (p : Pos) (name : String) (env : Env) : Outcome :=
  match env.lookup name with
  | none => .error ⟨"undefined", s!"undefined variable '{name}'", p⟩
  | some promise => promise ()

def eval : Term → Env → Outcome
  | .literal v, _ => .ok v
  | .fail err, _ => .error err
  | .var p name, env => lookup p name env
  | .unary p op arg, env => do
    let x ← eval arg env
    unary p op x
  | .binary p op lhs rhs, env => do
    let x ← eval lhs env
    let y ← eval rhs env
    binary p op x y
  | .branch p cond yes no, env => do
    match ← eval cond env with
    | .bool true => eval yes env
    | .bool false => eval no env
    | _ => .error (typeError p "expected a Boolean condition")
  | .let1 name rhs body, env =>
    eval body ((name, fun _ => eval rhs env) :: env)

/-- Syntactic free variables, including occurrences in unchosen branches. -/
def Term.free (name : String) : Term → Bool
  | .literal _ | .fail _ => false
  | .var _ x => name == x
  | .unary _ _ a => a.free name
  | .binary _ _ l r => l.free name || r.free name
  | .branch _ c y n => c.free name || y.free name || n.free name
  | .let1 x r b => r.free name || (name != x && b.free name)

end NixLean.Core
