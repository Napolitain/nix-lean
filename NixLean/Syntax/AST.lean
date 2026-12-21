import Std

namespace NixLean

/-- One-based locations. The source is a file name or the label for an expression. -/
structure Pos where
  source : String := "<expr>"
  line : Nat := 1
  column : Nat := 1
  deriving Repr, Inhabited, BEq

instance : ToString Pos := ⟨fun p => s!"{p.source}:{p.line}:{p.column}"⟩

structure Diagnostic where
  category : String
  message : String
  pos : Pos := {}
  deriving Repr, Inhabited

instance : ToString Diagnostic := ⟨fun d => s!"{d.pos}: error[{d.category}]: {d.message}"⟩

inductive BinOp where
  | add | sub | mul | div | eq | ne | lt | le | gt | ge
  | and | or | impl | update | concat
  deriving Repr, BEq, Inhabited

inductive UnOp where
  | neg | not
  deriving Repr, BEq, Inhabited

inductive Key (α : Type) where
  | named (name : String)
  | dynamic (term : α)
  deriving Repr, Inhabited

/-- Dotted definitions are merged into nested sets during parsing. Bare
    inherit refers to the enclosing scope, even under a recursive binder. -/
inductive Binding (α : Type) where
  | assign (key : Key α) (rhs : α)
  | inheritName (name : String)
  | inheritFrom (source : α) (names : List String)
  deriving Repr, Inhabited

abbrev Positions := Std.TreeMap String Pos

inductive Param (α : Type) where
  | simple (name : String)
  | pattern (fields : List (String × Option α)) (ellipsis : Bool) (aliasName : Option String)
      (positions : Positions := {})
  deriving Repr, Inhabited

/-- Positions belong to definitions. Two fields can name the same delayed
    value but differ in where each definition appears. -/
structure FieldSites where
  named : Positions := {}
  dynamic : List Pos := []
  deriving Repr, Inhabited

/-- Surface tree. true, false and null are shadowable variables. String and
    path fragments use str for literal text. Other fragments are coerced. -/
inductive Expr where
  | loc (pos : Pos) (term : Expr)
  | int (n : Int)
  | float (n : Float)
  | str (s : String)
  | interpolate (parts : List Expr)
  | path (parts : List Expr)
  | homePath (expanded : String)
  | var (name : String)
  | list (items : List Expr)
  | attrs (recursive : Bool) (bindings : List (Binding Expr)) (sites : FieldSites := {})
  | letIn (bindings : List (Binding Expr)) (body : Expr)
  | lambda (param : Param Expr) (body : Expr)
  | app (fn arg : Expr)
  | select (base : Expr) (keys : List (Key Expr)) (fallback : Option Expr)
  | hasAttr (base : Expr) (keys : List (Key Expr))
  | withIn (attrs body : Expr)
  | assertIn (cond body : Expr)
  | ifThenElse (cond yes no : Expr)
  | binary (op : BinOp) (lhs rhs : Expr)
  | unary (op : UnOp) (arg : Expr)
  deriving Repr, Inhabited

def Expr.pos (e : Expr) (fallback : Pos := {}) : Pos :=
  match e with
  | .loc p _ => p
  | _ => fallback

def Expr.unloc : Expr → Expr
  | .loc _ e => e.unloc
  | e => e

end NixLean
