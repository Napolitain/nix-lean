import NixLean.Compiler.Bindings

namespace NixLean.Pipeline
open Core

private def unsupported (p : Pos) (what : String) : Except Diagnostic α :=
  .error ⟨"unsupported", s!"VM scalar subset does not support {what}", p⟩

private def requireGlobal (p : Pos) (scope : List String) (name : String) :
    Except Diagnostic Unit :=
  if scope.contains name then unsupported p s!"shadowed intrinsic '{name}'" else .ok ()

/-- Mirrors operand demand in the pinned parser. For instance, x <= y is
    !(y < x), which first observes a failure on the right. -/
private def lowerBinary (p : Pos) (scope : List String) (op : BinOp) (a b : Term) :
    Except Diagnostic Term := do
  match op with
  | .add => return .binary p .add (.unary p .requireAddend a) b
  | .sub => requireGlobal p scope "__sub"; return .binary p .sub a b
  | .mul => requireGlobal p scope "__mul"; return .binary p .mul a b
  | .div => requireGlobal p scope "__div"; return .binary p .div a b
  | .eq => return .binary p .eq a b
  | .ne => return .unary p .not (.binary p .eq a b)
  | .lt | .gt | .ge | .le =>
    requireGlobal p scope "__lessThan"
    let test := if op == .gt || op == .le then Term.binary p .lt b a else .binary p .lt a b
    return if op == .ge || op == .le then .unary p .not test else test
  | .and => return .branch p a (.unary p .requireBool b) (.literal (.bool false))
  | .or => return .branch p a (.literal (.bool true)) (.unary p .requireBool b)
  | .impl => return .branch p a (.unary p .requireBool b) (.literal (.bool true))
  | .concat | .update => unsupported p "lists or attribute sets"

private def constant (p : Pos) (name : String) : Except Diagnostic Term :=
  match name with
  | "true" => .ok (.literal (.bool true))
  | "false" => .ok (.literal (.bool false))
  | "null" => .ok (.literal .null)
  | _ => unsupported p s!"global '{name}' as a scalar"

private def builtinApp (p : Pos) (name : String) (a : Term) : Except Diagnostic Term :=
  match name with
  | "throw" => .ok (.unary p .throwMsg a)
  | "abort" => .ok (.unary p .abortMsg a)
  | _ => unsupported p s!"call to '{name}'"

private theorem unloc_le (e : Expr) : sizeOf e.unloc ≤ sizeOf e := by
  induction e using Expr.unloc.induct with
  | case1 p child ih => simp only [Expr.unloc, Expr.loc.sizeOf_spec]; omega
  | case2 e h => rw [Expr.unloc]; exact Nat.le_refl _; exact h

/-- Conversion from the shared parser tree. Non-scalar constructs and cycles
    are rejected at the boundary, even when they occur in an unused arm. -/
def lowerExpr (e : Expr) (scope : List String) (p : Pos) : Except Diagnostic Term :=
  match e with
  | .loc q child => lowerExpr child scope q
  | .int n =>
    match checked p n with
    | .ok v => .ok (.literal v)
    | .error _ => .error ⟨"syntax", "integer literal out of range", p⟩
  | .str s => .ok (.literal (.str s))
  | .var "__curPos" => unsupported p "source positions"
  | .var x => if scope.contains x then .ok (.var p x) else constant p x
  | .unary op a => do
    if op == .neg then requireGlobal p scope "__sub"
    return .unary p (if op == .neg then .neg else .not) (← lowerExpr a scope p)
  | .binary op a b => do
    lowerBinary p scope op (← lowerExpr a scope p) (← lowerExpr b scope p)
  | .ifThenElse c y n => do
    return .branch p (← lowerExpr c scope p) (← lowerExpr y scope p) (← lowerExpr n scope p)
  | .assertIn c body => do
    return .branch p (← lowerExpr c scope p) (← lowerExpr body scope p)
      (.fail ⟨"assertion", "assertion failed", p⟩)
  | .letIn bindings body => do
    if scope.length + bindings.length > 1024 then
      throw ⟨"resource", "VM lexical scope exceeds 1024 bindings", p⟩
    let names ← bindings.mapM fun b => match b with
      | .assign (.named x) _ => pure x
      | _ => unsupported p "inherit or dynamic bindings"
    let localScope := names ++ scope
    let defs ← bindings.attach.mapM fun item => do
      match _hb : item.val with
      | .assign (.named x) rhs =>
        return (x, ← lowerExpr rhs localScope p)
      | _ => unsupported p "inherit or dynamic bindings"
    match schedule defs with
    | none => unsupported p "cyclic or duplicate let bindings"
    | some order => return nest order (← lowerExpr body localScope p)
  | .app f arg => do
    let a ← lowerExpr arg scope p
    match _hf : f.unloc with
    | .lambda (.simple x) body =>
      if scope.length ≥ 1024 then throw ⟨"resource", "VM lexical scope exceeds 1024 bindings", p⟩
      return .let1 x a (← lowerExpr body (x :: scope) p)
    | .var name =>
      requireGlobal p scope name
      builtinApp p name a
    | .select base [.named name] none =>
      match base.unloc with
      | .var "builtins" =>
        requireGlobal p scope "builtins"
        builtinApp p name a
      | _ => unsupported p "indirect function application"
    | _ => unsupported p "indirect function application"
  | .select base [.named name] none => do
    match base.unloc with
    | .var "builtins" =>
      requireGlobal p scope "builtins"
      constant p name
    | _ => unsupported p "attribute selection"
  | .lambda _ _ => unsupported p "first-class functions"
  | .float _ => unsupported p "floating-point numbers"
  | .list _ => unsupported p "lists"
  | .attrs _ _ | .select _ _ _ | .hasAttr _ _ => unsupported p "attribute sets"
  | .withIn _ _ => unsupported p "with"
  | .path _ => unsupported p "paths"
  | .interpolate _ => unsupported p "interpolation"
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · have h := List.sizeOf_lt_of_mem item.property
    simp [_hb] at h
    omega
  · have h := unloc_le f
    simp [_hf] at h
    omega

def lower (e : Expr) : Except Diagnostic Core.Term := lowerExpr e [] {}

end NixLean.Pipeline
