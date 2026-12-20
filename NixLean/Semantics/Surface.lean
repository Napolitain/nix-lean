import NixLean.Semantics.Scalar

/-!
Big-step observations for the first-order surface fragment. Source syntax
retains simultaneous let groups, applications and logical operators. The
relation uses the scalar domain, diagnostic types and primitive operations
but is independent of lowering, scheduling, optimization and bytecode.
-/

namespace NixLean.Surface
open Core

def constant (name : String) (out : Outcome) : Prop :=
  match name with
  | "true" => out = .ok (.bool true)
  | "false" => out = .ok (.bool false)
  | "null" => out = .ok .null
  | _ => False

def call (p : Pos) (name : String) (arg out : Outcome) : Prop :=
  match name with
  | "throw" => (arg >>= unary p .throwMsg) = out
  | "abort" => (arg >>= unary p .abortMsg) = out
  | _ => False

/-- A truth table determines short-circuiting. If the two choices for the
    second operand lead to the same result, its outcome is unobservable. -/
def logical (p : Pos) (f : Bool → Bool → Bool) (x y : Outcome) : Outcome :=
  match x with
  | .error d => .error d
  | .ok (.bool a) =>
    if f a true == f a false then .ok (.bool (f a true))
    else match y with
      | .error d => .error d
      | .ok (.bool b) => .ok (.bool (f a b))
      | .ok _ => .error (typeError p "expected a Boolean")
  | .ok _ => .error (typeError p "expected a Boolean condition")

def both (p : Pos) (op : Binary) (x y : Outcome) : Outcome := do
  let a ← x
  let b ← y
  binary p op a b

def operation (p : Pos) (op : BinOp) (x y : Outcome) : Outcome :=
  match op with
  | .and => logical p (fun a b => a && b) x y
  | .or => logical p (fun a b => a || b) x y
  | .impl => logical p (fun a b => !a || b) x y
  | .eq => both p .eq x y
  | .ne => both p .eq x y >>= unary p .not
  | .lt => both p .lt x y
  | .gt => both p .lt y x
  | .le => both p .lt y x >>= unary p .not
  | .ge => both p .lt x y >>= unary p .not
  | .add =>
    match x with
    | .error d => .error d
    | .ok (.int _) | .ok (.str _) => both p .add x y
    | .ok _ => .error (typeError p "expected an integer or string for addition")
  | .sub => both p .sub x y
  | .mul => both p .mul x y
  | .div => both p .div x y
  | .update | .concat => .error ⟨"unsupported", "non-scalar operator", p⟩

def names (bs : List (Binding Expr)) : List String :=
  bs.filterMap fun b => match b with
    | .assign (.named x) _ => some x
    | _ => none

def namedOnly (bs : List (Binding Expr)) : Prop :=
  ∀ b ∈ bs, ∃ x rhs, b = .assign (.named x) rhs

theorem unloc_le (e : Expr) : sizeOf e.unloc ≤ sizeOf e := by
  induction e using Expr.unloc.induct with
  | case1 p child ih => simp only [Expr.unloc, Expr.loc.sizeOf_spec]; omega
  | case2 e h => rw [Expr.unloc]; exact Nat.le_refl _; exact h

/-- `scope` records the names in lexical scope, while ρ gives their meanings.
    Binding equations refer to the final, simultaneous environment. Outcomes
    in those equations can be failures, but only demanded failures escape.
    This relation describes finite scalar denotations. No termination claim
    is made for arbitrary Nix source. -/
def Observes (e : Expr) (scope : List String) (p : Pos) (ρ : Env) (out : Outcome) : Prop :=
  match e with
  | .loc q inner => Observes inner scope q ρ out
  | .int n => ∃ i : Int64, i.toInt = n ∧ out = .ok (.int i)
  | .str s => out = .ok (.str s)
  | .var x =>
    if x ∈ scope then lookup p x ρ = out else constant x out
  | .unary op a =>
    ∃ x, Observes a scope p ρ x ∧
      (x >>= unary p (match op with | .neg => .neg | .not => .not)) = out
  | .binary op a b =>
    ∃ x, Observes a scope p ρ x ∧ ∃ y, Observes b scope p ρ y ∧ operation p op x y = out
  | .ifThenElse c y n =>
    ∃ test, Observes c scope p ρ test ∧
      match test with
      | .error d => out = .error d
      | .ok (.bool true) => Observes y scope p ρ out
      | .ok (.bool false) => Observes n scope p ρ out
      | .ok _ => out = .error (typeError p "expected a Boolean condition")
  | .assertIn c body =>
    ∃ test, Observes c scope p ρ test ∧
      match test with
      | .error d => out = .error d
      | .ok (.bool true) => Observes body scope p ρ out
      | .ok (.bool false) => out = .error ⟨"assertion", "assertion failed", p⟩
      | .ok _ => out = .error (typeError p "expected a Boolean condition")
  | .letIn bs body =>
    let localScope := names bs ++ scope
    namedOnly bs ∧ ∃ σ : Env,
      (∀ x rhs, (_hm : Binding.assign (.named x) rhs ∈ bs) → ∀ q,
        Observes rhs localScope p σ (lookup q x σ)) ∧
      (∀ q x, (∀ rhs, Binding.assign (.named x) rhs ∉ bs) → lookup q x σ = lookup q x ρ) ∧
      Observes body localScope p σ out
  | .app f a =>
    ∃ arg, Observes a scope p ρ arg ∧
      match _hf : f.unloc with
      | .lambda (.simple x) body =>
        Observes body (x :: scope) p ((x, fun _ => arg) :: ρ) out
      | .var name => name ∉ scope ∧ call p name arg out
      | .select base [.named name] none =>
        base.unloc = .var "builtins" ∧ "builtins" ∉ scope ∧ call p name arg out
      | _ => False
  | .select base [.named name] none =>
    base.unloc = .var "builtins" ∧ "builtins" ∉ scope ∧ constant name out
  | _ => False
termination_by sizeOf e
decreasing_by
  all_goals simp_wf
  all_goals try omega
  · have h := List.sizeOf_lt_of_mem _hm
    simp at h
    omega
  · have h := unloc_le f
    simp [_hf] at h
    omega

end NixLean.Surface
