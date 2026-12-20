import NixLean.Semantics.Surface
import NixLean.Compiler.Lowering

namespace NixLean.Pipeline
open Core

theorem bind_success {a : Except Diagnostic α} {k : α → Except Diagnostic β} {y : β} :
    (a >>= k) = .ok y ↔ ∃ x, a = .ok x ∧ k x = .ok y := by
  cases a <;> simp [Bind.bind, Except.bind]

theorem pure_success {x y : α} : (pure x : Except Diagnostic α) = .ok y ↔ x = y := by
  exact Except.ok.injEq x y |>.to_iff

theorem unsupported_ne_ok {x : α} {p : Pos} {what : String} : unsupported p what ≠ .ok x := by
  unfold unsupported
  exact nofun

theorem requireGlobal_success {p : Pos} {scope : List String} {x : String} {u : Unit} :
    requireGlobal p scope x = .ok u ↔ x ∉ scope := by
  cases u
  simp [requireGlobal, unsupported]

theorem constant_correct {p : Pos} {name : String} {t : Term} (h : constant p name = .ok t)
    (ρ : Env) (out : Outcome) :
    Surface.constant name out ↔ eval t ρ = out := by
  unfold constant at h
  split at h
  · cases h
    exact eq_comm
  · cases h
    exact eq_comm
  · cases h
    exact eq_comm
  · exact (unsupported_ne_ok h).elim

theorem builtinApp_correct {p : Pos} {name : String} {a t : Term}
    (h : builtinApp p name a = .ok t) (ρ : Env) (out : Outcome) :
    Surface.call p name (eval a ρ) out ↔ eval t ρ = out := by
  unfold builtinApp at h
  split at h
  · cases h
    rfl
  · cases h
    rfl
  · exact (unsupported_ne_ok h).elim

private theorem boolAnd_correct (p : Pos) (a b : Term) (ρ : Env) :
    eval (.branch p a (.unary p .requireBool b) (.literal (.bool false))) ρ =
      Surface.logical p (fun x y => x && y) (eval a ρ) (eval b ρ) := by
  simp only [eval]
  cases eval a ρ with
  | error d => rfl
  | ok x =>
    cases x with
    | bool v =>
      cases v
      · rfl
      · cases eval b ρ with
        | error _ => rfl
        | ok y => cases y <;> rfl
    | _ => rfl

private theorem boolOr_correct (p : Pos) (a b : Term) (ρ : Env) :
    eval (.branch p a (.literal (.bool true)) (.unary p .requireBool b)) ρ =
      Surface.logical p (fun x y => x || y) (eval a ρ) (eval b ρ) := by
  simp only [eval]
  cases eval a ρ with
  | error d => rfl
  | ok x =>
    cases x with
    | bool v =>
      cases v
      · cases eval b ρ with
        | error _ => rfl
        | ok y => cases y <;> rfl
      · rfl
    | _ => rfl

private theorem boolImpl_correct (p : Pos) (a b : Term) (ρ : Env) :
    eval (.branch p a (.unary p .requireBool b) (.literal (.bool true))) ρ =
      Surface.logical p (fun x y => !x || y) (eval a ρ) (eval b ρ) := by
  simp only [eval]
  cases eval a ρ with
  | error d => rfl
  | ok x =>
    cases x with
    | bool v =>
      cases v
      · rfl
      · cases eval b ρ with
        | error _ => rfl
        | ok y => cases y <;> rfl
    | _ => rfl

private theorem add_correct (p : Pos) (a b : Term) (ρ : Env) :
    eval (.binary p .add (.unary p .requireAddend a) b) ρ =
      Surface.operation p .add (eval a ρ) (eval b ρ) := by
  simp only [eval]
  cases eval a ρ with
  | error d => rfl
  | ok x => cases x <;> rfl

theorem lowerBinary_correct {p : Pos} {scope : List String} {op : BinOp} {a b t : Term}
    (h : lowerBinary p scope op a b = .ok t) (ρ : Env) :
    eval t ρ = Surface.operation p op (eval a ρ) (eval b ρ) := by
  cases op <;> simp only [lowerBinary, bind_success, pure_success, requireGlobal_success,
    unsupported_ne_ok] at h
  all_goals try obtain ⟨_, _, h⟩ := h
  all_goals try subst t
  all_goals first
    | rfl
    | contradiction
    | exact add_correct p a b ρ
    | exact boolAnd_correct p a b ρ
    | exact boolOr_correct p a b ρ
    | exact boolImpl_correct p a b ρ

end NixLean.Pipeline
