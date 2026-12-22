import NixLean.Proofs.EvalState
import NixLean.Proofs.InterpreterArithmetic

/-!
Run equations for the executable interpreter. They preserve the entire IO
action, including the state reached by a subexpression on failure.
-/
namespace NixLean.Interpreter
open NixLean.Runtime

/-- Re-express the actual observation boundary with the previous transformer
    stack. Conversion applies independently to each of the three operations. -/
theorem runWith_prior (ops : Ops) (config : Config) (dir : String) (e : Expr)
    (observe : Ops → Pos → Value → EvalM String) :
    runWith ops config dir e observe = (do
      let action : EvalState.Prior Diagnostic Machine String := do
        let frame ← installGlobals.prior
        let value ← (ops.eval {frames := .table frame .empty .full, dir} e).prior
        (observe ops e.pos value).prior
      let (result, s) ← action.run.run {config}
      return (result, s.stats, s.heap.size)) := by
  unfold runWith
  simp only [← EvalState.prior_bind]
  rfl

private theorem io_pure {α β} (a : α) (f : α → IO β) : (pure a >>= f) = f a := rfl

theorem bind_ok {α β} {m : EvalM α} {s s' : Machine} {x : α}
    (h : m.run.run s = pure (.ok x, s')) (f : α → EvalM β) :
    (m >>= f).run.run s = (f x).run.run s' := by
  simp only [EvalState.run_bind, StateT.run_bind, h, io_pure]

theorem bind_error {α β} {m : EvalM α} {s s' : Machine} {d : Diagnostic}
    (h : m.run.run s = pure (.error d, s')) (f : α → EvalM β) :
    (m >>= f).run.run s = pure (.error d, s') := by
  simp only [EvalState.run_bind, StateT.run_bind, h, io_pure, StateT.run_pure]

private theorem ofExcept_run (r : Except Diagnostic Value) (s : Machine) :
    (ofExcept r : EvalM Value).run.run s = pure (r, s) := by
  cases r <;> rfl

private theorem return_run (m : EvalM Value) (s : Machine) :
    (m >>= fun v => pure v).run.run s = m.run.run s := by
  letI : LawfulMonad EvalM := EvalState.laws
  rw [bind_pure]

/-- The arithmetic primitives reached by Nix operator desugaring must
    resolve to their original addresses. A frame of globals suffices. -/
def Globals (env : Env) (s : Machine) : Prop :=
  ∀ name : String, env.lookup name = s.globals.get? name

-- Eliminate the interpreter's shadowed-intrinsic path without assumptions
-- about the behavior of a user-defined replacement.
private theorem global {env : Env} {s : Machine} (g : Globals env s) (name : String)
    (yes no : EvalM Value) :
    (do if env.lookup name != (← get).globals.get? name then yes else no : EvalM Value).run.run s =
      no.run.run s := by
  change (if env.lookup name != s.globals.get? name then yes else no).run.run s = _
  simp [g name]

private theorem lt_run (ops : Ops) (p : Pos) {env : Env} (a b : Expr) {s : Machine}
    (g : Globals env s) :
    (binary ops p env .lt a b).run.run s =
    (do let x ← ops.eval env a
        let y ← ops.eval env b
        pure (Value.bool (← ops.less p x y)) >>= fun r => pure r : EvalM Value).run.run s := by
  apply global g "__lessThan"

private theorem sub_run (ops : Ops) (p : Pos) {env : Env} (a b : Expr) {s : Machine}
    (g : Globals env s) :
    (binary ops p env .sub a b).run.run s =
    (do let x ← ops.eval env a
        let y ← ops.eval env b
        arithmetic p .sub x y >>= fun r => pure r : EvalM Value).run.run s := by
  apply global g "__sub"

private theorem mul_run (ops : Ops) (p : Pos) {env : Env} (a b : Expr) {s : Machine}
    (g : Globals env s) :
    (binary ops p env .mul a b).run.run s =
    (do let x ← ops.eval env a
        let y ← ops.eval env b
        arithmetic p .mul x y >>= fun r => pure r : EvalM Value).run.run s := by
  apply global g "__mul"

private theorem div_run (ops : Ops) (p : Pos) {env : Env} (a b : Expr) {s : Machine}
    (g : Globals env s) :
    (binary ops p env .div a b).run.run s =
    (do let x ← ops.eval env a
        let y ← ops.eval env b
        arithmetic p .div x y >>= fun r => pure r : EvalM Value).run.run s := by
  apply global g "__div"

private theorem equal_int (prim : Primitives) (n : Nat) (p : Pos) (x y : Int64) :
    (operations prim (n+1)).equal p (.int x.toInt) (.int y.toInt) = pure (x == y) := by
  change (pure (x.toInt == y.toInt) : EvalM Bool) = _
  rw [show (x.toInt == y.toInt) = (x == y) from
    Bool.eq_iff_iff.mpr (by simpa using (Int64.toInt_inj (x := x) (y := y)))]

private theorem less_int (prim : Primitives) (n : Nat) (p : Pos) (x y : Int64) :
    (operations prim (n+1)).less p (.int x.toInt) (.int y.toInt) = pure (decide (x < y)) := by
  change (pure (decide (x.toInt < y.toInt)) : EvalM Bool) = _
  simp [Int64.lt_iff_toInt_lt]

private theorem arith_run (p : Pos) (op : Core.Binary) (x y : Int64)
    (arith : op ≠ .eq ∧ op ≠ .lt) (s : Machine) :
    (arithmetic p (operator op) (.int x.toInt) (.int y.toInt)).run.run s =
      pure (observe (Core.binary p op (.int x) (.int y)), s) := by
  rw [arithmetic_correct p op x y arith, ofExcept_run]

/-- Both operands succeeded. The comparison methods need at least one
    unit of recursive depth. Arithmetic can still return a diagnostic. -/
theorem binary_int (prim : Primitives) (n : Nat) (p : Pos) (op : Core.Binary)
    {env : Env} {a b : Expr} {s s₁ s₂ : Machine} {x y : Int64} (g : Globals env s)
    (left : ((operations prim (n+1)).eval env a).run.run s = pure (.ok (.int x.toInt), s₁))
    (right : ((operations prim (n+1)).eval env b).run.run s₁ = pure (.ok (.int y.toInt), s₂)) :
    (binary (operations prim (n+1)) p env (operator op) a b).run.run s =
      pure (observe (Core.binary p op (.int x) (.int y)), s₂) := by
  cases op with
  | add =>
    rw [operator, binary, bind_ok left]
    change ((operations prim (n+1)).eval env b >>= arithmetic p .add (.int x.toInt)).run.run s₁ = _
    rw [bind_ok right]
    exact arith_run p .add x y (by simp) s₂
  | sub =>
    rw [operator, sub_run _ _ _ _ g, bind_ok left, bind_ok right, return_run]
    exact arith_run p .sub x y (by simp) s₂
  | mul =>
    rw [operator, mul_run _ _ _ _ g, bind_ok left, bind_ok right, return_run]
    exact arith_run p .mul x y (by simp) s₂
  | div =>
    rw [operator, div_run _ _ _ _ g, bind_ok left, bind_ok right, return_run]
    exact arith_run p .div x y (by simp) s₂
  | eq =>
    rw [operator, binary, bind_ok left, bind_ok right, equal_int]
    rfl
  | lt =>
    rw [operator, lt_run _ _ _ _ g, bind_ok left, bind_ok right, less_int]
    rfl

theorem binary_error_left (ops : Ops) (p : Pos) (op : Core.Binary)
    {env : Env} {a : Expr} (b : Expr) {s s₁ : Machine} {d : Diagnostic} (g : Globals env s)
    (left : (ops.eval env a).run.run s = pure (.error d, s₁)) :
    (binary ops p env (operator op) a b).run.run s = pure (.error d, s₁) := by
  cases op <;> rw [operator]
  all_goals first
    | rw [sub_run _ _ _ _ g, bind_error left]
    | rw [mul_run _ _ _ _ g, bind_error left]
    | rw [div_run _ _ _ _ g, bind_error left]
    | rw [lt_run _ _ _ _ g, bind_error left]
    | rw [binary, bind_error left]

theorem binary_error_right (ops : Ops) (p : Pos) (op : Core.Binary)
    {env : Env} {a b : Expr} {s s₁ s₂ : Machine} {x : Int} {d : Diagnostic} (g : Globals env s)
    (left : (ops.eval env a).run.run s = pure (.ok (.int x), s₁))
    (right : (ops.eval env b).run.run s₁ = pure (.error d, s₂)) :
    (binary ops p env (operator op) a b).run.run s = pure (.error d, s₂) := by
  cases op <;> rw [operator]
  all_goals first
    | rw [sub_run _ _ _ _ g, bind_ok left, bind_error right]
    | rw [mul_run _ _ _ _ g, bind_ok left, bind_error right]
    | rw [div_run _ _ _ _ g, bind_ok left, bind_error right]
    | rw [lt_run _ _ _ _ g, bind_ok left, bind_error right]
    | rw [binary, bind_ok left, bind_error right]
    | rw [binary, bind_ok left]
      change (ops.eval env b >>= arithmetic p .add (.int x)).run.run s₁ = _
      rw [bind_error right]

/-- All other statistics, the heap, environment and configuration persist. -/
def advance (s : Machine) (k : Nat) : Machine :=
  {s with stats := {s.stats with expressions := s.stats.expressions + k}}

theorem advance_add (s : Machine) (i j : Nat) :
    advance (advance s i) j = advance s (i + j) := by
  simp [advance, Nat.add_assoc]

private theorem tick (p : Pos) {s : Machine} (room : s.stats.expressions < s.config.maxSteps)
    (body : EvalM Value) :
    (do if (← get).stats.expressions ≥ (← get).config.maxSteps then
          failAt p "resource" "expression step limit exceeded"
        bump fun t => { t with expressions := t.expressions + 1 }
        body : EvalM Value).run.run s = body.run.run (advance s 1) := by
  have g : (get : EvalM Machine).run.run s = pure (.ok s, s) := rfl
  rw [bind_ok g, bind_ok g, ite_eq_right (Nat.not_le.mpr room)]
  rfl

theorem eval_int (ops : Ops) (env : Env) (p : Pos) (x : Int64)
    {s : Machine} (room : s.stats.expressions < s.config.maxSteps) :
    (eval ops env (.loc p (.int x.toInt))).run.run s =
      pure (.ok (.int x.toInt), advance s 1) := by
  have h : checkedInt p x.toInt = pure (.int x.toInt) := by
    rw [checkedInt_correct, (Core.checked_exact p x.toInt x).mpr rfl]
    rfl
  exact (tick p room (checkedInt p x.toInt)).trans (by rw [h]; rfl)

theorem eval_binary (ops : Ops) (env : Env) (p : Pos) (op : BinOp) (a b : Expr)
    {s : Machine} (room : s.stats.expressions < s.config.maxSteps) :
    (eval ops env (.loc p (.binary op a b))).run.run s =
    (binary ops p env op a b).run.run (advance s 1) := by
  exact tick p room (binary ops p env op a b)

/-- There is no premise about the unchosen arm, or even a restriction
    on its syntax. Only the chosen action runs after the test. -/
theorem eval_if (ops : Ops) (env : Env) (p : Pos) (cond yes no : Expr)
    {s s' : Machine} {b : Bool} (room : s.stats.expressions < s.config.maxSteps)
    (test : (ops.eval env cond).run.run (advance s 1) = pure (.ok (.bool b), s')) :
    (eval ops env (.loc p (.ifThenElse cond yes no))).run.run s =
    (ops.eval env (if b then yes else no)).run.run s' := by
  refine (tick p room (do
    let x ← asBool cond.pos (← ops.eval env cond)
    ops.eval env (if x then yes else no))).trans ?_
  rw [bind_ok test]
  rfl

theorem globals_frame (s : Machine) (dir : String) :
    Globals {frames := .table s.globals .empty .full, dir} s := by
  intro name
  simp only [Env.lookup, Frames.lookup]
  cases s.globals.get? name <;> rfl

theorem eval_exhausted (ops : Ops) (env : Env) (e : Expr)
    {s : Machine} (limit : s.config.maxSteps ≤ s.stats.expressions) :
    (eval ops env e).run.run s =
      pure (.error ⟨"resource", "expression step limit exceeded", e.pos⟩, s) := by
  have g : (get : EvalM Machine).run.run s = pure (.ok s, s) := rfl
  rw [eval, bind_ok g, bind_ok g, ite_eq_left limit]
  rfl

theorem eval_if_error (ops : Ops) (env : Env) (p : Pos) (cond yes no : Expr)
    {s s' : Machine} {d : Diagnostic} (room : s.stats.expressions < s.config.maxSteps)
    (test : (ops.eval env cond).run.run (advance s 1) = pure (.error d, s')) :
    (eval ops env (.loc p (.ifThenElse cond yes no))).run.run s = pure (.error d, s') := by
  refine (tick p room (do
    let x ← asBool cond.pos (← ops.eval env cond)
    ops.eval env (if x then yes else no))).trans ?_
  rw [bind_error test]

theorem eval_assert (ops : Ops) (env : Env) (p : Pos) (cond body : Expr)
    {s s' : Machine} {b : Bool} (room : s.stats.expressions < s.config.maxSteps)
    (test : (ops.eval env cond).run.run (advance s 1) = pure (.ok (.bool b), s')) :
    (eval ops env (.loc p (.assertIn cond body))).run.run s =
      if b then (ops.eval env body).run.run s'
      else (assertionFailure ops env p cond).run.run s' := by
  refine (tick p room (do
    if ← asBool cond.pos (← ops.eval env cond) then ops.eval env body
    else assertionFailure ops env p cond)).trans ?_
  rw [bind_ok test]
  cases b <;> rfl

theorem assert_recheck (ops : Ops) (env : Env) (p : Pos) (cond : Expr)
    {s s' : Machine} {v : Value} (eq : explainsEquality cond = true)
    (test : (ops.eval env cond).run.run s = pure (.ok v, s')) :
    (assertionFailure ops env p cond).run.run s =
      pure (.error ⟨"assertion", "assertion failed", p⟩, s') := by
  rw [assertionFailure, ite_eq_left eq, bind_ok test]
  rfl

theorem assert_once (ops : Ops) (env : Env) (p : Pos) (cond : Expr)
    (s : Machine) (ne : explainsEquality cond = false) :
    (assertionFailure ops env p cond).run.run s =
      pure (.error ⟨"assertion", "assertion failed", p⟩, s) := by
  rw [assertionFailure, ite_eq_right (by simp [ne])]
  rfl

theorem eval_assert_error (ops : Ops) (env : Env) (p : Pos) (cond body : Expr)
    {s s' : Machine} {d : Diagnostic} (room : s.stats.expressions < s.config.maxSteps)
    (test : (ops.eval env cond).run.run (advance s 1) = pure (.error d, s')) :
    (eval ops env (.loc p (.assertIn cond body))).run.run s = pure (.error d, s') := by
  refine (tick p room (do
    if ← asBool cond.pos (← ops.eval env cond) then ops.eval env body
    else assertionFailure ops env p cond)).trans ?_
  rw [bind_error test]

theorem eval_neg (ops : Ops) (env : Env) (p : Pos) (arg : Expr)
    {s : Machine} (room : s.stats.expressions < s.config.maxSteps) :
    (eval ops env (.loc p (.unary .neg arg))).run.run s =
    (binary ops p env .sub (.int 0) arg).run.run (advance s 1) := by
  exact tick p room (binary ops p env .sub (.int 0) arg)

/-- Unary negation evaluates a synthetic, unlocated zero as its left operand. -/
theorem eval_zero (ops : Ops) (env : Env)
    {s : Machine} (room : s.stats.expressions < s.config.maxSteps) :
    (eval ops env (.int 0)).run.run s =
      pure (.ok (.int 0), advance s 1) := by
  exact tick {} room (checkedInt {} 0)

end NixLean.Interpreter
