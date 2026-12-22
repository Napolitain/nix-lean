import NixLean.Proofs.InterpreterControl
import NixLean.Proofs.Surface

/-!
For a fragment of located surface expressions, show that lowering succeeds
and the actual reference evaluator agrees with the resulting scalar program.
No intermediate syntax or second evaluator is needed.
-/
namespace NixLean.Interpreter
open NixLean.Runtime

inductive Kind where
  | int | bool

def result : Core.Binary → Kind
  | .eq | .lt => .bool
  | _ => .int

/-- A purely syntactic judgement on the real parser trees. The last index
    bounds expression visits. A conditional charges only the larger arm.
    A failed equality assertion may repeat its test.
    Negation costs two visits before the operand because it synthesizes zero. -/
inductive Fragment : Expr → Kind → Nat → Prop where
  | int (p : Pos) (i : Int64) : Fragment (.loc p (.int i.toInt)) .int 1
  | binary (p : Pos) (op : Core.Binary) {a b : Expr} {i j : Nat} :
      Fragment a .int i → Fragment b .int j →
      Fragment (.loc p (.binary (operator op) a b)) (result op) (1 + i + j)
  | neg (p : Pos) {a : Expr} {i : Nat} :
      Fragment a .int i → Fragment (.loc p (.unary .neg a)) .int (2 + i)
  | branch (p : Pos) {c y n : Expr} {k : Kind} {i j l : Nat} :
      Fragment c .bool i → Fragment y k j → Fragment n k l →
      Fragment (.loc p (.ifThenElse c y n)) k (1 + i + max j l)
  | assertion (p : Pos) {c a : Expr} {k : Kind} {i j : Nat} :
      Fragment c .bool i → Fragment a k j →
      Fragment (.loc p (.assertIn c a)) k (1 + i + max i j)

/-- Typed expressions can still fail, including intermediate overflow. -/
inductive Typed : Kind → Core.Outcome → Prop where
  | error {k : Kind} (d : Diagnostic) : Typed k (.error d)
  | int (i : Int64) : Typed .int (.ok (.int i))
  | bool (b : Bool) : Typed .bool (.ok (.bool b))

/-- A bound on the actual interpreter action. IO effects are excluded by
    equality to a pure action. Each call consumes at least one expression. -/
def Runs (e : Expr) (budget : Nat) (out : Core.Outcome) : Prop :=
  ∀ (prim : Primitives) (env : Env) (s : Machine) (depth : Nat),
    Globals env s → budget ≤ depth → s.stats.expressions + budget ≤ s.config.maxSteps →
    ∃ spent, 0 < spent ∧ spent ≤ budget ∧
      ((operations prim depth).eval env e).run.run s = pure (observe out, advance s spent)

private structure Agreement (e : Expr) (k : Kind) (budget : Nat) (out : Core.Outcome) : Prop where
  positive : 0 < budget
  typed : Typed k out
  runs : Runs e budget out

private theorem next (prim : Primitives) (depth : Nat) (env : Env) (e : Expr) :
    (operations prim (depth + 1)).eval env e = eval (operations prim depth) env e := rfl

private theorem checked_typed (p : Pos) (i : Int) :
    Typed .int (Core.checked p i) := by
  rw [Core.checked]
  split <;> constructor

private theorem binary_typed (p : Pos) (op : Core.Binary) (x y : Int64) :
    Typed (result op) (Core.binary p op (.int x) (.int y)) := by
  cases op <;> rw [Core.binary]
  all_goals try first | exact checked_typed _ _ | constructor
  split
  · constructor
  · exact checked_typed _ _

private theorem lit (p : Pos) (x : Int64) :
    Agreement (.loc p (.int x.toInt)) .int 1 (.ok (.int x)) := by
  refine ⟨by decide, .int x, ?_⟩
  intro prim env s depth _ hd hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show depth ≠ 0 by omega)
  exact ⟨1, by decide, by decide, eval_int (operations prim d) env p x (s := s) (by omega)⟩

private theorem synthetic :
    Agreement (.int 0) .int 1 (.ok (.int 0)) := by
  refine ⟨by decide, .int 0, ?_⟩
  intro prim env s depth _ hd hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show depth ≠ 0 by omega)
  exact ⟨1, by decide, by decide, eval_zero (operations prim d) env (s := s) (by omega)⟩

private theorem operation_left (p : Pos) (op : Core.Binary) (d : Diagnostic) (y : Core.Outcome) :
    Surface.operation p (operator op) (.error d) y = .error d := by
  cases op <;> rfl

private theorem operation_right (p : Pos) (op : Core.Binary) (x : Int64) (d : Diagnostic) :
    Surface.operation p (operator op) (.ok (.int x)) (.error d) = .error d := by
  cases op <;> rfl

private theorem operation_int (p : Pos) (op : Core.Binary) (x y : Int64) :
    Surface.operation p (operator op) (.ok (.int x)) (.ok (.int y)) =
      Core.binary p op (.int x) (.int y) := by
  cases op <;> rfl

private theorem binary_agreement (p : Pos) (op : Core.Binary)
    {a b : Expr} {i j : Nat} {x y : Core.Outcome}
    (l : Agreement a .int i x) (r : Agreement b .int j y) :
    Agreement (.loc p (.binary (operator op) a b)) (result op) (1 + i + j)
      (Surface.operation p (operator op) x y) := by
  obtain ⟨il, tx, rl⟩ := l
  obtain ⟨_, ty, rr⟩ := r
  refine ⟨by omega, ?_, ?_⟩
  · cases tx with
    | error => rw [operation_left]; constructor
    | int =>
      cases ty with
      | error => rw [operation_right]; constructor
      | int => rw [operation_int]; exact binary_typed _ _ _ _
  intro prim env s depth g hd hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show depth ≠ 0 by omega)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have room : s.stats.expressions < s.config.maxSteps := by omega
  obtain ⟨u, _, hu, left⟩ := rl prim env (advance s 1) (n+1) g (by omega)
    (by simp only [advance]; omega)
  have g' : Globals env (advance s 1) := g
  cases tx with
  | error d =>
    refine ⟨1 + u, by omega, by omega, ?_⟩
    rw [next, eval_binary _ _ _ _ _ _ room, operation_left, ← advance_add]
    exact binary_error_left _ _ _ _ g' (d := d) left
  | int x =>
    obtain ⟨v, _, hv, right⟩ := rr prim env (advance (advance s 1) u) (n+1) g (by omega)
      (by simp only [advance]; omega)
    refine ⟨1 + u + v, by omega, by omega, ?_⟩
    rw [next, eval_binary _ _ _ _ _ _ room, ← advance_add, ← advance_add]
    cases ty with
    | error d =>
      rw [operation_right]
      exact binary_error_right _ _ _ g' (x := x.toInt) (d := d) left right
    | int y =>
      rw [operation_int]
      exact binary_int prim n p op g' (x := x) (y := y) left right

private theorem neg (p : Pos) {a : Expr} {i : Nat} {x : Core.Outcome}
    (arg : Agreement a .int i x) :
    Agreement (.loc p (.unary .neg a)) .int (2 + i) (x >>= Core.unary p .neg) := by
  have same : Surface.operation p (operator .sub) (.ok (.int 0)) x =
      (x >>= Core.unary p .neg) := by
    cases arg.typed with
    | error => rfl
    | int n =>
      change Core.checked p ((0 : Int64).toInt - n.toInt) = Core.checked p (-n.toInt)
      simp
  rw [← same]
  obtain ⟨pos, ty, run⟩ := binary_agreement p .sub synthetic arg
  refine ⟨pos, ty, ?_⟩
  intro prim env s depth g hd hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show depth ≠ 0 by omega)
  obtain ⟨u, h, hu, body⟩ := run prim env s (d+1) g hd hs
  refine ⟨u, h, hu, ?_⟩
  have room : s.stats.expressions < s.config.maxSteps := by omega
  rw [next, eval_neg _ _ _ _ room]
  rw [next, eval_binary _ _ _ _ _ _ room] at body
  exact body

private theorem conditional (p : Pos) {c y n : Expr} {i j l : Nat} {k : Kind}
    {ct yt nt : Core.Term}
    (test : Agreement c .bool i (Core.eval ct []))
    (yes : Agreement y k j (Core.eval yt [])) (no : Agreement n k l (Core.eval nt [])) :
    Agreement (.loc p (.ifThenElse c y n)) k (1 + i + max j l)
      (Core.eval (.branch p ct yt nt) []) := by
  obtain ⟨_, tc, rc⟩ := test
  rw [Core.eval]
  generalize Core.eval ct [] = x at tc rc ⊢
  refine ⟨by omega, ?_, ?_⟩
  · cases tc with
    | error d => exact .error d
    | bool b =>
      cases b
      · exact no.typed
      · exact yes.typed
  intro prim env s depth g hd hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show depth ≠ 0 by omega)
  have room : s.stats.expressions < s.config.maxSteps := by omega
  obtain ⟨u, _, hu, test⟩ := rc prim env (advance s 1) d g (by omega)
    (by simp only [advance]; omega)
  cases tc with
  | error err =>
    exact ⟨1 + u, by omega, by omega, by
      rw [next, ← advance_add]
      exact eval_if_error _ _ _ _ _ _ room (d := err) test⟩
  | bool b =>
    have step := eval_if (operations prim d) env p c y n room (b := b) test
    cases b
    · obtain ⟨v, _, hv, branch⟩ := no.runs prim env (advance (advance s 1) u) d g (by omega)
        (by simp only [advance]; omega)
      refine ⟨1 + u + v, by omega, by omega, ?_⟩
      rw [next, step, ← advance_add, ← advance_add]
      exact branch
    · obtain ⟨v, _, hv, branch⟩ := yes.runs prim env (advance (advance s 1) u) d g (by omega)
        (by simp only [advance]; omega)
      refine ⟨1 + u + v, by omega, by omega, ?_⟩
      rw [next, step, ← advance_add, ← advance_add]
      exact branch

private theorem assertion (p : Pos) {c a : Expr} {i j : Nat} {k : Kind}
    {ct bt : Core.Term}
    (test : Agreement c .bool i (Core.eval ct [])) (body : Agreement a k j (Core.eval bt [])) :
    Agreement (.loc p (.assertIn c a)) k (1 + i + max i j)
      (Core.eval (.branch p ct bt (.fail ⟨"assertion", "assertion failed", p⟩)) []) := by
  obtain ⟨_, tc, rc⟩ := test
  rw [Core.eval]
  generalize Core.eval ct [] = x at tc rc ⊢
  refine ⟨by omega, ?_, ?_⟩
  · cases tc with
    | error d => exact .error d
    | bool b =>
      cases b
      · exact .error _
      · exact body.typed
  intro prim env s depth g hd hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show depth ≠ 0 by omega)
  have room : s.stats.expressions < s.config.maxSteps := by omega
  obtain ⟨u, _, hu, test⟩ := rc prim env (advance s 1) d g (by omega)
    (by simp only [advance]; omega)
  cases tc with
  | error err =>
    refine ⟨1 + u, by omega, by omega, ?_⟩
    rw [next, ← advance_add]
    exact eval_assert_error _ _ _ _ _ room (d := err) test
  | bool b =>
    have step := eval_assert (operations prim d) env p c a room (b := b) test
    cases b
    · cases h : explainsEquality c with
      | false =>
        refine ⟨1 + u, by omega, by omega, ?_⟩
        rw [next, step, ← advance_add]
        exact assert_once _ _ _ _ _ h
      | true =>
        obtain ⟨v, _, hv, retry⟩ := rc prim env (advance (advance s 1) u) d g (by omega)
          (by simp only [advance]; omega)
        refine ⟨1 + u + v, by omega, by omega, ?_⟩
        rw [next, step, ← advance_add, ← advance_add]
        exact assert_recheck _ _ _ _ h (v := .bool false) retry
    · obtain ⟨v, _, hv, branch⟩ := body.runs prim env (advance (advance s 1) u) d g (by omega)
        (by simp only [advance]; omega)
      refine ⟨1 + u + v, by omega, by omega, ?_⟩
      rw [next, step, ← advance_add, ← advance_add]
      exact branch

private theorem lower_binary (p : Pos) (op : Core.Binary) (a b : Core.Term) :
    ∃ t, Pipeline.lowerBinary p [] (operator op) a b = .ok t := by
  cases op <;> exact ⟨_, rfl⟩

private theorem agrees {e : Expr} {k : Kind} {budget : Nat} (h : Fragment e k budget) :
    ∃ t, (∀ p, Pipeline.lowerExpr e [] p = .ok t) ∧ Agreement e k budget (Core.eval t []) := by
  induction h with
  | int p i =>
    refine ⟨.literal (.int i), ?_, lit p i⟩
    intro q
    rw [Pipeline.lowerExpr, Pipeline.lowerExpr, (Core.checked_exact p i.toInt i).mpr rfl]
  | binary p op _ _ l r =>
    obtain ⟨lt, hl, left⟩ := l
    obtain ⟨rt, hr, right⟩ := r
    obtain ⟨t, ht⟩ := lower_binary p op lt rt
    refine ⟨t, ?_, ?_⟩
    · intro q
      rw [Pipeline.lowerExpr, Pipeline.lowerExpr, hl p, hr p]
      exact ht
    · rw [Pipeline.lowerBinary_correct ht]
      exact binary_agreement p op left right
  | neg p _ sub =>
    obtain ⟨t, ht, body⟩ := sub
    refine ⟨.unary p .neg t, ?_, neg p body⟩
    intro q
    rw [Pipeline.lowerExpr, Pipeline.lowerExpr, ht p]
    rfl
  | branch p _ _ _ l y n =>
    obtain ⟨ct, hc, test⟩ := l
    obtain ⟨yt, hy, yes⟩ := y
    obtain ⟨nt, hn, no⟩ := n
    refine ⟨.branch p ct yt nt, ?_, conditional p test yes no⟩
    intro q
    rw [Pipeline.lowerExpr, Pipeline.lowerExpr, hc p, hy p, hn p]
    rfl
  | assertion p _ _ l r =>
    obtain ⟨ct, hc, test⟩ := l
    obtain ⟨bt, hb, body⟩ := r
    refine ⟨.branch p ct bt (.fail ⟨"assertion", "assertion failed", p⟩), ?_,
      assertion p test body⟩
    intro q
    rw [Pipeline.lowerExpr, Pipeline.lowerExpr, hc p, hb p]
    rfl

/-- Success of lowering and exact agreement of the mathematical semantics,
    the real interpreter action and every scalar compiler configuration. -/
theorem fragment_correct {e : Expr} {k : Kind} {budget : Nat} (h : Fragment e k budget) :
    ∃ t, Pipeline.lower e = .ok t ∧ Typed k (Core.eval t []) ∧
      Runs e budget (Core.eval t []) ∧
      (∀ out, Surface.Observes e [] {} [] out ↔ Core.eval t [] = out) ∧
      ∀ opts, VM.execute (Pipeline.compileWith t opts) = Core.eval t [] := by
  obtain ⟨t, lower, ok⟩ := agrees h
  exact ⟨t, lower {}, ok.typed, ok.runs,
    fun out => Pipeline.lowerExpr_correct (lower {}) [] out,
    fun opts => Compiler.compile_correct t opts⟩

/-- The interpreter and VM agree for any initial state under a frame
    of global names. In particular a successful scalar outcome is optional. -/
theorem interpreter_vm {e : Expr} {k : Kind} {budget : Nat} (h : Fragment e k budget)
    (opts : Core.Optimizations) (prim : Primitives) (dir : String) (s : Machine) (depth : Nat)
    (hd : budget ≤ depth) (hs : s.stats.expressions + budget ≤ s.config.maxSteps) :
    ∃ t, Pipeline.lower e = .ok t ∧ ∃ spent, 0 < spent ∧ spent ≤ budget ∧
      ((operations prim depth).eval {frames := .table s.globals .empty .full, dir} e).run.run s =
        pure (observe (VM.execute (Pipeline.compileWith t opts)), advance s spent) := by
  obtain ⟨t, lower, _, run, _, compiler⟩ := fragment_correct h
  refine ⟨t, lower, ?_⟩
  rw [compiler]
  exact run prim _ s depth (globals_frame s dir) hd hs

end NixLean.Interpreter
