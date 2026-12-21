import NixLean.Proofs.Lexical

/-! Linking `(x: x + x) E` to scalar lowering and the VM through real
    closure application, allocation, forcing and a second lexical read. -/
namespace NixLean.Lexical
open NixLean.Runtime
open NixLean.Interpreter

/-- Independent source locations for the call, lambda, plus and two uses. -/
structure Site where
  app : Pos
  fn : Pos
  add : Pos
  left : Pos
  right : Pos

def sum (p : Site) (x : String) : Expr :=
  .loc p.add (.binary .add (.loc p.left (.var x)) (.loc p.right (.var x)))

def twice (p : Site) (x : String) (arg : Expr) : Expr :=
  .loc p.app (.app (.loc p.fn (.lambda (.simple x) (sum p x))) arg)

/-- Literals can enter the heap already evaluated. Direct lexical variables
    can alias another address. This class uses the actual suspension path. -/
def Deferred (a : Expr) : Prop :=
  match a.unloc with
  | .var _ | .int _ | .float _ | .str _ => False
  | _ => True

private def suspend (s : Machine) (env : Env) (arg : Expr) : Machine :=
  {s with heap := s.heap.push (.suspended (.expr env arg))}

private theorem delay_work (env : Env) (arg : Expr) {s : Machine}
    {budget : Nat} (valid : Fragment arg .int budget)
    (deferred : Deferred arg) (space : s.heap.size < s.config.maxCells) :
    (delay env arg).run.run s = pure (.ok s.heap.size, suspend s env arg) := by
  have work : delay env arg = alloc (.suspended (.expr env arg)) arg.pos := by
    generalize Kind.int = k at valid
    cases valid <;> first | exact False.elim deferred | rfl
  have g : (get : EvalM Machine).run.run s = pure (.ok s, s) := rfl
  rw [work, alloc, bind_ok g, bind_ok (show (pure s.heap.size : EvalM Addr).run.run s =
    pure (.ok s.heap.size, s) from rfl), bind_ok g, ite_eq_right (Nat.not_le.mpr space)]
  rfl

private theorem next (prim : Primitives) (depth : Nat) (env : Env) (e : Expr) :
    (operations prim (depth+1)).eval env e = eval (operations prim depth) env e := rfl

private theorem start (prim : Primitives) (depth : Nat) (p : Site) (x : String)
    (env : Env) (arg : Expr) {s : Machine} {budget : Nat}
    (valid : Fragment arg .int budget) (deferred : Deferred arg)
    (space : s.heap.size < s.config.maxCells)
    (room : s.stats.expressions + 2 ≤ s.config.maxSteps) :
    ((operations prim (depth+2)).eval env (twice p x arg)).run.run s =
    ((operations prim depth).eval (bind env x s.heap.size s.config.directFrames) (sum p x)).run.run
      (call (suspend (advance (advance s 1) 1) env arg)) := by
  let ops := operations prim (depth+1)
  let fn := Expr.loc p.fn (.lambda (.simple x) (sum p x))
  let funVal := Value.closure (.simple x) (sum p x) env p.fn
  have fn_ok : (ops.eval env fn).run.run (advance s 1) =
      pure (.ok funVal, advance (advance s 1) 1) :=
    enter p.fn (s := advance s 1) (by simp only [advance]; omega) (pure funVal)
  refine (enter p.app (s := s) (by omega) (do
    ops.apply p.app (← ops.eval env fn) (← delay env arg))).trans ?_
  rw [bind_ok fn_ok, bind_ok (delay_work env arg (s := advance (advance s 1) 1) valid deferred space)]
  exact apply_simple prim depth p.app x (sum p x) env s.heap.size _ p.fn

private theorem replace_last (h : Array Cell) (v v' : Cell) :
    Heap.write (h.push v) h.size v' = h.push v' := by
  simp [Heap.write, Array.setIfInBounds, Array.set_push]

private def before (s : Machine) (env : Env) (arg : Expr) : Machine :=
  advance (call (suspend (advance (advance s 1) 1) env arg)) 1

private def active (s : Machine) (env : Env) (arg : Expr) : Machine :=
  (advance (before s env arg) 1).beginDemand s.heap.size

/-- The first read evaluates the argument exactly once and installs the
    result with the interpreter's usual retry policy. -/
def complete (s : Machine) (env : Env) (arg : Expr) (spent : Nat) (out : Core.Outcome) : Machine :=
  let cell := Cell.complete (·.category == "resource") (.suspended (.expr env arg)) (observe out)
  {s with heap := s.heap.push cell
          stats := { s.stats with expressions := s.stats.expressions + 4 + spent
                                  applications := s.stats.applications + 1
                                  forced := s.stats.forced + 1 }}

private theorem first_read (prim : Primitives) (depth : Nat) (q : Pos) (x : String)
    (env : Env) (arg : Expr) (s : Machine) (spent : Nat) (out : Core.Outcome)
    (ordinary : x ≠ "__curPos") (direct : s.redirects.isEmpty)
    (room : s.stats.expressions + 4 ≤ s.config.maxSteps)
    (work : ((operations prim depth).eval env arg).run.run (active s env arg) =
      pure (observe out, advance (active s env arg) spent)) :
    ((operations prim (depth+2)).eval (bind env x s.heap.size s.config.directFrames)
      (.loc q (.var x))).run.run
      (before s env arg) = pure (observe out, complete s env arg spent out) := by
  let a := s.heap.size
  let pending := advance (before s env arg) 1
  let job := Work.expr env arg
  let done := advance (active s env arg) spent
  have found : (bind env x s.heap.size s.config.directFrames).lookup x = some a := by
    simp [nearest, a]
  have budget : (before s env arg).stats.expressions < (before s env arg).config.maxSteps := room
  have same : target (before s env arg) a = a := by
    change target s a = a
    simp [target, direct]
  rw [next, lexical_read _ _ _ _ ordinary found budget, same]
  have reserved : pending.heap[a]? = some (.suspended job) := Array.getElem?_push_size
  have update : { done with
      heap := Heap.write done.heap a (Cell.complete (·.category == "resource") (.suspended job) (observe out)) } =
      complete s env arg spent out := by
    simp only [done, active, a, before, advance, call, suspend, Machine.beginDemand, job,
      complete, replace_last]
  rw [← update]
  funext w
  exact force_suspended (operations prim depth) q a pending job reserved w w (observe out) done
    (by change ((operations prim depth).eval env arg).run.run (active s env arg) w = _
        rw [work]
        rfl)

private theorem second_read (prim : Primitives) (depth : Nat) (q : Pos) (x : String)
    (env : Env) (arg : Expr) (s : Machine) (spent : Nat) (i : Int64)
    (ordinary : x ≠ "__curPos") (direct : s.redirects.isEmpty)
    (room : s.stats.expressions + 5 + spent ≤ s.config.maxSteps) :
    let done := complete s env arg spent (.ok (.int i))
    ((operations prim (depth+2)).eval (bind env x s.heap.size s.config.directFrames)
      (.loc q (.var x))).run.run
      done = pure (.ok (.int i.toInt), (advance done 1).hit) := by
  let done := complete s env arg spent (.ok (.int i))
  have found : (bind env x s.heap.size s.config.directFrames).lookup x = some s.heap.size := by
    simp [nearest]
  have budget : done.stats.expressions < done.config.maxSteps := by
    simp only [done, complete]
    omega
  have same : target done s.heap.size = s.heap.size := by
    change target s s.heap.size = _
    simp [target, direct]
  dsimp only
  rw [next, lexical_read _ _ _ _ ordinary found budget, same]
  exact force_cached (operations prim depth) q s.heap.size (advance done 1)
    (.ok (.int i.toInt)) Array.getElem?_push_size

private theorem add_twice (ops : Ops) (env : Env) (p : Pos) (l r : Expr)
    {s s₁ s₂ : Machine} (i : Int64)
    (left : (ops.eval env l).run.run s = pure (.ok (.int i.toInt), s₁))
    (right : (ops.eval env r).run.run s₁ = pure (.ok (.int i.toInt), s₂)) :
    (binary ops p env .add l r).run.run s =
      pure (observe (Core.binary p .add (.int i) (.int i)), s₂) := by
  rw [binary, bind_ok left]
  change (ops.eval env r >>= arithmetic p .add (.int i.toInt)).run.run s₁ = _
  rw [bind_ok right]
  have h := arithmetic_correct p .add i i (by simp)
  rw [operator] at h
  rw [h]
  cases observe (Core.binary p .add (.int i) (.int i)) <;> rfl

def twiceCore (p : Site) (x : String) (arg : Core.Term) : Core.Term :=
  .let1 x arg (.binary p.add .add (.unary p.add .requireAddend (.var p.left x)) (.var p.right x))

theorem lower_twice (p : Site) (x : String) {arg : Expr} {budget : Nat} {t : Core.Term}
    (ordinary : x ≠ "__curPos") (valid : Fragment arg .int budget)
    (lowered : Pipeline.lower arg = .ok t) :
    Pipeline.lower (twice p x arg) = .ok (twiceCore p x t) := by
  have ha : Pipeline.lowerExpr arg [] p.app = .ok t := by
    unfold Pipeline.lower at lowered
    generalize Kind.int = k at valid
    cases valid <;> rw [Pipeline.lowerExpr] at lowered ⊢ <;> exact lowered
  have hv (q : Pos) : Pipeline.lowerExpr (.loc q (.var x)) [x] p.add = .ok (.var q x) := by
    rw [Pipeline.lowerExpr, Pipeline.lowerExpr.eq_5 _ _ _ ordinary]
    simp
  rw [Pipeline.lower, twice, Pipeline.lowerExpr, Pipeline.lowerExpr, ha]
  have hs : Pipeline.lowerExpr (sum p x) [x] p.app = .ok
      (.binary p.add .add (.unary p.add .requireAddend (.var p.left x)) (.var p.right x)) := by
    rw [sum, Pipeline.lowerExpr, Pipeline.lowerExpr, hv, hv]
    rfl
  change (do return Core.Term.let1 x t (← Pipeline.lowerExpr (sum p x) [x] p.app)) = _
  rw [hs]
  rfl

private theorem denote (p : Site) (x : String) {t : Core.Term} (typed : Typed .int (Core.eval t [])) :
    Core.eval (twiceCore p x t) [] =
      (do let v ← Core.eval t []
          Core.binary p.add .add v v) := by
  simp only [twiceCore, Core.eval, Core.lookup, List.lookup_cons, beq_self_eq_true]
  generalize Core.eval t [] = r at typed ⊢
  cases typed <;> rfl

/-- A failed first read ends the computation. A successful first read
    charges one more variable visit and exactly one memoization hit. -/
def finalState (s : Machine) (env : Env) (arg : Expr) (spent : Nat) (out : Core.Outcome) : Machine :=
  let done := complete s env arg spent out
  match out with
  | .error _ => done
  | .ok _ => (advance done 1).hit

/-- For any suspended certified integer argument, the actual application
    agrees with the compiled scalar binding and has the stated sharing cost.
    The primitive dispatcher, captured globals and optimizer are arbitrary.
    The argument itself receives `depth` units of recursive depth. -/
theorem shared_argument (p : Site) (x : String) {arg : Expr} {budget : Nat}
    (valid : Fragment arg .int budget) (deferred : Deferred arg) (ordinary : x ≠ "__curPos")
    (prim : Primitives) (depth : Nat) (env : Env) (s : Machine) (opts : Core.Optimizations)
    (globals : Globals env s) (direct : s.redirects.isEmpty)
    (space : s.heap.size < s.config.maxCells) (fuel : budget ≤ depth)
    (steps : s.stats.expressions + 5 + budget ≤ s.config.maxSteps) :
    ∃ t, Pipeline.lower arg = .ok t ∧ Pipeline.lower (twice p x arg) = .ok (twiceCore p x t) ∧
      ∃ spent, 0 < spent ∧ spent ≤ budget ∧
        ((operations prim (depth+5)).eval env (twice p x arg)).run.run s =
          pure (observe (VM.execute (Pipeline.compileWith (twiceCore p x t) opts)),
            finalState s env arg spent (Core.eval t [])) := by
  obtain ⟨t, lower, typed, runs, _, _⟩ := fragment_correct valid
  have room : (active s env arg).stats.expressions + budget ≤ (active s env arg).config.maxSteps := by
    change s.stats.expressions + 4 + budget ≤ s.config.maxSteps
    omega
  obtain ⟨spent, pos, bound, work⟩ := runs prim env (active s env arg) depth globals fuel room
  refine ⟨t, lower, lower_twice p x ordinary valid lower, spent, pos, bound, ?_⟩
  have left := first_read prim depth p.left x env arg s spent (Core.eval t [])
    ordinary direct (by omega) work
  have step : (call (suspend (advance (advance s 1) 1) env arg)).stats.expressions <
      (call (suspend (advance (advance s 1) 1) env arg)).config.maxSteps := by
    change s.stats.expressions + 2 < s.config.maxSteps
    omega
  rw [Pipeline.compileWith, Compiler.compile_correct, denote p x typed,
    start prim (depth+3) _ _ _ _ valid deferred space (by omega), next, sum, eval_binary _ _ _ _ _ _ step]
  generalize Core.eval t [] = out at typed left ⊢
  cases typed with
  | error d =>
    rw [observe, before] at left
    rw [binary, bind_error left]
    rfl
  | int i =>
    rw [observe, value] at left
    exact add_twice _ _ _ _ _ i left
      (second_read prim depth p.right x env arg s spent i ordinary direct (by omega))

end NixLean.Lexical
