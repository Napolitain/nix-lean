import NixLean.Eval.Force
import NixLean.Proofs.Heap

/-!
Theorems about the function called by the native interpreter. The parameter
`ops` gives the recursive operations at the remaining depth. Theorems quantify
over the before and after tokens of one action. No token is created or run
from pure code.
-/
namespace NixLean.Runtime

private theorem get_run (s : Machine) :
    (get : EvalM Machine).run.run s = pure (.ok s, s) := rfl
private theorem modify_run (f : Machine → Machine) (s : Machine) :
    (modify f : EvalM Unit).run.run s = pure (.ok (), f s) := rfl
private theorem io_pure {α β} (a : α) (f : α → IO β) : (pure a >>= f) = f a := rfl
private theorem st_pure {α β} (a : α) (f : α → StateT Machine IO β) :
    (pure a >>= f) = f a := rfl
private theorem handle_run {α} (body : EvalM α) (handler : Diagnostic → EvalM α) :
    (tryCatch body handler).run = (do
      match ← body.run with
      | .ok x => pure (.ok x)
      | .error e => (handler e).run) := by
  change (ExceptT.tryCatch body handler).run = _
  unfold ExceptT.tryCatch ExceptT.mk ExceptT.run
  apply congrArg (fun k : Except Diagnostic α → StateT Machine IO (Except Diagnostic α) =>
    body.run >>= k)
  funext r
  cases r <;> rfl

private theorem io_start {α} (x : α) (w : Void IO.RealWorld) :
    (pure x : IO α) w = .ok x w := rfl

private theorem io_step {α β} (x : IO α) (f : α → IO β) (w : Void IO.RealWorld) :
    (x >>= f) w = match x w with
      | .ok a w' => f a w'
      | .error e w' => .error e w' := by
  change EST.bind x f w = _
  unfold EST.bind
  cases x w <;> rfl

def Machine.hit (s : Machine) : Machine :=
  { s with stats := { s.stats with hits := s.stats.hits + 1 } }

def Machine.beginDemand (s : Machine) (a : Addr) : Machine :=
  { s with heap := Heap.write s.heap a .evaluating
           stats := { s.stats with forced := s.stats.forced + 1 } }

/-- A cache hit returns precisely the original value or diagnostic, with
    no change to the heap and no opportunity for IO from the suspended work. -/
theorem force_cached (ops : Ops) (p : Pos) (a : Addr) (s : Machine) (r : Except Diagnostic Value)
    (found : s.heap[a]? = some (.evaluated r)) :
    (force ops p a).run.run s = pure (r, s.hit) := by
  cases r <;>
    simp only [force, getCell, bump, found, Heap.inspect_evaluated, ExceptT.run_bind, StateT.run_bind,
      get_run, modify_run, ExceptT.run_pure, StateT.run_pure, io_pure, st_pure, ofExcept,
      ExceptT.run_throw, Machine.hit]

theorem force_reentry (ops : Ops) (p : Pos) (a : Addr) (s : Machine)
    (found : s.heap[a]? = some .evaluating) :
    (force ops p a).run.run s =
      pure (.error ⟨"recursion", "infinite recursion encountered", p⟩, s) := by
  simp only [force, getCell, failAt, found, Heap.inspect, ExceptT.run_bind, StateT.run_bind,
    get_run, ExceptT.run_pure, StateT.run_pure, io_pure, st_pure, ExceptT.run_throw]

/-- If the work returns, forwarding its complete state and token, including
    intervening allocations, is compatible with updating just this slot. -/
theorem force_suspended (ops : Ops) (p : Pos) (a : Addr) (s : Machine) (job : Work)
    (found : s.heap[a]? = some (.suspended job))
    (w w' : Void IO.RealWorld) (r : Except Diagnostic Value) (after : Machine)
    (work : (runWork ops p job).run.run (s.beginDemand a) w = .ok (r, after) w') :
    (force ops p a).run.run s w =
      .ok (r, { after with
        heap := Heap.write after.heap a (Heap.complete (·.category == "resource") job r) }) w' := by
  unfold Machine.beginDemand at work
  cases r <;>
    simp only [force, getCell, putCell, bump, found, Heap.inspect, ExceptT.run_bind, StateT.run_bind,
      get_run, modify_run, ExceptT.run_pure, StateT.run_pure, io_pure, st_pure, ofExcept,
      ExceptT.run_throw, handle_run, io_start, io_step, work]
  rfl

/-- For every outcome other than resource exhaustion, a second force in
    any subsequent legal heap returns the first result without executing
    further work. We require the nested computation to leave the slot live. -/
theorem force_once (ops : Ops) (p : Pos) (a : Addr) (s : Machine) (job : Work)
    (found : s.heap[a]? = some (.suspended job))
    (w w' : Void IO.RealWorld) (r : Except Diagnostic Value) (after : Machine)
    (work : (runWork ops p job).run.run (s.beginDemand a) w = .ok (r, after) w')
    (live : after.heap[a]? = some .evaluating)
    (permanent : ∀ e, r = .error e → e.category ≠ "resource") :
    ∃ final : Machine, (force ops p a).run.run s w = .ok (r, final) w' ∧
      ∀ (other : Machine), Heap.History final.heap other.heap →
        ∀ (ops' : Ops) (q : Pos), (force ops' q a).run.run other = pure (r, other.hit) := by
  refine ⟨_, force_suspended ops p a s job found w w' r after work, ?_⟩
  intro other legal ops' q
  apply force_cached ops' q a other r
  apply legal.stable
  have lt := (Array.getElem?_eq_some_iff.mp live).choose
  have settled : Heap.complete (·.category == "resource") job r = Heap.Cell.evaluated r := by
    cases r with
    | ok => rfl
    | error e => simp [Heap.complete, Heap.Cell.evaluated, permanent e rfl]
  simp [settled, Heap.write, lt]

theorem force_retry (ops : Ops) (p : Pos) (a : Addr) (s : Machine) (job : Work)
    (found : s.heap[a]? = some (.suspended job))
    (w w' : Void IO.RealWorld) (e : Diagnostic) (after : Machine)
    (work : (runWork ops p job).run.run (s.beginDemand a) w = .ok (.error e, after) w')
    (live : after.heap[a]? = some .evaluating) (resource : e.category = "resource") :
    ∃ final : Machine, (force ops p a).run.run s w = .ok (.error e, final) w' ∧
      final.heap[a]? = some (.suspended job) := by
  refine ⟨_, force_suspended ops p a s job found w w' _ after work, ?_⟩
  have lt := (Array.getElem?_eq_some_iff.mp live).choose
  simp [Heap.complete, resource, Heap.write, lt]

end NixLean.Runtime
