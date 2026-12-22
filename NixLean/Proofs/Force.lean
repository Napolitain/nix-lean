import NixLean.Proofs.EvalState
import NixLean.Eval.Force
import NixLean.Proofs.PackedCell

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
private theorem io_start {α} (x : α) (w : Void IO.RealWorld) :
    (pure x : IO α) w = .ok x w := rfl

private theorem io_step {α β} (x : IO α) (f : α → IO β) (w : Void IO.RealWorld) :
    (x >>= f) w = match x w with
      | .ok a w' => f a w'
      | .error e w' => .error e w' := by
  change EST.bind x f w = _
  unfold EST.bind
  cases x w <;> rfl

/-- The pre-fusion action, kept in the proof library as an independent
    sequence of slot lookup, inspection, counter updates and completion. -/
def forceReference (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  match Cell.inspect (← getCell p a) with
  | .invalid => failAt p "internal" "uninitialized recursive binding"
  | .reentry => failAt p "recursion" "infinite recursion encountered"
  | .cached result =>
    bump fun s => { s with hits := s.hits + 1 }
    ofExcept result
  | .run pending =>
    putCell a .evaluating
    bump fun s => { s with forced := s.forced + 1 }
    try
      let v ← runPacked ops p pending
      putCell a (Cell.complete (·.category == "resource") pending (.ok v))
      return v
    catch err =>
      -- A fuel limit is a property of the run. Never memoize it as a Nix exception.
      putCell a (Cell.complete (·.category == "resource") pending (.error err))
      throw err

private theorem get_world (s : Machine) (w : Void IO.RealWorld) :
    (get : EvalM Machine) s w = .ok s s w := rfl
private theorem pure_world {α : Type} (x : α) (s : Machine) (w : Void IO.RealWorld) :
    (pure x : EvalM α) s w = .ok x s w := rfl

/-- Equality of EvalM actions quantifies over every initial machine and
    IO token. It covers invalid addresses, cached values and diagnostics,
    reentry and every pending job, including jobs that fail in host IO. -/
theorem force_eq_reference (ops : Ops) (p : Pos) (a : Addr) :
    force ops p a = forceReference ops p a := by
  funext s w
  simp only [force, forceReference, getCell, EvalState.bind_world, get_world, pure_world]
  cases s.heap[a]? with
  | none => rfl
  | some cell => cases cell <;> rfl

/-- A cache hit returns precisely the original value or diagnostic, with
    no change to the heap and no opportunity for IO from the suspended work. -/
theorem force_cached (ops : Ops) (p : Pos) (a : Addr) (s : Machine) (r : Except Diagnostic Value)
    (found : s.heap[a]? = some (.evaluated r)) :
    (force ops p a).run.run s = pure (r, s.hit) := by
  rw [force_eq_reference]
  cases r <;>
    simp only [forceReference, getCell, bump, found, Cell.inspect_evaluated,
      EvalState.run_bind, StateT.run_bind, get_run, modify_run, EvalState.run_pure,
      StateT.run_pure, io_pure, st_pure, ofExcept, EvalState.run_throw, Machine.hit]

theorem force_reentry (ops : Ops) (p : Pos) (a : Addr) (s : Machine)
    (found : s.heap[a]? = some .evaluating) :
    (force ops p a).run.run s =
      pure (.error ⟨"recursion", "infinite recursion encountered", p⟩, s) := by
  rw [force_eq_reference]
  simp only [forceReference, getCell, failAt, found, Cell.inspect, EvalState.run_bind,
    StateT.run_bind, get_run, EvalState.run_pure, StateT.run_pure, io_pure, st_pure,
    EvalState.run_throw]

theorem runPacked_suspended (ops : Ops) (p : Pos) (w : Work) :
    runPacked ops p (.suspended w) = runWork ops p w := by
  cases w <;> rfl

/-- Each dispatched action runs exactly the job prescribed by the
    protocol. In particular no running slot, reservation or completed
    value can reach dispatch as a pending action. -/
theorem runPacked_exact (ops : Ops) (p : Pos) (c pending : Cell)
    (request : c.inspect = .run pending) :
    ∃ w, c.unpack = .suspended w ∧ pending = .suspended w ∧
      runPacked ops p pending = runWork ops p w := by
  have view := Cell.inspect_pack c.unpack
  rw [Cell.pack_unpack, request] at view
  cases h : c.unpack <;> rw [h] at view <;> cases view
  exact ⟨_, rfl, rfl, runPacked_suspended _ _ _⟩

/-- If the work returns, forwarding its complete state and token, including
    intervening allocations, is compatible with updating just this slot. -/
theorem force_suspended (ops : Ops) (p : Pos) (a : Addr) (s : Machine) (job : Work)
    (found : s.heap[a]? = some (.suspended job))
    (w w' : Void IO.RealWorld) (r : Except Diagnostic Value) (after : Machine)
    (work : (runWork ops p job).run.run (s.beginDemand a) w = .ok (r, after) w') :
    (force ops p a).run.run s w =
      .ok (r, { after with
        heap := Heap.write after.heap a (Cell.complete (·.category == "resource") (.suspended job) r) }) w' := by
  rw [force_eq_reference]
  unfold Machine.beginDemand at work
  cases r <;>
    simp only [forceReference, getCell, putCell, bump, found, Cell.inspect_suspended,
      runPacked_suspended, EvalState.run_bind, StateT.run_bind,
      get_run, modify_run, EvalState.run_pure, StateT.run_pure, io_pure, st_pure, ofExcept,
      EvalState.run_throw, EvalState.run_tryCatch, io_start, io_step, work]
  rfl

/-- Execute one demand on the actual interpreter using the generic heap
    as the specification of allocation and completion. The new heap is
    exactly its pointwise encoding, including every other slot produced by
    nested work. The result, remaining state and IO token are unchanged. -/
theorem force_protocol (ops : Ops) (p : Pos) (a : Addr) (s : Machine) (job : Work)
    (found : (s.heap.map Cell.unpack)[a]? = some (.suspended job))
    (w w' : Void IO.RealWorld) (r : Except Diagnostic Value) (after : Machine)
    (work : (runWork ops p job).run.run (s.beginDemand a) w = .ok (r, after) w') :
    let done := Heap.complete (·.category == "resource") job r
    let final := Heap.write (after.heap.map Cell.unpack) a done
    (force ops p a).run.run s w = .ok (r, { after with heap := final.map Cell.pack }) w' := by
  have slot : s.heap[a]? = some (.suspended job) := by
    change s.heap[a]? = some (Cell.pack (.suspended job))
    simpa [Function.comp_def, Cell.pack_unpack] using congrArg (Option.map Cell.pack) found
  dsimp only
  rw [force_suspended ops p a s job slot w w' r after work]
  rw [← Cell.unpack_complete, ← Cell.unpack_write]
  simp [Function.comp_def, Cell.pack_unpack]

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
      ∀ (other : Machine), Cell.History final.heap other.heap →
        ∀ (ops' : Ops) (q : Pos), (force ops' q a).run.run other = pure (r, other.hit) := by
  refine ⟨_, force_suspended ops p a s job found w w' r after work, ?_⟩
  intro other legal ops' q
  apply force_cached ops' q a other r
  apply legal.stable
  have lt := (Array.getElem?_eq_some_iff.mp live).choose
  have settled : Cell.complete (·.category == "resource") (.suspended job) r = Cell.evaluated r := by
    cases r with
    | ok => rfl
    | error e => simp [Cell.complete, Cell.evaluated, permanent e rfl]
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
  simp [Cell.complete, resource, Heap.write, lt]

end NixLean.Runtime
