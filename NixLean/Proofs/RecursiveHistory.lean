import NixLean.Proofs.RecursiveDemand

/-! Any finite sequence of demands on the slot installed by the binder. -/
namespace NixLean.Recursive
open NixLean.Runtime NixLean.Interpreter

/-- Interpret the ledger as a concrete machine relative to the original
    heap. This pins every prior cell, all counters, and the next free slot. -/
def Code.image (c : Code) (outer : Env) (s : Machine) (l : Ledger) : Machine :=
  {s with
    heap := s.heap.push (c.cell outer s.heap.size l.cached)
    stats := {s.stats with forced := s.stats.forced + l.starts
                           hits := s.stats.hits + l.reads
                           expressions := s.stats.expressions + l.visits}}

def remaining (s : Machine) : Nat := s.config.maxSteps - s.stats.expressions

private theorem room_image (c : Code) (outer : Env) (s : Machine) (l : Ledger) :
    room (c.image outer s l) = decide (l.visits < remaining s) := by
  simp only [room, Code.image, remaining]
  exact decide_eq_decide.mpr (by omega)

private theorem update (c : Code) (outer : Env) (s : Machine) (l : Ledger) (event : Event)
    (fresh : event = .retry ∨ event = .retryRead → l.cached = false) :
    c.next outer s.heap.size (c.image outer s l) event =
      c.image outer s (l.record event) := by
  cases event
  case' retry => have h := fresh (.inl rfl)
  case' retryRead => have h := fresh (.inr rfl)
  all_goals
    simp only [Code.next, visit, advance, Machine.beginDemand, Machine.hit, Code.image,
      Ledger.record, replace_last, Nat.add_assoc]
  all_goals first | rfl | rw [h]; rfl

private theorem request_update (c : Code) (outer : Env) (s : Machine) (l : Ledger) (depth : Nat) :
    let event := (request c.kind l.cached (room (c.image outer s l)) depth).2
    c.next outer s.heap.size (c.image outer s l) event =
      c.image outer s (l.record event) := by
  apply update
  cases h : l.cached
  · exact fun _ => rfl
  · cases depth <;> simp [request]

/-- Test client. The StateT action runs each real force in turn, retaining
    its resulting state and recording a caught diagnostic as an observation. -/
def probes (prim : Primitives) (p : Pos) (a : Addr) : List Nat → StateT Machine IO (List Result)
  | [] => pure []
  | depth :: rest => do
    let x ← ((operations prim depth).force p a).run
    let xs ← probes prim p a rest
    return x :: xs

private theorem ioPure {α β} (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl

theorem schedule (prim : Primitives) (p : Pos) (outer : Env) (c : Code) (s : Machine)
    (l : Ledger) (depths : List Nat)
    (name : c.name ≠ "__curPos") (direct : s.redirects.isEmpty) :
    let result := predict c.kind (remaining s) l depths
    (probes prim p s.heap.size depths).run (c.image outer s l) =
      pure (result.1.map (c.readback outer s.heap.size p), c.image outer s result.2) ∧
    Protects (c.image outer s l) (c.image outer s result.2) := by
  induction depths generalizing l with
  | nil => exact ⟨rfl, .mk (.refl _) (fun _ h => h)⟩
  | cons depth rest ih =>
    have step := demand prim depth p outer c s.heap.size (c.image outer s l) l.cached
      name direct Array.getElem?_push_size
    have legal := demand_protects c outer (c.image outer s l) depth s.heap.size l.cached
      Array.getElem?_push_size
    dsimp only at step legal
    rw [request_update, room_image] at step legal
    generalize h : request c.kind l.cached (decide (l.visits < remaining s)) depth = event
      at step legal
    obtain ⟨answer, event⟩ := event
    have tail := ih (l.record event)
    simp only [predict, h]
    refine ⟨?_, legal.trans tail.2⟩
    rw [probes, StateT.run_bind, step, ioPure]
    simp only [StateT.run_bind, tail.1, ioPure]
    rfl

/-- Install the binding, resolve its own field and observe that address.
    The client uses metadata returned by the binder, without knowing the
    allocation policy or reading the predicted ledger. -/
def run (prim : Primitives) (p : Pos) (outer : Env) (c : Code) (depths : List Nat) :
    EvalM (List Result) := do
  let (frame, _) ← bindings (operations prim 1) p outer true c.group none
  let a ← requireField p frame c.selected
  EvalState.ofRun (do return .ok (← probes prim p a depths))

theorem run_schedule (prim : Primitives) (p : Pos) (outer : Env) (c : Code)
    (s : Machine) (depths : List Nat) (space : s.heap.size < s.config.maxCells)
    (name : c.name ≠ "__curPos") (direct : s.redirects.isEmpty) :
    let result := predict c.kind (remaining s) {} depths
    (run prim p outer c depths).run.run s =
      pure (.ok (result.1.map (c.readback outer s.heap.size p)), c.image outer s result.2) ∧
    Protects s (c.image outer s result.2) := by
  obtain ⟨observations, legal⟩ := schedule prim p outer c s {} depths name direct
  refine ⟨?_, (install_protects outer c s).trans legal⟩
  have found : requireField p (c.frame s.heap.size) c.selected = pure s.heap.size := by
    rw [requireField, selected_addr]
  rw [run, bind_ok (install _ p outer c s space name direct)]
  letI : LawfulMonad EvalM := EvalState.laws
  simp only [found, pure_bind, EvalState.run_ofRun]
  change ((probes prim p s.heap.size depths >>= fun rs => pure (Except.ok rs)) :
    StateT Machine IO (Except Diagnostic (List Result))).run (c.image outer s {}) = _
  rw [StateT.run_bind, observations]
  rfl

/-- The actual let-expression, including its body read. The two syntax
    visits are separate from the step budget available to the first demand. -/
theorem term (prim : Primitives) (depth : Nat) (p q : Pos) (outer : Env)
    (c : Code) (s : Machine) (space : s.heap.size < s.config.maxCells)
    (steps : s.stats.expressions + 2 ≤ s.config.maxSteps)
    (name : c.name ≠ "__curPos") (use : c.selected ≠ "__curPos")
    (direct : s.redirects.isEmpty) :
    let base := advance s 2
    let event := request c.kind false (room base) depth
    let final := c.image outer base (({} : Ledger).record event.2)
    ((operations prim (depth+2)).eval outer (c.term p (.loc q (.var c.selected)))).run.run s =
      pure (c.readback outer s.heap.size q event.1, final) ∧ Protects s final := by
  let base := advance s 2
  let start := c.image outer base {}
  have step := demand prim depth q outer c s.heap.size start false name direct
    Array.getElem?_push_size
  have legal := demand_protects c outer start depth s.heap.size false Array.getElem?_push_size
  have update : c.next outer s.heap.size start (request c.kind false (room base) depth).2 =
      c.image outer base (({} : Ledger).record (request c.kind false (room base) depth).2) :=
    request_update c outer base {} depth
  dsimp only
  rw [← update]
  have binder := install_protects outer c s
  have pre : Protects s start := ⟨binder.legal, binder.live⟩
  refine ⟨?_, pre.trans legal⟩
  refine (enter (operations prim (depth+1)) p outer c s _ space (by omega) name direct).trans ?_
  have enough : (c.install outer (advance s 1)).stats.expressions <
      (c.install outer (advance s 1)).config.maxSteps := by
    simp only [Code.install, advance]
    omega
  refine (Lexical.lexical_read (operations prim depth) (c.scope outer s.heap.size) q c.selected
    use (selected c outer s.heap.size) enough).trans ?_
  have same : Lexical.target (c.install outer (advance s 1)) s.heap.size = s.heap.size := by
    change Lexical.target s s.heap.size = _
    simp [Lexical.target, direct]
  rw [same]
  exact step

end NixLean.Recursive
