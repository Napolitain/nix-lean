import NixLean.Proofs.RecursiveBinder

/-! A complete demand, including its nested execution and heap updates. -/
namespace NixLean.Recursive
open NixLean.Runtime NixLean.Interpreter

abbrev Result := Except Diagnostic Value

def Code.view (c : Code) (outer : Env) (a : Addr) : View → Result
  | .recursion => .error ⟨"recursion", "infinite recursion encountered", c.use⟩
  | .list => .ok (.list #[a])
  | .function =>
    .ok (.closure (.simple c.formal) c.body (c.scope outer a) c.site (some c.name))

def Code.readback (c : Code) (outer : Env) (a : Addr) (p : Pos) : Reply → Result
  | .answer v => c.view outer a v
  | .beforeDemand => .error ⟨"resource", "evaluation depth exceeded", p⟩
  | .beforeBody => .error ⟨"resource", "evaluation depth exceeded", c.rhs.pos⟩
  | .beforeRead => .error ⟨"resource", "evaluation depth exceeded", c.use⟩
  | .noSteps => .error ⟨"resource", "expression step limit exceeded", c.rhs.pos⟩

def Code.cell (c : Code) (outer : Env) (a : Addr) (cached : Bool) : Cell :=
  if cached then .evaluated (c.view outer a (meaning c.kind)) else .suspended (c.job outer a)

def room (s : Machine) : Bool := decide (s.stats.expressions < s.config.maxSteps)

def visit (s : Machine) : Event → Machine
  | .settle | .retryRead => advance s 1
  | _ => s

/-- At the end of a started request the concrete address holds either the
    settled result or its original suspension, ready for a resource retry. -/
def Code.next (c : Code) (outer : Env) (a : Addr) (s : Machine) : Event → Machine
  | .refused => s
  | .hit => s.hit
  | event =>
    let ran := visit (s.beginDemand a) event
    {ran with heap := Heap.write ran.heap a (c.cell outer a (event == .settle))}

private theorem exhausted (ops : Ops) (env : Env) (e : Expr) (s : Machine)
    (full : s.config.maxSteps ≤ s.stats.expressions) :
    (eval ops env e).run.run s =
      pure (.error ⟨"resource", "expression step limit exceeded", e.pos⟩, s) := by
  have g : (get : EvalM Machine).run.run s = pure (.ok s, s) := rfl
  rw [eval, bind_ok g, bind_ok g, ite_eq_left full]
  rfl

private theorem list (ops : Ops) (outer : Env) (c : Code) (a : Addr) (s : Machine)
    (name : c.name ≠ "__curPos") (direct : s.redirects.isEmpty)
    (steps : s.stats.expressions < s.config.maxSteps) :
    (eval ops (c.scope outer a) (.loc c.site (.list [c.body]))).run.run s =
      pure (.ok (.list #[a]), advance s 1) := by
  refine (Lexical.enter c.site steps (do
    return .list (← [c.body].toArray.mapM (delay (c.scope outer a))))).trans ?_
  have delayed := alias c outer a (advance s 1) name direct
  have one : ([c.body].toArray.mapM (delay (c.scope outer a))).run.run (advance s 1) =
      pure (.ok #[a], advance s 1) := by
    rw [Array.mapM, Array.mapM.map, dite_eq_left (show 0 < [c.body].toArray.size from Nat.zero_lt_succ _)]
    erw [bind_ok delayed]
    rw [Array.mapM.map, dite_eq_right (show ¬ 0 + 1 < [c.body].toArray.size from Nat.lt_irrefl _)]
    rfl
  rw [bind_ok one]
  rfl

private theorem run_lambda (prim : Primitives) (depth : Nat) (p : Pos) (c : Code) (outer : Env) (a : Addr)
    (s : Machine) (kind : c.kind = .constant) (steps : s.stats.expressions < s.config.maxSteps) :
    (runWork (operations prim (depth+1)) p (c.job outer a)).run.run s =
      pure (c.view outer a .function, advance s 1) := by
  let value := Value.closure (.simple c.formal) c.body (c.scope outer a) c.site
  have evaluated : (eval (operations prim depth) (c.scope outer a)
      (.loc c.site (.lambda (.simple c.formal) c.body))).run.run s =
      pure (.ok value, advance s 1) := Lexical.enter c.site steps (pure value)
  simp only [Code.job, Code.inScope, kind, Code.rhs, runWork, evalNamed, Expr.unloc, operations,
    bind_ok evaluated]
  rfl

/-- The body does not touch the live slot. The recursive read observes
    the black hole only if enough depth remains after entering the body. -/
theorem work (prim : Primitives) (depth : Nat) (p : Pos) (outer : Env) (c : Code)
    (a : Addr) (s : Machine) (name : c.name ≠ "__curPos") (direct : s.redirects.isEmpty)
    (live : s.heap[a]? = some .evaluating) :
    let event := request c.kind false (room s) (depth+1)
    (runWork (operations prim depth) p (c.job outer a)).run.run s =
      pure (c.readback outer a p event.1, visit s event.2) := by
  cases depth with
  | zero =>
    rcases c with ⟨name, formal, kind, site, use, extra⟩
    cases kind <;> rfl
  | succ depth =>
    by_cases steps : s.stats.expressions < s.config.maxSteps
    · simp only [request, room, steps, decide_true, Bool.false_eq_true, Bool.not_true, ↓reduceIte,
        Nat.succ_ne_zero, Nat.succ.injEq, Code.readback]
      cases h : c.kind with
      | singleton =>
        simp only [reduceCtorEq, and_false, ↓reduceIte, Code.job, Code.inScope, h, Code.rhs]
        exact list (operations prim depth) outer c a s name direct steps
      | constant =>
        simp only [reduceCtorEq, and_false, ↓reduceIte]
        exact run_lambda prim depth p c outer a s h steps
      | self =>
        have same : Lexical.target s a = a := by simp [Lexical.target, direct]
        have read := Lexical.lexical_read (operations prim depth) (c.scope outer a) c.use c.name
          name (bound c outer a) steps
        rw [same] at read
        simp only [Code.job, Code.inScope, h, Code.rhs, Code.body, runWork, operations, read]
        cases depth with
        | zero => rfl
        | succ n => exact force_reentry (operations prim n) c.use a (advance s 1) live
    · have stopped := exhausted (operations prim depth) (c.scope outer a) c.rhs s (Nat.le_of_not_gt steps)
      simp only [request, room, steps, decide_false, Bool.false_eq_true, Bool.not_false, ↓reduceIte,
        Nat.succ_ne_zero, Code.readback, visit]
      cases h : c.kind
      all_goals simp only [Code.job, Code.inScope, h, runWork, evalNamed, operations, Code.rhs, Code.body,
        Expr.unloc] at stopped ⊢
      all_goals first | exact stopped | rw [bind_error stopped]

theorem visit_heap (s : Machine) (event : Event) : (visit s event).heap = s.heap := by
  cases event <;> rfl

theorem active (s : Machine) (a : Addr) (job : Work)
    (ready : s.heap[a]? = some (.suspended job)) :
    Cell.History s.heap (s.beginDemand a).heap ∧
    ∀ event, (visit (s.beginDemand a) event).heap[a]? = some .evaluating := by
  refine ⟨.update (.refl _) ready (.start _), ?_⟩
  intro event
  have lt := (Array.getElem?_eq_some_iff.mp ready).choose
  simp [visit_heap, Machine.beginDemand, Heap.write, lt]

private theorem completion (c : Code) (outer : Env) (a : Addr) (p : Pos) (s : Machine) (n : Nat) :
    let event := request c.kind false (room s) (n+1)
    let ran := visit (s.beginDemand a) event.2
    {ran with heap := Heap.write ran.heap a (Cell.complete (·.category == "resource")
        (.suspended (c.job outer a)) (c.readback outer a p event.1))} = c.next outer a s event.2 := by
  simp only [request, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  rcases c with ⟨name, formal, kind, site, use, extra⟩
  cases kind <;> rfl

/-- No hypothesis about the outcome of nested evaluation, heap stability
    or a future history. All budgets and both incoming slot states occur. -/
theorem demand (prim : Primitives) (depth : Nat) (p : Pos) (outer : Env) (c : Code)
    (a : Addr) (s : Machine) (cached : Bool) (name : c.name ≠ "__curPos")
    (direct : s.redirects.isEmpty) (ready : s.heap[a]? = some (c.cell outer a cached)) :
    let event := request c.kind cached (room s) depth
    ((operations prim depth).force p a).run.run s =
      pure (c.readback outer a p event.1, c.next outer a s event.2) := by
  cases depth with
  | zero => rfl
  | succ depth =>
    cases cached with
    | true => exact force_cached (operations prim depth) p a s _ ready
    | false =>
      let event := request c.kind false (room s) (depth+1)
      let after := visit (s.beginDemand a) event.2
      have live : (s.beginDemand a).heap[a]? = some .evaluating :=
        (active s a (c.job outer a) ready).2 .refused
      have run := work prim depth p outer c a (s.beginDemand a) name direct live
      dsimp only
      rw [← completion c outer a p s depth]
      funext w
      exact force_suspended (operations prim depth) p a s (c.job outer a) ready w w
        (c.readback outer a p event.1) after (by rw [run]; rfl)

theorem other (c : Code) (outer : Env) (s : Machine) (event : Event) {a i : Addr}
    (different : a ≠ i) : (c.next outer a s event).heap[i]? = s.heap[i]? := by
  cases event <;>
    simp [Code.next, visit, advance, Machine.hit, Machine.beginDemand, Heap.write, different]

theorem history (c : Code) (outer : Env) (s : Machine) (depth : Nat) (a : Addr) (cached : Bool)
    (ready : s.heap[a]? = some (c.cell outer a cached)) :
    let event := (request c.kind cached (room s) depth).2
    Cell.History s.heap (c.next outer a s event).heap := by
  cases depth with
  | zero => exact .refl _
  | succ depth =>
    cases cached with
    | true => exact .refl _
    | false =>
      have begun := (active s a (c.job outer a) ready).1
      have live := (active s a (c.job outer a) ready).2 .refused
      simp only [request, Bool.false_eq_true, ↓reduceIte]
      split
      · exact .update begun live (.retry _)
      split
      · exact .update begun live (.retry _)
      split
      · exact .update begun live (.retry _)
      · exact .update begun live (.finish _)

/-- A legal history alone need not protect outstanding work. In this
    fragment even a failed demand leaves all enclosing active slots live. -/
structure Protects (s t : Machine) : Prop where
  legal : Cell.History s.heap t.heap
  live : ∀ i : Addr, s.heap[i]? = some .evaluating → t.heap[i]? = some .evaluating

theorem Protects.trans {s t u : Machine} (st : Protects s t) (tu : Protects t u) : Protects s u :=
  ⟨st.legal.trans tu.legal, fun i h => tu.live i (st.live i h)⟩

theorem install_protects (outer : Env) (c : Code) (s : Machine) :
    Protects s (c.install outer s) := by
  refine ⟨install_history outer c s, ?_⟩
  intro i live
  have lt := (Array.getElem?_eq_some_iff.mp live).choose
  simp only [Code.install, Array.getElem?_push, ite_eq_right (Nat.ne_of_lt lt), live]

theorem demand_protects (c : Code) (outer : Env) (s : Machine) (depth : Nat) (a : Addr)
    (cached : Bool) (ready : s.heap[a]? = some (c.cell outer a cached)) :
    let event := (request c.kind cached (room s) depth).2
    Protects s (c.next outer a s event) := by
  refine ⟨history c outer s depth a cached ready, ?_⟩
  intro i live
  have different : a ≠ i := by
    intro eq
    subst i
    rw [ready] at live
    cases cached <;> simp [Code.cell] at live
  rw [other c outer s _ different]
  exact live

/-- After a first adequate request, every later legal heap agrees on this
    particular slot. This includes the memoized active-reentry diagnostic. -/
theorem settle (prim : Primitives) (depth : Nat) (p : Pos) (outer : Env) (c : Code)
    (a : Addr) (s : Machine) (name : c.name ≠ "__curPos") (direct : s.redirects.isEmpty)
    (ready : s.heap[a]? = some (.suspended (c.job outer a)))
    (steps : s.stats.expressions < s.config.maxSteps) :
    let r := c.view outer a (meaning c.kind)
    let t := c.next outer a s .settle
    ((operations prim (depth+3)).force p a).run.run s = pure (r, t) ∧ Protects s t ∧
      ∀ (u : Machine), Cell.History t.heap u.heap → ∀ (ops : Ops) (q : Pos),
        (force ops q a).run.run u = pure (r, u.hit) := by
  have adequate :
      request c.kind false (room s) (depth+3) = (.answer (meaning c.kind), .settle) := by
    simp [request, room, steps]
  have run := demand prim (depth+3) p outer c a s false name direct ready
  have legal := demand_protects c outer s (depth+3) a false ready
  rw [adequate] at run legal
  refine ⟨run, legal, ?_⟩
  intro u hist ops q
  apply force_cached ops q a u
  apply hist.stable
  have lt := (Array.getElem?_eq_some_iff.mp ready).choose
  simp [Code.next, Code.cell, visit, advance, Machine.beginDemand, Heap.write, lt]

end NixLean.Recursive
