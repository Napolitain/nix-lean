import NixLean.Proofs.RecursiveHistory
import NixLean.Eval.Builtins.Lists

/-! Finite observations of a productive recursive list or closure. -/
namespace NixLean.Recursive
open NixLean.Runtime NixLean.Interpreter

theorem heads (n : Nat) : Observe .list n .list := by
  induction n with
  | zero => exact .stop _
  | succ _ ih => exact .head ih

theorem calls (n : Nat) : Observe .function n .function := by
  induction n with
  | zero => exact .stop _
  | succ _ ih => exact .call ih

theorem no_observation (n : Nat) (v : View) : ¬ Observe .recursion (n+1) v := by
  intro obs
  cases obs

/-- Each observation consumes the value supplied by the preceding action.
    No name, address or environment of the recursive binder is passed here. -/
def inspect (ops : Ops) (p : Pos) (argument : Addr) : Nat → EvalM Value → EvalM Value
  | 0, input => input
  | n+1, input => do
    let x ← input
    let next := match x with
      | .list xs => elemAt ops p xs 0
      | _ => ops.apply p x argument
    inspect ops p argument n next

def Code.closure (c : Code) (outer : Env) (a : Addr) : Value :=
  .closure (.simple c.formal) c.body (c.scope outer a) c.site (some c.name)

/-- Returning through the actual labeled closure resolves the recursive
    binding in its captured scope, without forcing the supplied argument. -/
theorem apply_self (prim : Primitives) (depth : Nat) (p : Pos) (arg : Addr)
    (outer : Env) (c : Code) (a : Addr) (s : Machine)
    (name : c.name ≠ "__curPos") (distinct : c.name ≠ c.formal) (direct : s.redirects.isEmpty)
    (steps : s.stats.expressions < s.config.maxSteps)
    (ready : s.heap[a]? = some (.evaluated (.ok (c.closure outer a)))) :
    ((operations prim (depth+3)).apply p (c.closure outer a) arg).run.run s =
      pure (.ok (c.closure outer a), (advance (Lexical.call s) 1).hit) := by
  rw [Code.closure, Lexical.apply_labeled]
  have found :
      (Lexical.bind (c.scope outer a) c.formal arg s.config.directFrames).lookup c.name = some a := by
    rw [Lexical.nearest _ _ _ _ s.config.directFrames, ite_eq_right distinct, bound]
  refine (Lexical.lexical_read (operations prim (depth+1)) _ c.use c.name
    (s := Lexical.call s) name found steps).trans ?_
  have same : Lexical.target (Lexical.call s) a = a := by
    change Lexical.target s a = a
    simp [Lexical.target, direct]
  rw [same]
  exact force_cached (operations prim depth) c.use a _ _ ready

theorem head_self (prim : Primitives) (depth : Nat) (p : Pos) (a : Addr) (s : Machine)
    (ready : s.heap[a]? = some (.evaluated (.ok (.list #[a])))) :
    (elemAt (operations prim (depth+1)) p #[a] 0).run.run s =
      pure (.ok (.list #[a]), s.hit) :=
  force_cached (operations prim depth) p a s _ ready

def visits : View → Nat → Nat
  | .function, n => n
  | _, _ => 0

def after (v : View) (n : Nat) (s : Machine) : Machine :=
  {s with stats := {s.stats with hits := s.stats.hits + n
                                 expressions := s.stats.expressions + visits v n
                                 applications := s.stats.applications + visits v n}}

private theorem list_succ (n : Nat) (s : Machine) :
    after .list (n+1) s = after .list n s.hit := by
  simp [after, visits, Machine.hit, Nat.add_assoc, Nat.add_comm 1]

private theorem fn_succ (n : Nat) (s : Machine) :
    after .function (n+1) s = after .function n (advance (Lexical.call s) 1).hit := by
  simp [after, visits, Machine.hit, advance, Lexical.call, Nat.add_assoc, Nat.add_comm 1]

private theorem inspect_view (prim : Primitives) (depth : Nat) (p : Pos) (arg : Addr)
    (outer : Env) (c : Code) (a : Addr) {v result : View} {n : Nat}
    (obs : Observe v n result) (s t : Machine) (input : EvalM Value)
    (name : c.name ≠ "__curPos") (distinct : c.name ≠ c.formal) (direct : t.redirects.isEmpty)
    (steps : t.stats.expressions + visits v n ≤ t.config.maxSteps)
    (ready : t.heap[a]? = some (.evaluated (c.view outer a v)))
    (initial : input.run.run s = pure (c.view outer a v, t)) :
    (inspect (operations prim (depth+3)) p arg n input).run.run s =
      pure (c.view outer a result, after v n t) := by
  induction obs generalizing input s t with
  | stop v =>
    cases v <;> exact initial
  | @head n v _ ih =>
    have begin : input.run.run s = pure (.ok (.list #[a]), t) := initial
    rw [inspect, bind_ok begin, list_succ]
    exact ih t t.hit _ direct steps ready (head_self prim (depth+2) p a t ready)
  | @call n v _ ih =>
    have begin : input.run.run s = pure (.ok (c.closure outer a), t) := initial
    rw [inspect, bind_ok begin, fn_succ]
    simp only [visits] at steps
    have step := apply_self prim depth p arg outer c a t name distinct direct (by omega) ready
    exact ih t _ _ direct (by simp only [visits, Machine.hit, advance, Lexical.call]; omega) ready step

def Code.settled (c : Code) (outer : Env) (s : Machine) : Machine :=
  c.image outer (advance s 2) {cached := true, starts := 1, visits := 1}

/-- Given a finite mathematical observation, the corresponding actual
    let-expression and observation actions return that view with exact
    counters. The only fresh cell is shared by all observations. -/
theorem finite (prim : Primitives) (depth : Nat) (p q : Pos) (arg : Addr)
    (outer : Env) (c : Code) (s : Machine) {n : Nat} {result : View}
    (obs : Observe (meaning c.kind) n result)
    (space : s.heap.size < s.config.maxCells)
    (steps : s.stats.expressions + 3 + visits (meaning c.kind) n ≤ s.config.maxSteps)
    (name : c.name ≠ "__curPos") (use : c.selected ≠ "__curPos")
    (distinct : c.name ≠ c.formal) (direct : s.redirects.isEmpty) :
    let input := (operations prim (depth+5)).eval outer (c.term p (.loc q (.var c.selected)))
    let final := after (meaning c.kind) n (c.settled outer s)
    (inspect (operations prim (depth+3)) q arg n input).run.run s =
      pure (c.view outer s.heap.size result, final) ∧ Protects s final := by
  obtain ⟨initial, legal⟩ := term prim (depth+3) p q outer c s space (by omega) name use direct
  have enough : room (advance s 2) = true := by
    unfold room
    exact decide_eq_true (by simp only [advance]; omega)
  have event : request c.kind false (room (advance s 2)) (depth+3) =
      (.answer (meaning c.kind), .settle) := by simp [request, enough]
  rw [event] at initial legal
  refine ⟨?_, .mk legal.legal legal.live⟩
  apply inspect_view prim depth q arg outer c s.heap.size obs s (c.settled outer s) _
    name distinct direct _ Array.getElem?_push_size initial
  exact steps

end NixLean.Recursive
