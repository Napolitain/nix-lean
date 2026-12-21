import NixLean.Proofs.Interpreter
import NixLean.Proofs.Force

/-! Lexical scope in the executable evaluator and the scalar slot machine. -/
namespace NixLean.Lexical
open NixLean.Runtime
open NixLean.Interpreter

def bind (captured : Env) (x : String) (slot : Addr) (direct : Bool := true) : Env :=
  captured.extendParam x slot direct

/-- A new simple formal shadows its own name only. -/
theorem nearest (env : Env) (x y : String) (a : Addr) (direct : Bool := true) :
    (bind env x a direct).lookup y = if y = x then some a else env.lookup y := by
  by_cases h : y = x
  · subst y
    cases direct <;> simp [bind, Env.extendParam, Env.extend, Env.lookup, Frames.lookup]
  · cases direct <;>
      simp [bind, Env.extendParam, Env.extend, Env.lookup, Frames.lookup, h, Ne.symm h]

def call (s : Machine) : Machine :=
  {s with stats := {s.stats with applications := s.stats.applications + 1}}

/-- Source metadata only propagates through a directly nested lambda.
    The closure still enters the body in its captured lexical environment. -/
theorem apply_labeled (prim : Primitives) (depth : Nat) (p : Pos) (x : String)
    (body : Expr) (captured : Env) (arg : Addr) (s : Machine) (site : Pos) (label : Option String) :
    ((operations prim (depth+1)).apply p (.closure (.simple x) body captured site label) arg).run.run s =
      (evalNamed (operations prim depth) (bind captured x arg s.config.directFrames) body label).run.run
        (call s) := by
  rfl

/-- Unfolding the actual recursive apply operation exposes the captured
    environment. No forcing or heap mutation occurs before body entry. -/
theorem apply_simple (prim : Primitives) (depth : Nat) (p : Pos) (x : String)
    (body : Expr) (captured : Env) (arg : Addr) (s : Machine) (site : Pos := {}) :
    ((operations prim (depth+1)).apply p (.closure (.simple x) body captured site) arg).run.run s =
      ((operations prim depth).eval (bind captured x arg s.config.directFrames) body).run.run
        (call s) := by
  rfl

theorem enter (p : Pos) {s : Machine} (room : s.stats.expressions < s.config.maxSteps)
    (body : EvalM Value) :
    (do if (← get).stats.expressions ≥ (← get).config.maxSteps then
          failAt p "resource" "expression step limit exceeded"
        bump fun t => { t with expressions := t.expressions + 1 }
        body : EvalM Value).run.run s = body.run.run (advance s 1) := by
  have g : (get : EvalM Machine).run.run s = pure (.ok s, s) := rfl
  rw [bind_ok g, bind_ok g, ite_eq_right (Nat.not_le.mpr room)]
  rfl

/-- Resolve the one explicit indirection used by recursive overrides. -/
def target (s : Machine) (a : Addr) : Addr :=
  if s.redirects.isEmpty then a else s.redirects.getD a a

private theorem slot (s : Machine) (a : Addr) :
    (resolveSlot a).run.run s = pure (.ok (target s a), s) := by
  have g : (get : EvalM Machine).run.run s = pure (.ok s, s) := rfl
  rw [resolveSlot, bind_ok g]
  cases h : s.redirects.isEmpty <;> simp only [target, h, Bool.false_eq_true, ↓reduceIte] <;> rfl

/-- Passing an existing lexical variable preserves its address, including
    for non-scalar values whose identity affects subsequent observations. -/
theorem delay_alias (env : Env) (p : Pos) (x : String) (s : Machine) {a : Addr}
    (ordinary : x ≠ "__curPos") (found : env.lookup x = some a) :
    (delay env (.loc p (.var x))).run.run s = pure (.ok (target s a), s) := by
  simp only [delay, Expr.unloc, bne_iff_ne, found]
  rw [ite_eq_left ordinary]
  exact slot s a

theorem lexical_read (ops : Ops) (env : Env) (p : Pos) (x : String) {s : Machine} {a : Addr}
    (ordinary : x ≠ "__curPos") (found : env.lookup x = some a)
    (room : s.stats.expressions < s.config.maxSteps) :
    (eval ops env (.loc p (.var x))).run.run s =
      (ops.force p (target s a)).run.run (advance s 1) := by
  refine (enter p room (lookup ops p env x)).trans ?_
  simp only [lookup, beq_iff_eq, ordinary, ↓reduceIte, found]
  rw [bind_ok (slot (advance s 1) a)]
  rfl

/-- This holds even for a suspended, failing or recursively demanded cell. -/
theorem projection (prim : Primitives) (depth : Nat) (p q : Pos) (x y : String)
    (captured : Env) (arg : Addr) {s : Machine} {a : Addr}
    (ordinary : y ≠ "__curPos")
    (found : (if y = x then some arg else captured.lookup y) = some a)
    (room : s.stats.expressions < s.config.maxSteps) :
    ((operations prim (depth+2)).apply p
      (.closure (.simple x) (.loc q (.var y)) captured) arg).run.run s =
    ((operations prim depth).force q (target s a)).run.run (advance (call s) 1) := by
  rw [apply_simple]
  exact lexical_read (operations prim depth) (bind captured x arg s.config.directFrames) q y
    (s := call s) ordinary ((nearest captured x y arg s.config.directFrames).trans found) room

theorem projection_cached (prim : Primitives) (depth : Nat) (p q : Pos) (x y : String)
    (captured : Env) (arg : Addr) {s : Machine} {a : Addr} {r : Except Diagnostic Value}
    (ordinary : y ≠ "__curPos")
    (found : (if y = x then some arg else captured.lookup y) = some a)
    (ready : s.heap[target s a]? = some (.evaluated r))
    (room : s.stats.expressions < s.config.maxSteps) :
    ((operations prim (depth+3)).apply p
      (.closure (.simple x) (.loc q (.var y)) captured) arg).run.run s =
    pure (r, (advance (call s) 1).hit) := by
  rw [projection prim _ _ _ _ _ _ _ ordinary found room]
  exact force_cached (operations prim depth) q (target s a) (advance (call s) 1) r ready

/-- A structural check independent of the slot contents. Name resolution
    must select the nearest index even when different slots have equal values. -/
theorem resolve_nearest (x : String) (inner outer : List String) (fresh : x ∉ inner) :
    Compiler.resolve x (inner ++ x :: outer) = some outer.length := by
  induction inner with
  | nil => simp [Compiler.resolve]
  | cons y ys ih =>
    simp only [List.mem_cons, not_or] at fresh
    simp [Compiler.resolve, fresh.1, ih fresh.2]

theorem resolve_absent (x : String) (scope : List String) :
    Compiler.resolve x scope = none ↔ x ∉ scope := by
  induction scope with
  | nil => simp [Compiler.resolve]
  | cons y ys ih =>
    by_cases h : x = y <;> simp [Compiler.resolve, h, ih]

abbrev Bindings := List (String × Addr)

def frames (base : Env) : Bindings → Env
  | [] => base
  | (x, a) :: rest => bind (frames base rest) x a

def inputs (read : Addr → Core.Outcome) (bs : Bindings) : Core.Env :=
  bs.map fun (name, a) => (name, fun _ => read a)

private theorem lookup_pair (x : String) (bs : Bindings) (base : Env) (read : Addr → Core.Outcome)
    {a : Addr} (found : bs.lookup x = some a) :
    (frames base bs).lookup x = some a ∧
    (inputs read bs).lookup x = some (fun _ => read a) := by
  induction bs with
  | nil => contradiction
  | cons pair bs ih =>
    obtain ⟨y, b⟩ := pair
    rw [frames, nearest]
    change _ ∧ ((y, fun _ => read b) :: inputs read bs).lookup x = _
    by_cases h : x = y
    · subst y
      simp at found
      simp [found]
    · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h] at found
      simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr h, h] using ih found

def load (q : Pos) (x : String) (bs : Bindings) (read : Addr → Core.Outcome) : Core.Outcome :=
  VM.finish (VM.run (Compiler.emit (.var q x) (bs.map Prod.fst) .halt)
    (Compiler.encode (inputs read bs)) [])

/-- Compare an applied closure reading a local name with the compiled
    variable in the corresponding lexical environment. Only the selected
    slot needs to be a cached scalar outcome. No condition is imposed on
    hidden frames or unrelated values, even in the presence of shadowing. -/
theorem projection_vm (prim : Primitives) (depth : Nat) (p q : Pos) (x y : String)
    (base : Env) (bs : Bindings) (arg : Addr) (read : Addr → Core.Outcome)
    {s : Machine} {a : Addr} (ordinary : y ≠ "__curPos")
    (found : ((x, arg) :: bs).lookup y = some a)
    (ready : s.heap[target s a]? = some (.evaluated (observe (read a))))
    (room : s.stats.expressions < s.config.maxSteps) :
    ((operations prim (depth+3)).apply p
      (.closure (.simple x) (.loc q (.var y)) (frames base bs)) arg).run.run s =
    pure (observe (load q y ((x, arg) :: bs) read), (advance (call s) 1).hit) := by
  obtain ⟨runtime, core⟩ := lookup_pair y _ base read found
  rw [frames, nearest] at runtime
  have names : (inputs read ((x, arg) :: bs)).map Prod.fst =
      ((x, arg) :: bs).map Prod.fst := by simp [inputs, Function.comp_def]
  rw [projection_cached prim _ _ _ _ _ _ _ ordinary runtime ready room, load, ← names,
    Compiler.emit_correct, Core.eval, Core.lookup, core]
  cases read a <;> rfl

end NixLean.Lexical
