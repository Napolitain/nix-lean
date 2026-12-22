import NixLean.Semantics.Recursive
import NixLean.Proofs.Lexical

/-! Reservation and installation of a recursive name and an optional alias by the actual binder. -/
namespace NixLean.Recursive
open NixLean.Runtime NixLean.Interpreter

structure Code where
  name : String
  formal : String
  kind : Producer
  site : Pos := {}
  use : Pos := {}
  extra : Option (String × Pos) := none

def Code.body (c : Code) := Expr.loc c.use (.var c.name)

def Code.rhs (c : Code) : Expr :=
  match c.kind with
  | .self => c.body
  | .singleton => .loc c.site (.list [c.body])
  | .constant => .loc c.site (.lambda (.simple c.formal) c.body)

def Code.single (c : Code) : List (Binding Expr) := [.assign (.named c.name) c.rhs]

/-- The order is the order of the already parsed group. A later direct
    alias may see an earlier reservation, even before installation. -/
def Code.pair (c : Code) (y : String) (q : Pos) : List (Binding Expr) :=
  [.assign (.named c.name) c.rhs, .assign (.named y) (.loc q (.var c.name))]

def Code.group (c : Code) : List (Binding Expr) :=
  match c.extra with
  | none => c.single
  | some (y, q) => c.pair y q

def Code.first (c : Code) (a : Addr) := ({} : Attrs).insert c.name a

def Code.frame (c : Code) (a : Addr) :=
  match c.extra with
  | none => c.first a
  | some (y, _) => (c.first a).insert y a

def Code.scope (c : Code) (outer : Env) (a : Addr) := outer.extend (c.frame a)

def Code.inScope (c : Code) (env : Env) : Work :=
  match c.kind with
  | .constant => .namedLambda env c.rhs c.name
  | _ => .expr env c.rhs

def Code.job (c : Code) (outer : Env) (a : Addr) := c.inScope (c.scope outer a)

def Code.install (c : Code) (outer : Env) (s : Machine) : Machine :=
  {s with heap := s.heap.push (.suspended (c.job outer s.heap.size))}

theorem replace_last (h : Array Cell) (v v' : Cell) :
    Heap.write (h.push v) h.size v' = h.push v' := by
  simp [Heap.write, Array.setIfInBounds, Array.set_push]

private theorem reserve (s : Machine) (p : Pos) (space : s.heap.size < s.config.maxCells) :
    (alloc .reserved p).run.run s = pure (.ok s.heap.size, {s with heap := s.heap.push .reserved}) := by
  have g : (get : EvalM Machine).run.run s = pure (.ok s, s) := rfl
  rw [alloc, bind_ok g, bind_ok (show (pure s.heap.size : EvalM Addr).run.run s =
    pure (.ok s.heap.size, s) from rfl), bind_ok g, ite_eq_right (Nat.not_le.mpr space)]
  rfl

private theorem leftId {α β} (x : α) (f : α → EvalM β) :
    (pure x >>= f) = f x := rfl

-- A transparent specialization of the private alias check. The binder proof
-- verifies the reduction by definitional equality before applying fresh.
private def probe (e : Expr) (outer : Env) (names : List String) (frame : Attrs) : Option Addr :=
  match e.unloc with
  | .var "__curPos" => none
  | .var n => if (Bound.of names).contains n then frame.get? n else outer.lookup n
  | _ => none

private theorem fresh (c : Code) (outer : Env) (rest : List String) :
    probe c.rhs outer (c.name :: rest) {} = none := by
  unfold probe
  cases h : c.kind <;> simp only [Code.rhs, h, Code.body, Expr.unloc]
  split <;> simp_all [Bound.contains_of]

private theorem assoc {α β γ} (x : EvalM α) (f : α → EvalM β) (g : β → EvalM γ) :
    ((x >>= f) >>= g) = (x >>= fun y => f y >>= g) := by
  letI : LawfulMonad EvalM := EvalState.laws
  exact bind_assoc _ _ _

/-- The declarations in this fragment always allocate a fresh recursive
    scope. Even `x = x` must ignore a same-named binding in the caller. -/
theorem single_binder (ops : Ops) (p : Pos) (outer : Env) (c : Code) :
    bindings ops p outer true c.single none = (do
      let a ← alloc .reserved p
      bindCell a (.suspended (c.inScope (outer.extend (c.first a))))
      pure (c.first a, {})) := by
  simp only [bindings, Code.single, List.forIn_cons, List.forIn_nil, leftId, List.flatMap_cons,
    bindingNames, List.flatMap_nil, List.append_nil, Option.isSome_none, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  conv =>
    lhs
    arg 1
    arg 1
    arg @2
    change probe c.rhs outer [c.name] {}
    rw [fresh]
  simp only [assoc, leftId, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  apply congrArg (Bind.bind (alloc .reserved p))
  funext a
  rcases c with ⟨name, formal, kind, site, use, extra⟩
  cases kind <;> rfl

private theorem alias_found (c : Code) (outer : Env) (y : String) (q : Pos) (a : Addr)
    (name : c.name ≠ "__curPos") :
    probe (.loc q (.var c.name)) outer [c.name, y] (c.first a) = some a := by
  simp only [probe, Expr.unloc]
  split <;> simp_all [Code.first, Bound.contains_of]

theorem pair_binder (ops : Ops) (p q : Pos) (outer : Env) (c : Code) (y : String)
    (name : c.name ≠ "__curPos") :
    bindings ops p outer true (c.pair y q) none = (do
      let a ← alloc .reserved p
      let b ← resolveSlot a
      let frame := (c.first a).insert y b
      bindCell a (.suspended (c.inScope (outer.extend frame)))
      pure (frame, {})) := by
  simp only [bindings, Code.pair, List.forIn_cons, List.forIn_nil, leftId, List.flatMap_cons,
    bindingNames, List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append,
    Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  conv =>
    lhs
    arg 1
    arg 1
    arg @2
    change probe c.rhs outer [c.name, y] {}
    rw [fresh]
  simp only [assoc, leftId, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  apply congrArg (Bind.bind (alloc .reserved p))
  funext a
  conv =>
    lhs
    arg 1
    arg @2
    change probe (.loc q (.var c.name)) outer [c.name, y] (c.first a)
    rw [alias_found c outer y q a name]
  simp only [assoc, leftId]
  apply congrArg (Bind.bind (resolveSlot a))
  funext b
  rcases c with ⟨name, formal, kind, site, use, extra⟩
  cases kind <;> rfl

private theorem resolve (s : Machine) (a : Addr) (direct : s.redirects.isEmpty) :
    (resolveSlot a).run.run s = pure (.ok a, s) := by
  have g : (get : EvalM Machine).run.run s = pure (.ok s, s) := rfl
  rw [resolveSlot, bind_ok g, ite_eq_left direct]
  rfl

private theorem bind_cell (a : Addr) (c : Cell) (s : Machine) (plain : s.config.maxCells ≠ 0) :
    (bindCell a c).run.run s = pure (.ok (), {s with heap := Heap.write s.heap a c}) := by
  show (pure (Except.ok (), if s.config.maxCells = 0 then s.install a c
    else {s with heap := Heap.write s.heap a c}) : IO (Except Diagnostic Unit × Machine)) = _
  rw [ite_eq_right plain]

theorem install (ops : Ops) (p : Pos) (outer : Env) (c : Code) (s : Machine)
    (space : s.heap.size < s.config.maxCells) (name : c.name ≠ "__curPos")
    (direct : s.redirects.isEmpty) :
    (bindings ops p outer true c.group none).run.run s =
      pure (.ok (c.frame s.heap.size, {}), c.install outer s) := by
  rw [Code.install, ← replace_last s.heap .reserved (.suspended (c.job outer s.heap.size))]
  have plain : s.config.maxCells ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt space)
  cases extra : c.extra with
  | none =>
    simp only [Code.group, extra, single_binder, bind_ok (reserve s p space),
      bind_ok (bind_cell _ _ {s with heap := s.heap.push .reserved} plain), Code.job,
      Code.scope, Code.frame]
    rfl
  | some pair =>
    obtain ⟨y, q⟩ := pair
    have lookup := resolve {s with heap := s.heap.push .reserved} s.heap.size direct
    simp only [Code.group, extra, pair_binder _ _ _ _ _ _ name, bind_ok (reserve s p space),
      bind_ok lookup, bind_ok (bind_cell _ _ {s with heap := s.heap.push .reserved} plain),
      Code.job, Code.scope, Code.frame]
    rfl

theorem install_full (ops : Ops) (p : Pos) (outer : Env) (c : Code) (s : Machine)
    (full : s.config.maxCells ≤ s.heap.size) (ordinary : s.config.recordCells = 0) (name : c.name ≠ "__curPos") :
    (bindings ops p outer true c.group none).run.run s =
      pure (.error ⟨"resource", "heap cell limit exceeded", p⟩, s) := by
  have g : (get : EvalM Machine).run.run s = pure (.ok s, s) := rfl
  have fail : (alloc .reserved p).run.run s =
      pure (.error ⟨"resource", "heap cell limit exceeded", p⟩, s) := by
    rw [alloc, bind_ok g, bind_ok (show (pure s.heap.size : EvalM Addr).run.run s =
      pure (.ok s.heap.size, s) from rfl), bind_ok g, ite_eq_left full, allocFull, bind_ok g,
      bind_ok g, ite_eq_left (show s.heap.size ≥ s.config.recordCells by omega)]
    rfl
  cases extra : c.extra with
  | none => rw [Code.group, extra, single_binder, bind_error fail]
  | some pair =>
    obtain ⟨y, q⟩ := pair
    simp only [Code.group, extra, pair_binder _ _ _ _ _ _ name, bind_error fail]

theorem install_history (outer : Env) (c : Code) (s : Machine) :
    Cell.History s.heap (c.install outer s).heap := by
  unfold Code.install
  dsimp only
  rw [← replace_last s.heap .reserved (.suspended _)]
  exact .update (.alloc (.refl _) _) Array.getElem?_push_size (.install _)

def Code.term (c : Code) (p : Pos) (body : Expr) := Expr.loc p (.letIn c.group body)

/-- No budget or purity requirement on the body. The recursive slot is
    installed, then control continues with the extended environment. -/
theorem enter (ops : Ops) (p : Pos) (outer : Env) (c : Code) (s : Machine) (body : Expr)
    (space : s.heap.size < s.config.maxCells) (room : s.stats.expressions < s.config.maxSteps)
    (name : c.name ≠ "__curPos") (direct : s.redirects.isEmpty) :
    (eval ops outer (c.term p body)).run.run s =
      (ops.eval (c.scope outer s.heap.size) body).run.run (c.install outer (advance s 1)) := by
  refine (Lexical.enter p room (do
    ops.eval (outer.extend (← bindings ops p outer true c.group none).1) body)).trans ?_
  rw [bind_ok (install ops p outer c (advance s 1) space name direct)]
  rfl

/-- Ignoring even an unproductive definition leaves its suspended code
    and lexical environment untouched. -/
theorem unused (prim : Primitives) (depth : Nat) (p q : Pos) (outer : Env) (c : Code) (s : Machine)
    (n : Int64) (space : s.heap.size < s.config.maxCells)
    (room : s.stats.expressions + 2 ≤ s.config.maxSteps) (name : c.name ≠ "__curPos")
    (direct : s.redirects.isEmpty) :
    ((operations prim (depth+2)).eval outer (c.term p (.loc q (.int n.toInt)))).run.run s =
      pure (.ok (.int n.toInt), c.install outer (advance s 2)) ∧
    Cell.History s.heap (c.install outer (advance s 2)).heap := by
  refine ⟨?_, install_history outer c s⟩
  refine (enter (operations prim (depth+1)) p outer c s _ space (by omega) name direct).trans ?_
  exact eval_int (operations prim depth) (c.scope outer s.heap.size) q n
    (s := c.install outer (advance s 1)) (by simp only [Code.install, advance]; omega)

theorem first_addr (c : Code) (a : Addr) : (c.frame a).get? c.name = some a := by
  rw [Code.frame]
  split
  · simp [Code.first]
  · rw [Std.TreeMap.get?_eq_getElem?, Std.TreeMap.getElem?_insert]
    split <;> simp [Code.first]

theorem bound (c : Code) (outer : Env) (a : Addr) :
    (c.scope outer a).lookup c.name = some a := by
  simp only [Code.scope, Env.lookup, Env.extend, Frames.lookup, first_addr]

/-- Delaying a reference to the recursive name reuses exactly its address. -/
theorem alias (c : Code) (outer : Env) (a : Addr) (s : Machine)
    (name : c.name ≠ "__curPos") (direct : s.redirects.isEmpty) :
    (delay (c.scope outer a) c.body).run.run s = pure (.ok a, s) := by
  rw [Code.body, Lexical.delay_alias _ _ _ _ name (bound c outer a)]
  simp [Lexical.target, direct]

/-- Read the alias if one was supplied. The closure and the suspended
    right side always refer to the original name. -/
def Code.selected (c : Code) := (c.extra.map Prod.fst).getD c.name

theorem selected_addr (c : Code) (a : Addr) : (c.frame a).get? c.selected = some a := by
  cases h : c.extra with
  | none => rw [Code.selected, h]; exact first_addr c a
  | some pair =>
    obtain ⟨y, q⟩ := pair
    simp [Code.frame, Code.selected, h]

theorem selected (c : Code) (outer : Env) (a : Addr) :
    (c.scope outer a).lookup c.selected = some a := by
  simp only [Code.scope, Env.lookup, Env.extend, Frames.lookup, selected_addr]

end NixLean.Recursive
