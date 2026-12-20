import NixLean.Proofs.Lexical

/-! Named attribute paths in the executable evaluator. -/
namespace NixLean.Selection
open NixLean.Runtime NixLean.Interpreter

-- EvalM has no bundled LawfulMonad instance. Derive only the laws used
-- below, by considering all outcomes of an arbitrary input state and token.
private theorem leftId {α β} (x : α) (f : α → EvalM β) :
    (pure x >>= f) = f x := rfl

private theorem assoc {α β γ} (x : EvalM α) (f : α → EvalM β) (g : β → EvalM γ) :
    ((x >>= f) >>= g) = (x >>= fun y => f y >>= g) := by
  apply ExceptT.ext
  apply StateT.ext
  intro s
  simp only [ExceptT.run_bind, StateT.run_bind]
  funext w
  change EST.bind (EST.bind (x.run.run s) _) _ w = EST.bind (x.run.run s) _ w
  unfold EST.bind
  cases x.run.run s w with
  | error => rfl
  | ok y => obtain ⟨r, s'⟩ := y; cases r <;> rfl

private theorem mapBind {α β} (x : EvalM α) (f : α → β) :
    f <$> x = (x >>= fun y => pure (f y)) := rfl

private theorem rightId {α} (x : EvalM α) : (x >>= pure) = x := by
  apply ExceptT.ext
  apply StateT.ext
  intro s
  simp only [ExceptT.run_bind, StateT.run_bind]
  funext w
  change EST.bind (x.run.run s) _ w = _
  unfold EST.bind
  cases x.run.run s w with
  | error => rfl
  | ok y => obtain ⟨r, s'⟩ := y; cases r <;> rfl

/-- Only a structural miss can take the fallback. -/
def absent (ops : Ops) (env : Env) (alt : Option Expr) (test : Bool) (d : Diagnostic) :
    EvalM Value :=
  if test then pure (.bool false)
  else match alt with
    | some e => ops.eval env e
    | none => throw d

def field (ops : Ops) (p : Pos) (env : Env) (alt : Option Expr) (test : Bool)
    (key : String) (next : Addr → EvalM Value) (v : Value) : EvalM Value :=
  match v with
  | .attrs m _ _ =>
    match m[key]? with
    | some a => next a
    | none => absent ops env alt test ⟨"missing", s!"attribute '{key}' missing", p⟩
  | _ => absent ops env alt test ⟨"type", s!"expected set, found {v.kind}", p⟩

/-- A path consumes one deferred action for each intermediate value. A
    terminal existence check discards the last action without running it. -/
def walk (ops : Ops) (p : Pos) (env : Env) (alt : Option Expr) (test : Bool) :
    List String → EvalM Value → EvalM Value
  | [], action => if test then pure (.bool true) else action
  | key :: rest, action =>
    action >>= field ops p env alt test key (fun a => walk ops p env alt test rest (ops.force p a))

private abbrev Cursor := Option Value × Option Addr

private def read (ops : Ops) (p : Pos) (initial : Value) : Option Addr → EvalM Value
  | none => pure initial
  | some a => ops.force p a

-- Lean translates the early returns of the for-loop into a cursor whose
-- first component stores a returned value. A continuing iteration has
-- no result yet. Its second component is the address awaiting demand.
private theorem loop (ops : Ops) (p : Pos) (env : Env) (alt : Option Expr) (test : Bool)
    (initial : Value) (names : List String) (ptr : Option Addr)
    (step : Key Expr → Cursor → EvalM (ForInStep Cursor)) (finish : Cursor → EvalM Value)
    (last : ∀ a, finish (none, a) = walk ops p env alt test [] (read ops p initial a))
    (one : ∀ key a (k : Cursor → EvalM Value),
      (step (.named key) (none, a) >>= fun
        | .yield state => k state
        | .done state => finish state) =
      (read ops p initial a >>= field ops p env alt test key (fun i => k (none, some i)))) :
    (forIn (names.map Key.named) (none, ptr) step >>= finish) =
      walk ops p env alt test names (read ops p initial ptr) := by
  induction names generalizing ptr with
  | nil => simp only [List.map_nil, List.forIn_nil, leftId, last]
  | cons key names ih =>
    rw [List.map_cons, List.forIn_cons, assoc, walk]
    refine Eq.trans ?_ ((one key ptr (fun s => forIn (names.map Key.named) s step >>= finish)).trans ?_)
    · apply congrArg (Bind.bind (step (.named key) (none, ptr)))
      funext s
      cases s <;> rfl
    · simp only [ih, read]

/-- Equality of entire monadic actions, including any effects of evaluating
    the base, forcing a child or executing a default. -/
theorem named (ops : Ops) (p : Pos) (env : Env) (base : Expr) (names : List String)
    (alt : Option Expr) (test : Bool) :
    select ops p env base (names.map Key.named) alt test =
      (ops.eval env base >>= fun initial => walk ops p env alt test names (pure initial)) := by
  rw [select]
  apply congrArg (Bind.bind (ops.eval env base))
  funext initial
  refine loop ops p env alt test initial names none _ _ ?_ ?_
  · intro a
    cases a <;> cases test <;> rfl
  · intro key a k
    cases a <;> cases test
    all_goals simp only [read, Option.mapM, ↓reduceIte, Bool.false_eq_true, mapBind, assoc, leftId]
    -- For static names, key evaluation is pure. This permits exactly the
    -- same force in either mode, even though its position in the loop differs.
    case' some.true a =>
      apply congrArg (Bind.bind (ops.force p a))
      funext value
    all_goals
      conv =>
        lhs
        arg 1
        change (pure key : EvalM String)
      rw [leftId]
    case' some.false a =>
      apply congrArg (Bind.bind (ops.force p a))
      funext value
    all_goals first | cases value | cases initial
    all_goals try (rename_i m _ _; cases h : m[key]?)
    all_goals cases alt <;>
      simp only [field, absent, Std.TreeMap.get?_eq_getElem?, ↓reduceIte, Bool.false_eq_true,
        leftId, assoc, rightId]
    all_goals try simp only [h, leftId, assoc, rightId]
    all_goals rfl

/-- Both surface operations spend one expression step before evaluating
    the base. Existence tests have no fallback in the surface syntax. -/
theorem eval_path (ops : Ops) (p : Pos) (env : Env) (base : Expr) (names : List String)
    (alt : Option Expr) (test : Bool) {s : Machine}
    (room : s.stats.expressions < s.config.maxSteps) :
    let keys := names.map (Key.named (α := Expr))
    let expr := if test then Expr.hasAttr base keys else Expr.select base keys alt
    (eval ops env (.loc p expr)).run.run s =
      (ops.eval env base >>= fun v =>
        walk ops p env (if test then none else alt) test names (pure v)).run.run (advance s 1) := by
  cases test
  · refine (Lexical.enter p room (select ops p env base (names.map Key.named) alt false)).trans ?_
    rw [named]
    rfl
  · refine (Lexical.enter p room (select ops p env base (names.map Key.named) none true)).trans ?_
    rw [named]
    rfl

/-- Presence chooses the existing address even if forcing it will fail.
    Testing the last key leaves the entire post-base state intact. -/
theorem present (ops : Ops) (p : Pos) (env : Env) (base : Expr) (key : String)
    (alt : Option Expr) (test : Bool) {s t : Machine} {m : Attrs} {sites : Positions}
    {stamp : Nat} {a : Addr}
    (root : (ops.eval env base).run.run s = pure (.ok (.attrs m sites stamp), t))
    (found : m[key]? = some a) :
    (select ops p env base [.named key] alt test).run.run s =
      if test then pure (.ok (.bool true), t) else (ops.force p a).run.run t := by
  erw [named ops p env base [key], bind_ok root]
  simp only [walk, leftId, field, found]
  cases test <;> rfl

/-- A structural miss discards the suffix and takes the default in the
    original lexical environment, or returns false in test mode. -/
theorem missing (ops : Ops) (p : Pos) (env : Env) (base : Expr) (key : String)
    (rest : List String) (alt : Option Expr) (test : Bool)
    {s t : Machine} {m : Attrs} {sites : Positions} {stamp : Nat}
    (root : (ops.eval env base).run.run s = pure (.ok (.attrs m sites stamp), t))
    (miss : m[key]? = none) :
    (select ops p env base (.named key :: rest.map Key.named) alt test).run.run s =
      (absent ops env alt test ⟨"missing", s!"attribute '{key}' missing", p⟩).run.run t := by
  erw [named ops p env base (key :: rest), bind_ok root]
  simp only [walk, leftId, field, miss]

/-- Every nonfinal component needs its value even for an existence check.
    A failure here bypasses the default and preserves the exact diagnostic. -/
theorem intermediate_error (ops : Ops) (p : Pos) (env : Env) (base : Expr)
    (key next : String) (rest : List String) (alt : Option Expr) (test : Bool)
    {s t u : Machine} {m : Attrs} {sites : Positions} {stamp : Nat} {a : Addr} {d : Diagnostic}
    (root : (ops.eval env base).run.run s = pure (.ok (.attrs m sites stamp), t))
    (found : m[key]? = some a)
    (failed : (ops.force p a).run.run t = pure (.error d, u)) :
    (select ops p env base ((key :: next :: rest).map Key.named) alt test).run.run s =
      pure (.error d, u) := by
  rw [named, bind_ok root]
  simp only [walk, leftId, field, found]
  exact bind_error failed _

/-- Pointwise right bias for the actual runtime's shallow merge. -/
theorem update_lookup (x y : Attrs) (key : String) :
    (updateAttrs x y)[key]? = y[key]?.or x[key]? :=
  Std.TreeMap.getElem?_union

/-- Even a left operand that would itself fail cannot mask a right error. -/
theorem merge_error (ops : Ops) (p : Pos) (env : Env) (a b : Expr) {s t : Machine}
    {d : Diagnostic} (right : (ops.eval env b).run.run s = pure (.error d, t)) :
    (binary ops p env .update a b).run.run s = pure (.error d, t) := by
  rw [binary, bind_error right]

/-- Nonempty operands allocate one fresh attributes identity. Either empty
    operand allows reusing the other table without changing any state. -/
def afterMerge (s : Machine) (x y : Attrs) : Machine :=
  if x.isEmpty || y.isEmpty then s else {s with nextAttrs := s.nextAttrs + 1}

theorem merge (ops : Ops) (p : Pos) (env : Env) (a b : Expr) {s t u : Machine}
    {x y : Attrs} {sx sy : Positions} {ix iy : Nat}
    (right : (ops.eval env b).run.run s = pure (.ok (.attrs y sy iy), t))
    (left : (ops.eval env a).run.run t = pure (.ok (.attrs x sx ix), u)) :
    ∃ (m : Attrs) (sites : Positions) (stamp : Nat),
      (binary ops p env .update a b).run.run s =
        pure (.ok (.attrs m sites stamp), afterMerge u x y) ∧
      ∀ key : String, m[key]? = y[key]?.or x[key]? := by
  rw [binary, bind_ok right]
  simp only [fieldsWithSites, leftId, bind_ok left]
  by_cases hx : x.isEmpty = true
  · refine ⟨y, sy, iy, ?_, ?_⟩
    · simp only [hx, ↓reduceIte, afterMerge, Bool.true_or]
      rfl
    · intro key
      rw [Std.TreeMap.getElem?_of_isEmpty hx, Option.or_none]
  by_cases hy : y.isEmpty = true
  · refine ⟨x, sx, ix, ?_, ?_⟩
    · simp only [hx, hy, ↓reduceIte, afterMerge, Bool.or_true]
      rfl
    · intro key
      rw [Std.TreeMap.getElem?_of_isEmpty hy, Option.none_or]
  refine ⟨updateAttrs x y, updateSites sx y sy, u.nextAttrs, ?_, update_lookup x y⟩
  simp only [hx, hy, newAttrs, updateAttrs, Std.TreeMap.isEmpty_union,
    Bool.and_eq_true, Bool.or_eq_true, or_self, afterMerge]
  rfl

/-- An overridden name cannot inherit the old file position, including
    when the new binding has no source position of its own. -/
theorem site_override (x y : Positions) (fields : Attrs) (key : String) {a : Addr}
    (found : fields[key]? = some a) :
    (updateSites x fields y)[key]? = y[key]? := by
  unfold updateSites
  split
  · rfl
  · rw [Std.TreeMap.getElem?_union, Std.TreeMap.getElem?_filter']
    simp [Std.TreeMap.contains_eq_isSome_getElem?, found]

/-- Selection on an actual update expression, including either empty map.
    The two operand actions run right to left. The chosen address is the
    start of the remaining path, with no demand on a shadowed binding. -/
theorem merged_selection (prim : Primitives) (depth : Nat) (p q : Pos) (env : Env)
    (a b : Expr) (key : String) (rest : List String) (alt : Option Expr) (test : Bool)
    {s t u : Machine} {x y : Attrs} {sx sy : Positions} {ix iy : Nat}
    (room : s.stats.expressions < s.config.maxSteps)
    (right : ((operations prim depth).eval env b).run.run (advance s 1) =
      pure (.ok (.attrs y sy iy), t))
    (left : ((operations prim depth).eval env a).run.run t = pure (.ok (.attrs x sx ix), u)) :
    let ops := operations prim (depth + 1)
    (select ops p env (.loc q (.binary .update a b))
        ((key :: rest).map Key.named) alt test).run.run s =
      (match y[key]?.or x[key]? with
       | some i => walk ops p env alt test rest (ops.force p i)
       | none => absent ops env alt test ⟨"missing", s!"attribute '{key}' missing", p⟩
      ).run.run (afterMerge u x y) := by
  obtain ⟨m, sites, stamp, h, get⟩ := merge (operations prim depth) q env a b right left
  have root : ((operations prim (depth + 1)).eval env (.loc q (.binary .update a b))).run.run s =
      pure (.ok (.attrs m sites stamp), afterMerge u x y) :=
    (Lexical.enter q room (binary (operations prim depth) q env .update a b)).trans h
  dsimp only
  rw [named, bind_ok root, walk, leftId, field, get]

/-- A nonempty path whose intermediate nodes are cached sets. There is
    deliberately no hypothesis on the terminal address or its contents. -/
inductive Path (heap : Array Cell) : Value → String → List String → Addr → Prop where
  | last {m : Attrs} {sites : Positions} {id : Nat} {key : String} {a : Addr} :
      m[key]? = some a → Path heap (.attrs m sites id) key [] a
  | next {m : Attrs} {sites : Positions} {id : Nat} {key k : String} {ks : List String}
      {a b : Addr} {v : Value} :
      m[key]? = some a → heap[a]? = some (.evaluated (.ok v)) →
      Path heap v k ks b → Path heap (.attrs m sites id) key (k :: ks) b

def hits (s : Machine) (n : Nat) : Machine :=
  {s with stats := {s.stats with hits := s.stats.hits + n}}

private theorem hits_succ (s : Machine) (n : Nat) : hits s.hit n = hits s (n + 1) := by
  simp only [hits, Machine.hit, Nat.add_assoc, Nat.add_comm 1]

private theorem path_step (prim : Primitives) (depth : Nat) (p : Pos) (env : Env)
    (alt : Option Expr) (test : Bool) {heap : Array Cell}
    {v : Value} {key : String} {ks : List String} {a : Addr}
    (path : Path heap v key ks a) (s : Machine) (state : s.heap = heap) :
    let ops := operations prim (depth + 1)
    (field ops p env alt test key (fun b => walk ops p env alt test ks (ops.force p b)) v).run.run s =
      if test then pure (.ok (.bool true), hits s ks.length)
      else (ops.force p a).run.run (hits s ks.length) := by
  induction path generalizing s with
  | last found =>
    simp only [field, found, walk]
    cases test <;> rfl
  | @next m sites id key k ks i b v found cached _ ih =>
    have ready : ((operations prim (depth+1)).force p i).run.run s = pure (.ok v, s.hit) :=
      force_cached (operations prim depth) p i s (.ok v) (by rwa [state])
    simp only [field, found, walk, bind_ok ready, List.length_cons]
    simpa only [hits_succ, field] using ih s.hit state

/-- Count exactly the cached intermediate demands. Testing returns with
    no further heap effects. Selection forwards the final force unchanged. -/
theorem cached_path (prim : Primitives) (depth : Nat) (p : Pos) (env : Env) (base : Expr)
    (key : String) (ks : List String) (alt : Option Expr) (test : Bool)
    {s t : Machine} {v : Value} {a : Addr}
    (root : ((operations prim (depth + 1)).eval env base).run.run s = pure (.ok v, t))
    (path : Path t.heap v key ks a) :
    let ops := operations prim (depth + 1)
    (select ops p env base ((key :: ks).map Key.named) alt test).run.run s =
      if test then pure (.ok (.bool true), hits t ks.length)
      else (ops.force p a).run.run (hits t ks.length) := by
  dsimp only
  rw [named, bind_ok root, walk, leftId]
  exact path_step prim depth p env alt test path t rfl

end NixLean.Selection
