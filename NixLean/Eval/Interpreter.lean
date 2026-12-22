import NixLean.Eval.Operators
import NixLean.Eval.Render

namespace NixLean.Runtime

abbrev Primitives := Ops → Pos → String → List Addr → EvalM Value

def applyValue (prim : Primitives) (ops : Ops) (p : Pos) (f : Value) (a : Addr) :
    EvalM Value := do
  bump fun s => { s with applications := s.applications + 1 }
  match f with
  | .closure param body env _ label =>
    evalNamed ops (← bindArg ops p env param a) body label
  | .prim name arity args =>
    let args := a :: args
    if args.length == arity then return ← prim ops p name args.reverse
    return .prim name arity args
  | .attrs m _ _ =>
    let some fn := m.get? "__functor" | typeError p "function" f
    let self ← ready f
    appMany ops p (← ops.force p fn) [self, a]
  | _ => typeError p "function" f

/-- Nix resolves the first ordinary PATH against the expression's directory
    before interpolation. A literal trailing slash separates the next part.
    The lexer can include a second fragment beginning at a doubled slash.
    HPATH already carries the expanded home spelling, including dot segments. -/
private def pathParts (dir : String) : List Expr → List Expr
  | .homePath text :: rest => .str text :: rest
  | .str text :: next :: rest =>
    let (first, suffix) := match text.splitOn "//" with
      | [head, tail] => (head ++ "/", "/" ++ tail)
      | _ => (text, "")
    let path := normalize dir first
    let path := if first.utf8ByteSize > 1 && first.endsWith "/" then path ++ "/" else path
    .str (path ++ suffix) :: next :: rest
  | parts => parts

private def interpolate (ops : Ops) (env : Env) (p : Pos) (parts : List Expr) (path : Bool) :
    EvalM Value := do
  let mut chunks : Pieces := {}
  let parts := if path then pathParts env.dir parts else parts
  for part in parts do
    match part with
    | .str text => chunks ← chunks.push part.pos (.plain text)
    | _ =>
      let s ← ops.coerce part.pos false (!path) (← ops.eval env part)
      chunks ← chunks.push part.pos s
  -- Nix forces all segments before rejecting a contextual path. A later
  -- exception or trace is observable even after a contextual segment.
  if path && chunks.chunks.any (fun s => !s.context.isEmpty) then
    failAt p "type" "a path cannot carry string context"
  let s := chunks.finish
  if path then return .path (normalize env.dir s.text)
  return .str s

/-- A failed direct equality assertion revisits its operands to explain
    the difference. Their effects are visible, and earlier thunks stay shared. -/
def explainsEquality (cond : Expr) : Bool :=
  match cond.unloc with
  | .binary .eq _ _ => true
  | _ => false

def assertionFailure (ops : Ops) (env : Env) (p : Pos) (cond : Expr) : EvalM Value :=
  if explainsEquality cond then
    ops.eval env cond >>= fun _ => failAt p "assertion" "assertion failed"
  else failAt p "assertion" "assertion failed"

def eval (ops : Ops) (env : Env) (expr : Expr) : EvalM Value := do
  let p := expr.pos
  if (← get).stats.expressions ≥ (← get).config.maxSteps then
    failAt p "resource" "expression step limit exceeded"
  bump fun s => { s with expressions := s.expressions + 1 }
  match expr.unloc with
  | .loc _ e => ops.eval env e
  | .int n => checkedInt p n
  | .float n => return .float n
  | .str s => return .string s
  | .interpolate parts => interpolate ops env p parts false
  | .path parts => interpolate ops env p parts true
  | .homePath expanded => return .path expanded
  | .var n => lookup ops p env n
  | .list items => return .list (← items.toArray.mapM (delay env))
  | .attrs r bs sites =>
    let (fields, positions) ← bindings ops p env r bs (some sites)
    return ← newAttrs fields positions
  | .letIn bs body => ops.eval (env.extend (← bindings ops p env true bs none).1) body
  | .lambda param body => return .closure param body env p
  | .app fn arg => ops.apply p (← ops.eval env fn) (← delay env arg)
  | .select base keys alt => select ops p env base keys alt false
  | .hasAttr base keys => select ops p env base keys none true
  | .withIn attrs body =>
    let scope ← delay env attrs
    ops.eval { env with scopes := scope :: env.scopes } body
  | .assertIn cond body =>
    if ← asBool cond.pos (← ops.eval env cond) then ops.eval env body
    else assertionFailure ops env p cond
  | .ifThenElse cond yes no =>
    let b ← asBool cond.pos (← ops.eval env cond)
    ops.eval env (if b then yes else no)
  | .binary op lhs rhs => binary ops p env op lhs rhs
  | .unary .not a => return .bool (!(← asBool p (← ops.eval env a)))
  | .unary .neg a => binary ops p env .sub (.int 0) a

private def exhausted (p : Pos) : EvalM α := failAt p "resource" "evaluation depth exceeded"

/-- A depth budget is separate from step and allocation limits. This reference
    version rebuilds a record on each descent. -/
def operations (prim : Primitives) : Nat → Ops
  | 0 => {
      eval := fun _ e => exhausted e.pos
      force := fun p _ => exhausted p
      apply := fun p _ _ => exhausted p
      equal := fun p _ _ => exhausted p
      less := fun p _ _ => exhausted p
      coerce := fun p _ _ _ => exhausted p
      render := fun p _ _ _ => exhausted p
      deep := fun p _ _ => exhausted p }
  | n + 1 => {
      eval := fun env e => eval (operations prim n) env e
      force := fun p a => force (operations prim n) p a
      apply := fun p f a => applyValue prim (operations prim n) p f a
      equal := fun p a b => equal (operations prim n) p a b
      less := fun p a b => less (operations prim n) p a b
      coerce := fun p m c v => coerce (operations prim n) p m c v
      render := fun p f ps v => render (operations prim n) p f ps v
      deep := fun p seen a => deep (operations prim n) p seen a }

/- A single immutable dispatch record per depth, built before evaluation. It
   contains no machine or expression. A lazy tail would be costly: the runtime
   marks the value of a thunk as shared between threads, and every step of the
   evaluator would then update reference counts atomically. -/
def sharedOperations (prim : Primitives) : Nat → Ops
  | 0 => operations prim 0
  | n + 1 =>
    let next := sharedOperations prim n
    { eval := fun env e => eval next env e
      force := fun p a => force next p a
      apply := fun p f a => applyValue prim next p f a
      equal := fun p a b => equal next p a b
      less := fun p a b => less next p a b
      coerce := fun p m c v => coerce next p m c v
      render := fun p f ps v => render next p f ps v
      deep := fun p seen a => deep next p seen a }

theorem sharedOperations_eq (prim : Primitives) (depth : Nat) :
    sharedOperations prim depth = operations prim depth := by
  induction depth with
  | zero => rfl
  | succ n ih =>
    rw [sharedOperations, ih]
    rfl

/-- The CLI observers share the exact same initial heap, lexical scope,
    depth budget and forcing protocol. The observer determines demand. -/
def runWith (ops : Ops) (config : Config) (dir : String) (e : Expr)
    (observe : Ops → Pos → Value → EvalM String) :
    IO (Except Diagnostic String × Stats × Nat) := do
  let action : EvalM String := do
    let frame ← installGlobals
    let value ← ops.eval { frames := .table frame .empty .full, dir } e
    observe ops e.pos value
  let (result, s) ← action.run.run { config }
  return (result, s.stats, s.heap.size)

def renderResult (fmt : Format) (ops : Ops) (p : Pos) (value : Value) : EvalM String := do
  let result ← (ops.render p fmt [] value).run' {}
  return result.text

def run (prim : Primitives) (config : Config) (dir : String) (e : Expr)
    (fmt : Format := .json) (depth : Nat := 1024) : IO (Except Diagnostic String × Stats × Nat) :=
  runWith (operations prim depth) config dir e (renderResult fmt)

/-- Dispatch sharing preserves the entire observable action, including
    resource failures, effects, counters and the returned heap size. -/
theorem runWith_sharedOperations (prim : Primitives) (depth : Nat) (cfg : Config)
    (dir : String) (e : Expr) (observe : Ops → Pos → Value → EvalM String) :
    runWith (sharedOperations prim depth) cfg dir e observe =
    runWith (operations prim depth) cfg dir e observe := by
  rw [sharedOperations_eq]

end NixLean.Runtime
