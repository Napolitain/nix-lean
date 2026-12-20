import NixLean.Eval.Operators
import NixLean.Eval.Render

namespace NixLean.Runtime

abbrev Primitives := Ops → Pos → String → List Addr → EvalM Value

private def apply (prim : Primitives) (ops : Ops) (p : Pos) (f : Value) (a : Addr) :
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

private def interpolate (ops : Ops) (env : Env) (parts : List Expr) (path : Bool) :
    EvalM Value := do
  let mut chunks : Pieces := {}
  for part in parts do
    match part with
    | .str text => chunks ← chunks.push part.pos (.plain text)
    | _ =>
      let s ← ops.coerce part.pos false (!path) (← ops.eval env part)
      if path && !s.context.isEmpty then failAt part.pos "type" "a path cannot carry string context"
      chunks ← chunks.push part.pos s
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
  | .interpolate parts => interpolate ops env parts false
  | .path parts => interpolate ops env parts true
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

/-- A depth budget is separate from step and allocation limits. Returning a
    record of functions prevents building a tower of interpreters eagerly. -/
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
      apply := fun p f a => apply prim (operations prim n) p f a
      equal := fun p a b => equal (operations prim n) p a b
      less := fun p a b => less (operations prim n) p a b
      coerce := fun p m c v => coerce (operations prim n) p m c v
      render := fun p f ps v => render (operations prim n) p f ps v
      deep := fun p seen a => deep (operations prim n) p seen a }

def run (prim : Primitives) (config : Config) (dir : String) (e : Expr)
    (fmt : Format := .json) (depth : Nat := 1024) : IO (Except Diagnostic String × Stats × Nat) := do
  let ops := operations prim depth
  let action : EvalM String := do
    let frame ← installGlobals
    let value ← ops.eval { frames := [frame], dir } e
    let result ← (ops.render e.pos fmt [] value).run' {}
    return result.text
  let (result, s) ← action.run.run { config }
  return (result, s.stats, s.heap.size)

end NixLean.Runtime
