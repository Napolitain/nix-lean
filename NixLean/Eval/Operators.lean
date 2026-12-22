import NixLean.Runtime.Pieces
import NixLean.Eval.Bindings

namespace NixLean.Runtime

private def nestedEqual (ops : Ops) (p : Pos) (a b : Addr) : EvalM Bool := do
  let x ← ops.force p a
  let y ← ops.force p b
  if a == b then return true
  ops.equal p x y

private def isDerivation (ops : Ops) (p : Pos) (m : Attrs) : EvalM Bool := do
  let some a := m.get? "type" | return false
  let .str k ← ops.force p a | return false
  return k.text == "derivation"

def equal (ops : Ops) (p : Pos) (x y : Value) : EvalM Bool := do
  match x, y with
  | .int a, .int b => return a == b
  | .float a, .float b => return a == b
  | .int a, .float b | .float b, .int a => return a.toFloat == b
  | .str a, .str b => return a.text == b.text
  | .path a, .path b | .corePath a, .corePath b => return a == b
  | .bool a, .bool b => return a == b
  | .null, .null => return true
  | .list xs, .list ys =>
    if xs.size != ys.size then return false
    for a in xs, b in ys do
      unless ← nestedEqual ops p a b do return false
    return true
  | .attrs m _ _, .attrs n _ _ =>
    if ← isDerivation ops p m then
      if ← isDerivation ops p n then
        if let some a := m.get? "outPath" then
          if let some b := n.get? "outPath" then return ← nestedEqual ops p a b
    if m.size != n.size then return false
    for (k, a) in ← symbolOrder m, (j, b) in ← symbolOrder n do
      if k != j then return false
      unless ← nestedEqual ops p a b do return false
    return true
  | _, _ => return false

def less (ops : Ops) (p : Pos) (x y : Value) : EvalM Bool := do
  match x, y with
  | .int a, .int b => return a < b
  | .float a, .float b => return a < b
  | .int a, .float b => return a.toFloat < b
  | .float a, .int b => return a < b.toFloat
  | .str a, .str b => return a.text < b.text
  | .path a, .path b | .corePath a, .corePath b
  | .path a, .corePath b | .corePath a, .path b => return a < b
  | .list xs, .list ys =>
    for a in xs, b in ys do
      unless ← nestedEqual ops p a b do
        return ← ops.less p (← ops.force p a) (← ops.force p b)
    return xs.size < ys.size
  | _, _ => failAt p "type" s!"cannot order {x.kind} and {y.kind}"

def arithmetic (p : Pos) (op : BinOp) (x y : Value) : EvalM Value := do
  if op == .div then
    let zero ← match y with
      | .int n => pure (n == 0)
      | _ => do pure ((← asFloat p y) == 0)
    if zero then failAt p "division" "division by zero"
  if x.kind == "float" || y.kind == "float" then
    let a ← asFloat p x
    let b ← asFloat p y
    match op with
    | .add => return .float (a + b)
    | .sub => return .float (a - b)
    | .mul => return .float (a * b)
    | .div => return .float (a / b)
    | _ => failAt p "internal" "expected arithmetic opcode"
  else
    let a ← asInt p x
    let b ← asInt p y
    match op with
    | .add => checkedInt p (a + b)
    | .sub => checkedInt p (a - b)
    | .mul => checkedInt p (a * b)
    | .div => checkedInt p (a.tdiv b)
    | _ => failAt p "internal" "expected arithmetic opcode"

/-- Integer operands need no type names and no result record. -/
@[inline] def arithmeticFast (p : Pos) (op : BinOp) (x y : Value) : EvalM Value :=
  match x, y with
  | .int a, .int b => match op with
    | .add => checkedInt p (a + b)
    | .sub => checkedInt p (a - b)
    | .mul => checkedInt p (a * b)
    | _ => arithmeticSlow p op (.int a) (.int b)
  | x, y => arithmeticSlow p op x y
where
  @[noinline] arithmeticSlow (p : Pos) (op : BinOp) (x y : Value) : EvalM Value :=
    arithmetic p op x y

@[csimp] theorem arithmetic_eq_fast : @arithmetic = @arithmeticFast := by
  funext p op x y
  unfold arithmeticFast
  split
  · split <;> rfl
  · rfl

private def add (ops : Ops) (p : Pos) (env : Env) (x : Value) (rhs : Expr) : EvalM Value := do
  match x with
  | .int _ | .float _ => arithmetic p .add x (← ops.eval env rhs)
  | .path a | .corePath a =>
    let b ← ops.coerce p false false (← ops.eval env rhs)
    unless b.context.isEmpty do failAt p "type" "cannot add a contextual string to a path"
    checkBytes p (a.utf8ByteSize + b.text.utf8ByteSize)
    -- Nix concatenates path spellings in the host namespace, even if
    -- dirOf preserved an embedded directory on its own.
    return .path (normalize env.dir (a ++ b.text))
  | _ =>
    let a ← ops.coerce p false true x
    let b ← ops.coerce p false true (← ops.eval env rhs)
    if a.text.utf8ByteSize + b.text.utf8ByteSize > 16777216 then
      failAt p "resource" "string concatenation exceeds 16 MiB"
    return .str (a ++ b)

/-- Nix desugars a few operators to *shadowable* primitive names. The
    unshadowed case has a direct path that avoids allocating argument cells. -/
private def desugared (ops : Ops) (p : Pos) (env : Env) (op : BinOp)
    (a b : Expr) : EvalM Value := do
  let name := match op with
    | .sub => "__sub"
    | .mul => "__mul"
    | .div => "__div"
    | _ => "__lessThan"
  let (lhs, rhs) := if op == .gt || op == .le then (b, a) else (a, b)
  let result ← if env.lookup name != (← get).globals.get? name then do
      let f ← lookup ops p env name
      appMany ops p f [← delay env lhs, ← delay env rhs]
    else do
      let x ← ops.eval env lhs
      let y ← ops.eval env rhs
      if name == "__lessThan" then pure (.bool (← ops.less p x y))
      else arithmetic p op x y
  if op == .ge || op == .le then return .bool (!(← asBool p result))
  return result

def binary (ops : Ops) (p : Pos) (env : Env) (op : BinOp) (a b : Expr) : EvalM Value := do
  match op with
  | .sub | .mul | .div | .lt | .gt | .le | .ge => desugared ops p env op a b
  | .add => add ops p env (← ops.eval env a) b
  | .eq | .ne =>
    let same ← ops.equal p (← ops.eval env a) (← ops.eval env b)
    return .bool (if op == .eq then same else !same)
  | .and | .or | .impl =>
    let x ← asBool a.pos (← ops.eval env a)
    if op == .and && !x then return .bool false
    if (op == .or && x) || (op == .impl && !x) then return .bool true
    return .bool (← asBool b.pos (← ops.eval env b))
  | .update =>
    let right ← ops.eval env b
    let (y, sy) ← fieldsWithSites b.pos right
    let left ← ops.eval env a
    let (x, sx) ← fieldsWithSites a.pos left
    if x.isEmpty then return right
    if y.isEmpty then return left
    return ← newAttrs (updateAttrs x y) (updateSites sx y sy (← get).config.sparseSites)
  | .concat =>
    -- Nix evaluates both list spines before checking either operand's type.
    let lhs ← ops.eval env a
    let rhs ← ops.eval env b
    let x ← asList a.pos lhs
    let y ← asList b.pos rhs
    if x.size + y.size > (← get).config.maxListLength then
      failAt p "resource" "concatenation exceeds list length limit"
    return .list (x ++ y)

end NixLean.Runtime
