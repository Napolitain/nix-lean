import NixLean.Eval.Resolve
import NixLean.Eval.Force

namespace NixLean.Runtime

def positionValue (p : Pos) : EvalM Value := do
  if p.source == "<expr>" then return .null
  let file ← ready (.string p.source)
  let line ← ready (.int p.line)
  let column ← ready (.int p.column)
  return ← newAttrs (.ofList [("file", file), ("line", line), ("column", column)])

def lookup (ops : Ops) (p : Pos) (env : Env) (name : String) : EvalM Value := do
  if name == "__curPos" then return ← positionValue p
  if let some a := env.lookup name then return ← ops.force p (← resolveSlot a)
  for scope in env.scopes do
    let m ← asAttrs p (← ops.force p scope)
    if let some a := m.get? name then return ← ops.force p a
  failAt p "undefined" s!"undefined variable '{name}'"

/-- Alias only slots already initialized in the current group, or names
    which the group does not bind. Falling back to an outer variable on an
    uninitialized inner slot would silently break recursive shadowing. -/
private def aliasOf (outer : Env) (bound : Std.HashSet String) (frame : Attrs)
    (expr : Expr) : Option Addr :=
  match expr.unloc with
  | .var "__curPos" => none
  | .var n => if bound.contains n then frame.get? n else outer.lookup n
  | _ => none

private def delayField (env : Env) (name : String) (e : Expr) : EvalM Addr :=
  match e.unloc with
  | .lambda .. => alloc (.suspended (.namedLambda env e name)) e.pos
  | _ => delay env e

/-- Reserve all static names before installing recursive RHSs. Direct
    references to already allocated variables share their heap addresses. -/
def bindings (ops : Ops) (p : Pos) (outer : Env) (recFlag : Bool)
    (bs : List (Binding Expr)) (sites : Option FieldSites) : EvalM (Attrs × Positions) := do
  let mut frame : Attrs := {}
  let mut pending : Array (Addr × String × Expr) := #[]
  let mut sources : Array (Addr × Expr) := #[]
  let names := if recFlag then Std.HashSet.ofList (bs.flatMap bindingNames) else {}
  -- Only rec sets interpret __overrides. In a let, it is an ordinary name.
  let hasOverrides := sites.isSome && names.contains "__overrides"
  let mut positions := (sites.getD {}).named
  let mut dynamic := (sites.getD {}).dynamic
  for b in bs do
    match b with
    | .assign (.named key) e =>
      if let some a := (if hasOverrides then none else aliasOf outer names frame e) then
        frame := frame.insert key (← resolveSlot a)
      else if !recFlag then
        frame := frame.insert key (← delayField outer key e)
      else
        let a ← alloc .reserved p
        frame := frame.insert key a
        pending := pending.push (a, key, e)
    | .inheritName n =>
      let a ← delay outer (.loc p (.var n))
      frame := frame.insert n a
    | .inheritFrom src keys =>
      let base ← alloc .reserved p
      sources := sources.push (base, src)
      for key in keys do
        let a ← alloc (.suspended (.field base key)) p
        frame := frame.insert key a
    | .assign (.dynamic _) _ => pure ()
  -- Indirections belong to the environment, never to the values. Rebinding
  -- an inherited name must leave both the old value and any aliases intact.
  let mut locals := frame
  if hasOverrides then
    for (name, value) in frame do
      let slot ← alloc .reserved p
      modify fun s => { s with redirects := s.redirects.insert slot value }
      locals := locals.insert name slot
  let inner := if recFlag then outer.extend locals else outer
  for (a, name, e) in pending do
    -- Nix deliberately suspends *all* assignments when overrides exist.
    let cell := match e.unloc with
      | .lambda .. => .suspended (.namedLambda inner e name)
      | _ => if hasOverrides then .suspended (.expr inner e) else initialCell inner e
    bindCell a cell
  for (a, e) in sources do
    bindCell a (.suspended (.expr inner e))
  if hasOverrides then
    let a ← requireField p frame "__overrides"
    let (replacements, locations) ← fieldsWithSites p (← ops.force p a)
    for (name, value) in replacements do
      if let some slot := locals.get? name then
        modify fun s => { s with redirects := s.redirects.insert slot value }
    frame := updateAttrs frame replacements
    positions := updateSites positions replacements locations (← get).config.sparseSites
  for b in bs do
    if let .assign (.dynamic key) e := b then
      let site := dynamic.head?
      dynamic := dynamic.drop 1
      let value ← ops.eval inner key
      if let .null := value then continue
      let name ← asName key.pos value
      internName name
      if frame.contains name then
        failAt key.pos "duplicate" s!"attribute '{name}' already defined"
      frame := frame.insert name (← delayField inner name e)
      if let some pos := site then positions := positions.insert name pos
  return (frame, positions)

def bindArg (ops : Ops) (p : Pos) (env : Env) (param : Param Expr) (arg : Addr) :
    EvalM Env := do
  match param with
  | .simple name => return env.extendParam name arg (← get).config.directFrames
  | .pattern fields ellipsis aliasName _ =>
    let attrs ← asAttrs p (← ops.force p arg)
    let mut frame : Attrs := {}
    if let some name := aliasName then frame := frame.insert name arg
    let bound := Std.HashSet.ofList (paramNames param)
    let mut defaults := #[]
    let mut accepted := 0
    for (name, alt) in fields do
      if let some a := attrs.get? name then
        frame := frame.insert name a
        accepted := accepted + 1
      else if let some e := alt then
        if let some existing := aliasOf env bound frame e then
          frame := frame.insert name (← resolveSlot existing)
        else
          let a ← alloc .reserved p
          defaults := defaults.push (a, e)
          frame := frame.insert name a
      else
        failAt p "argument" s!"missing required argument '{name}'"
    if !ellipsis && accepted != attrs.size then
      let extra := attrs.keys.find? (fun n => !bound.contains n || aliasName == some n)
      failAt p "argument" s!"unexpected argument '{extra.getD "?"}'"
    let inner := env.extend frame
    for (a, e) in defaults do
      bindCell a (initialCell inner e)
    return inner

private def keyName (ops : Ops) (env : Env) : Key Expr → EvalM String
  | .named n => pure n
  | .dynamic e => do
    let name ← asName e.pos (← ops.eval env e)
    internName name
    return name

def select (ops : Ops) (p : Pos) (env : Env) (base : Expr) (keys : List (Key Expr))
    (alt : Option Expr) (test : Bool) : EvalM Value := do
  let initial ← ops.eval env base
  let mut ptr : Option Addr := none
  for key in keys do
    let early ← if test then ptr.mapM (ops.force p) else pure none
    let n ← keyName ops env key
    let value ← if let some v := early then pure v else
      if let some a := ptr then ops.force p a else pure initial
    let .attrs m _ _ := value | do
      if test then return .bool false
      if let some fallback := alt then return ← ops.eval env fallback
      typeError p "set" value
    let some a := m.get? n | do
      if test then return .bool false
      if let some fallback := alt then return ← ops.eval env fallback
      failAt p "missing" s!"attribute '{n}' missing"
    ptr := some a
  if test then return .bool true
  if let some a := ptr then return ← ops.force p a
  return initial

end NixLean.Runtime
