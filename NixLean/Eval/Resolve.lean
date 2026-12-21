import NixLean.Eval.Catalogue

namespace NixLean.Runtime

def bindingNames : Binding Expr → List String
  | .assign (.named n) _ | .inheritName n => [n]
  | .assign (.dynamic _) _ => []
  | .inheritFrom _ ns => ns

def paramNames : Param Expr → List String
  | .simple n => [n]
  | .pattern fs _ aliasName _ => aliasName.toList ++ fs.map Prod.fst

private structure Scope where
  names : Std.HashSet String := globals
  hasWith : Bool := false

private def Scope.add (s : Scope) (names : List String) : Scope :=
  { s with names := names.foldl (·.insert ·) s.names }

private def checkVar (s : Scope) (p : Pos) (name : String) : Except Diagnostic Unit := do
  unless s.hasWith || s.names.contains name do
    throw ⟨"undefined", s!"undefined variable '{name}'", p⟩

private def checkBindings (recurse : Scope → Expr → Except Diagnostic Unit)
    (s : Scope) (p : Pos) (recFlag : Bool) (bs : List (Binding Expr)) :
    Except Diagnostic Scope := do
  let localScope := if recFlag then s.add (bs.flatMap bindingNames) else s
  for b in bs do
    match b with
    | .assign k e =>
      if let .dynamic key := k then recurse localScope key
      recurse localScope e
    | .inheritName n => checkVar s p n
    | .inheritFrom e _ => recurse localScope e
  return localScope

/-- Upstream binds all variables before evaluation, including unused branches.
    with only defers lookups that have no lexical binding. -/
private def check : Nat → Scope → Expr → Except Diagnostic Unit
  | 0, _, e => throw ⟨"resource", "static scope depth exceeded", e.pos⟩
  | depth + 1, s, e => do
    let go := check depth s
    match e.unloc with
    | .loc _ t => go t
    | .int _ | .float _ | .str _ | .homePath _ => pure ()
    | .var n => checkVar s e.pos n
    | .unary _ a => go a
    | .binary _ a b | .app a b | .assertIn a b => go a; go b
    | .ifThenElse c t f => go c; go t; go f
    | .list xs | .path xs | .interpolate xs => xs.forM go
    | .attrs r bs _ => discard <| checkBindings (check depth) s e.pos r bs
    | .letIn bs body =>
      let extended ← checkBindings (check depth) s e.pos true bs
      check depth extended body
    | .lambda param body =>
      let extended := s.add (paramNames param)
      if let .pattern fields _ _ _ := param then
        for (_, alt) in fields do
          if let some value := alt then check depth extended value
      check depth extended body
    | .withIn attrs body =>
      go attrs
      check depth { s with hasWith := true } body
    | .select base keys alt =>
      go base
      for key in keys do
        if let .dynamic value := key then go value
      if let some fallback := alt then go fallback
    | .hasAttr base keys =>
      go base
      for key in keys do
        if let .dynamic value := key then go value

def validateScoped (e : Expr) (names : List String) : Except Diagnostic Unit :=
  check 2048 (({} : Scope).add names) e

def validate (e : Expr) (depth : Nat := 2048) : Except Diagnostic Unit :=
  check depth {} e

end NixLean.Runtime
