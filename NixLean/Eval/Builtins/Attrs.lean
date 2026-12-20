import NixLean.Eval.Builtins.Lists

namespace NixLean.Runtime

def attrsArg (ops : Ops) (p : Pos) (a : Addr) : EvalM Attrs := do
  asAttrs p (← ops.force p a)

def listToAttrs (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let mut result : Attrs := {}
  for item in ← listArg ops p a do
    let entry ← attrsArg ops p item
    let name ← asName p (← ops.force p (← requireField p entry "name"))
    if !result.contains name then
      result := result.insert name (← requireField p entry "value")
  return .attrs result

def attrNames (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let names := (← attrsArg ops p a).keys.toArray
  return .list (← names.mapM fun k => ready (.string k))

def removeAttrs (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let mut attrs ← attrsArg ops p a
  for k in ← listArg ops p b do
    attrs := attrs.erase (← asName p (← ops.force p k))
  return .attrs attrs

def mapAttrs (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let mut out : Attrs := {}
  for (key, addr) in (← attrsArg ops p b).toList do
    let name ← ready (.string key)
    out := out.insert key (← alloc (.suspended (.call a [name, addr])) p)
  return .attrs out

def catAttrs (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let key ← asName p (← ops.force p a)
  let mut result := #[]
  for x in ← listArg ops p b do
    if let some v := (← attrsArg ops p x).get? key then result := result.push v
  return .list result

def functionArgs (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let f ← ops.force p a
  let mut m : Attrs := {}
  match f with
  | .closure (.pattern fields _ _) _ _ =>
    for (name, alt) in fields do m := m.insert name (← ready (.bool alt.isSome))
  | .closure .. | .prim .. => pure ()
  | _ => typeError p "function" f
  return .attrs m

end NixLean.Runtime
