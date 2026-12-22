import NixLean.Eval.Builtins.Lists
import NixLean.Runtime.MappedFields
import NixLean.Runtime.NamedFields

namespace NixLean.Runtime

def attrsArg (ops : Ops) (p : Pos) (a : Addr) : EvalM Attrs := do
  asAttrs p (← ops.force p a)

def listToAttrs (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let mut out : NamedFields := {}
  for item in ← listArg ops p a do
    let (entry, positions) ← fieldsWithSites p (← ops.force p item)
    let site := positions.getD "name" p
    let name ← asName site (← ops.force site (← requireField p entry "name"))
    internName name
    -- Continue forcing every name even after a missing winning value.
    out := out.step name entry positions
  if out.missing then failAt p "missing" "attribute 'value' missing"
  return ← newAttrs out.fields out.positions

def attrNames (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let names := (← attrsArg ops p a).keys.toArray
  return .list (← names.mapM fun k => ready (.string k))

def removeAttrs (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let (start, sources) ← fieldsWithSites p (← ops.force p a)
  let mut attrs := start
  let mut sites := sources
  for k in ← listArg ops p b do
    let key ← asName p (← ops.force p k)
    internName key
    attrs := attrs.erase key
    sites := sites.erase key
  return ← newAttrs attrs sites

def mapAttrs (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let mut out : Attrs := {}
  let compact := (← get).config.compactFields
  let fields ← attrsArg ops p b
  if let some index ← modifyGet (mappedBatch fields 2 (appendMapped compact a)) then
    return ← newAttrs index
  for (key, addr) in fields.toList do
    let name ← fieldName compact key
    out := out.insert key (← alloc (.suspended (mappedCall compact a name addr)) p)
  return ← newAttrs out

def catAttrs (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let key ← asName p (← ops.force p a)
  internName key
  let mut result := #[]
  for x in ← listArg ops p b do
    if let some v := (← attrsArg ops p x).get? key then result := result.push v
  return .list result

def functionArgs (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let f ← ops.force p a
  let mut m : Attrs := {}
  match f with
  | .closure (.pattern fields _ _ sites) _ _ _ _ =>
    for (name, alt) in fields do m := m.insert name (← ready (.bool alt.isSome))
    return ← newAttrs m sites
  | .prim "derivation" _ [] => m := m.insert "outputs" (← ready (.bool true))
  | .closure .. | .prim .. => pure ()
  | _ => typeError p "function" f
  return ← newAttrs m

/-- Force the combining function and input sets, but defer the application
    for each name. Preserve the order and addresses of the original fields. -/
def zipAttrsWith (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let f ← ops.force p a
  unless f.callable do typeError p "function" f
  let mut groups : FieldUpdates.Groups := {}
  let reuse := (← get).config.seedZip
  let single := (← get).config.alterZip
  let mut fields := 0
  let limit := (← get).config.cellLimit
  for x in ← listArg ops p b do
    let m ← attrsArg ops p x
    fields := fields + m.size
    if fields > limit then failAt p "resource" "too many fields in zipAttrsWith"
    groups := FieldUpdates.collect reuse single groups m
  let mut out : Attrs := {}
  let compact := (← get).config.compactFields
  if let some index ← modifyGet (mappedBatch groups 3 (appendZipped compact a)) then
    return ← newAttrs index
  for (name, xs) in groups do
    let k ← fieldName compact name
    let values ← ready (.list xs.reverse.toArray)
    out := out.insert name (← alloc (.suspended (mappedCall compact a k values)) p)
  return ← newAttrs out

/-- Nix orders keys, which can include lists of delayed elements. The
    comparison may force a thunk or fail. A pure map comparator cannot
    perform those effects. Search before inserting in the sorted array. -/
private def keyIndex (ops : Ops) (p : Pos) (keys : Array Value) (key : Value) :
    EvalM (Option Nat) := do
  let mut lo := 0
  let mut hi := keys.size
  for _ in [:keys.size.log2 + 1] do
    if lo ≥ hi then break
    let mid := (lo + hi) / 2
    let some other := keys[mid]? | failAt p "internal" "invalid closure key index"
    if ← ops.less p key other then hi := mid
    else if ← ops.less p other key then lo := mid + 1
    else return none
  return some lo

def genericClosure (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let m ← attrsArg ops p a
  let mut queue ← listArg ops p (← requireField p m "startSet")
  if queue.isEmpty then return .list #[]
  let op ← ops.force p (← requireField p m "operator")
  unless op.callable do typeError p "function" op
  let mut keys := #[]
  let mut result := #[]
  let limit := (← get).config.cellLimit
  for i in [:limit] do
    let some item := queue[i]? | break
    let fields ← attrsArg ops p item
    let key ← ops.force p (← requireField p fields "key")
    let some idx ← keyIndex ops p keys key | continue
    keys := keys.insertIdx! idx key
    result := result.push item
    let next ← asList p (← ops.apply p op item)
    if queue.size + next.size > limit then failAt p "resource" "genericClosure queue limit exceeded"
    for x in next do
      discard <| ops.force p x
      queue := queue.push x
  if queue.size > limit then failAt p "resource" "genericClosure queue limit exceeded"
  return .list result

end NixLean.Runtime
