import NixLean.Runtime.Pieces
import NixLean.Eval.Force
import Lean.Data.Json

namespace NixLean.Runtime

def coerce (ops : Ops) (p : Pos) (more copyToStore : Bool) (v : Value) : EvalM NixString := do
  match v with
  | .str s => return s
  | .path path =>
    if copyToStore then failAt p "unsupported" "coercing a path here requires a Nix store copy"
    return .plain path
  | .attrs m _ =>
    if let some a := m.get? "__toString" then
      let result ← ops.apply p (← ops.force p a) (← ready v)
      return ← ops.coerce p more copyToStore result
    if let some a := m.get? "outPath" then
      return ← ops.coerce p more copyToStore (← ops.force p a)
  | _ => pure ()
  if more then
    match v with
    | .bool b => return .plain (if b then "1" else "")
    | .null => return .plain ""
    | .int n => return .plain (toString n)
    | .float n => return .plain (toString n)
    | .list items =>
      let mut parts : Pieces := {}
      for a in items, i in [:items.size] do
        let x ← ops.force p a
        parts ← parts.push p (← ops.coerce p more copyToStore x)
        if let .list xs := x then
          if xs.isEmpty then continue
        if i + 1 < items.size then parts ← parts.push p (.plain " ")
      return parts.finish
    | _ => pure ()
  typeError p "string-coercible value" v

private def encodeString (s : String) : String := Id.run do
  if !s.any (fun c => c == '\t' || c == '\x08' || c == '\x0c') then return Lean.Json.renderString s
  let mut out := "\""
  for c in s do
    match c with
    | '\t' => out := out ++ "\\t"
    | '\x08' => out := out ++ "\\b"
    | '\x0c' => out := out ++ "\\f"
    | _ =>
      if c == '\\' || c == '"' || c.toNat < 32 then
        out := Lean.Json.escape (String.singleton c) out
      else out := out.push c
  return out.push '"'

private def quote (json : Bool) (s : String) : String :=
  let encoded := encodeString s
  if json then encoded else encoded.replace "${" "\\${"

private def fieldName (k : String) : String :=
  let valid := match k.toList with
    | [] => false
    | c :: tail => (c.isAlpha || c == '_') &&
      tail.all (fun x => x.isAlphanum || x == '_' || x == '-' || x == '\'')
  if valid && !["if","then","else","let","in","inherit","rec","with","assert"].contains k then
    k
  else quote false k

/-- Empty sets share one upstream bindings table. Empty lists are never
    elided. All other containers use their source heap address. -/
private def displayKey (a : Addr) : Value → Option Nat
  | .attrs m _ => some (if m.isEmpty then 0 else a + 1)
  | .list xs => if xs.isEmpty then none else some (a + 1)
  | _ => none

private def renderField (ops : Ops) (p : Pos) (fmt : Format) (parents : List Addr)
    (a : Addr) : RenderM NixString := do
  if parents.contains a then
    if fmt == .nix || fmt == .trace then return .plain "«repeated»"
    failAt p "recursion" "a cyclic value cannot be serialized"
  let value ← if fmt == .trace then do
      match ← getCell p a with
      | .evaluated (.ok v) => pure (some v)
      | .evaluating => pure none
      | _ => pure none
    else do pure (some (← ops.force p a))
  let some v := value | do
    if let .evaluating ← getCell p a then return .plain "«potential infinite recursion»"
    return .plain "«thunk»"
  if fmt == .nix || fmt == .trace then
    if let some k := displayKey a v then
      if (← get).contains k then return .plain "«repeated»"
      modify fun seen => seen.insert k
  ops.render p fmt (a :: parents) v

def render (ops : Ops) (p : Pos) (fmt : Format) (parents : List Addr) (v : Value) :
    RenderM NixString := do
  if fmt == .raw then return ← ops.coerce p false true v
  let json := fmt == .json || fmt == .toJSON
  match v with
  | .int i => return .plain (toString i)
  | .float f => return .plain (if json then Decimal.json f else Decimal.display f)
  | .bool b => return .plain (toString b)
  | .null => return .plain "null"
  | .str s => return { s with text := quote json s.text }
  | .path s =>
    if fmt == .toJSON then failAt p "unsupported" "builtins.toJSON on a path needs a store copy"
    return .plain (if json then quote true s else s)
  | .list items =>
    if !json && items.isEmpty then return .plain "[ ]"
    let mut parts : Pieces := { sep := if json then "," else " ", bytes := if json then 2 else 4 }
    for a in items do parts ← parts.push p (← renderField ops p fmt parents a)
    let content := parts.finish
    return { content with text := if json then "[" ++ content.text ++ "]"
      else "[ " ++ content.text ++ " ]" }
  | .attrs m _ =>
    if !json && m.isEmpty then return .plain "{ }"
    if json then
      if m.contains "__toString" then
        let s ← ops.coerce p false false v
        return { s with text := quote true s.text }
      if let some a := m.get? "outPath" then
        return ← renderField ops p fmt parents a
    let mut parts : Pieces := { sep := if json then "," else " ", bytes := if json then 2 else 4 }
    for (key, a) in m.toList do
      let part ← renderField ops p fmt parents a
      let text := if json then quote true key ++ ":" ++ part.text
        else fieldName key ++ " = " ++ part.text ++ ";"
      parts ← parts.push p { part with text }
    let content := parts.finish
    return { content with text := if json then "{" ++ content.text ++ "}"
      else "{ " ++ content.text ++ " }" }
  | .closure .. | .prim .. =>
    if json then failAt p "serialization" "cannot convert a function to JSON"
    if let .prim name _ args := v then
      let extra := if args.isEmpty then "" else "partially applied "
      return .plain ("«" ++ extra ++ "primop " ++ name ++ "»")
    return .plain "«lambda»"

end NixLean.Runtime
