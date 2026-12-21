import NixLean.Store.ATerm
import NixLean.Eval.Builtins.Context

namespace NixLean.Store

open NixLean.Runtime

private def nameChars (s : String) : Bool :=
  s.all fun c => c.isAlphanum || "+-._?=".toList.contains c

/-- Nix store *name*, independent of the store directory and hash. -/
def validName (s : String) : Bool :=
  !s.isEmpty && s.utf8ByteSize ≤ 211 && s != "." && s != ".." &&
  !s.startsWith ".-" && !s.startsWith "..-" && nameChars s

private def outputsFrom (p : Pos) (names : List String) : EvalM Names := do
  let mut result : Names := {}
  for name in names do
    if result.contains name then failAt p "derivation" s!"duplicate derivation output '{name}'"
    if name == "drvPath" then failAt p "derivation" "invalid derivation output name 'drvPath'"
    result := result.insert name
  if result.isEmpty then failAt p "derivation" "derivation cannot have an empty set of outputs"
  return result

private def tokens (text : String) : List String :=
  (text.splitToList fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r').filter (!·.isEmpty)

private def flag (ops : Ops) (attrs : Attrs) (p : Pos) (key : String) : EvalM Bool := do
  let some a := attrs.get? key | return false
  asBool p (← ops.force p a)

/-- Environment values hold plain strings, or encoded JSON values when
    structured attributes are requested. Contextual inputs may refer to
    predicted paths. No store registration takes place here. -/
private structure Fields where
  env : Environment := {}
  args : Array String := #[]
  outputs : Names := ({} : Names).insert "out"
  inputs : Inputs := {}
  builder : String := ""
  system : String := ""
  bytes : Nat := 0
  outputHash : Option String := none
  algorithm : String := ""
  ingestion : Ingestion := .flat

private def Fields.observe (acc : Fields) (p : Pos) (key : String) (s : NixString) :
    EvalM Fields := do
  let mut bytes := acc.bytes + key.utf8ByteSize + s.text.utf8ByteSize + 8
  for dep in s.context do
    match dep with
    | .path path =>
      bytes := bytes + path.utf8ByteSize
    | .output drv name =>
      -- Dynamic paths and names requiring ATerm escaping are outside the
      -- non-versioned, static producer format.
      unless drv.endsWith ".drv" && nameChars name && name != "drvPath" do
        failAt p "unsupported" "unsupported derivation output reference"
      bytes := bytes + drv.utf8ByteSize + name.utf8ByteSize
    | .allOutputs _ => pure ()
  let some inputs := acc.inputs.record s.context
    | failAt p "unsupported" "a deep derivation dependency requires its store closure"
  -- JSON and ATerm each escape and repeat these strings in the report.
  if bytes > (← get).config.maxDerivationBytes then
    failAt p "resource" "derivation description exceeds input byte limit"
  return { acc with bytes, inputs }

private def field (ops : Ops) (p : Pos) (acc : Fields) (key : String) (value : Value)
    (structured : Bool) : EvalM Fields := do
  match key with
  | "__impure" | "__contentAddressed" =>
    if ← asBool p value then failAt p "unsupported" s!"derivation feature '{key}' requires store support"
    return acc
  | "args" =>
    let mut result := acc
    for a in ← asList p value do
      let arg ← ops.coerce p true true (← ops.force p a)
      result ← result.observe p "" arg
      result := { result with args := result.args.push arg.text }
    return result
  | _ => pure ()
  if !structured && key == "__json" then
    failAt p "unsupported" "legacy __json derivation attributes are unsupported"
  let s ← if structured then do
      let (json, _) ← (ops.render p .toJSON [] value).run {}
      pure json
    else ops.coerce p true true value
  let acc ← acc.observe p key s
  let acc := { acc with env := acc.env.insert key s.text }
  match key with
  | "builder" =>
    let builder ← if structured then do pure (← asStr p value).text else pure s.text
    return { acc with builder }
  | "system" =>
    let system ← if structured then asName p value else pure s.text
    return { acc with system }
  | "outputHash" =>
    let raw ← if structured then asName p value else pure s.text
    return { acc with outputHash := some raw }
  | "outputHashAlgo" =>
    let algorithm ← if structured then asName p value else pure s.text
    if algorithm == "blake3" then failAt p "unsupported" "BLAKE3 requires an experimental feature"
    return { acc with algorithm }
  | "outputHashMode" =>
    let mode ← if structured then asName p value else pure s.text
    match mode with
    | "flat" => return { acc with ingestion := .flat }
    | "recursive" | "nar" => return { acc with ingestion := .nar }
    | "git" | "text" => failAt p "unsupported" s!"experimental output hash mode '{mode}'"
    | _ => failAt p "derivation" s!"invalid value '{mode}' for outputHashMode"
  | "outputs" =>
    let names ← if structured then do
        let xs ← asList p value
        xs.toList.mapM fun a => do asName p (← ops.force p a)
      else pure (tokens s.text)
    return { acc with outputs := ← outputsFrom p names }
  | _ => return acc

private def packed (ops : Ops) (p : Pos) (attrs : Environment) : EvalM Environment := do
  let mut fields := #[]
  for (name, value) in attrs do
    let (key, _) ← (ops.render p .toJSON [] (.string name)).run {}
    fields := fields.push (key.text ++ ":" ++ value)
  let json := "{" ++ String.intercalate "," fields.toList ++ "}"
  return ({} : Environment).insert "__json" json

/-- Evaluate the strict attributes in the order used by Nix 2.35.6.
    An output binding may replace an environment variable, so retain
    builder, system and context independently of the masked environment. -/
def collect (ops : Ops) (p : Pos) (input : Value) : EvalM Description := do
  let (attrs, sites) ← fieldsWithSites p input
  let site := fun key => sites.getD key p
  let namePos := site "name"
  let name ← asName namePos (← ops.force namePos (← requireField p attrs "name"))
  unless validName name do failAt namePos "derivation" "invalid derivation name"
  let structured ← flag ops attrs (site "__structuredAttrs") "__structuredAttrs"
  let ignoreNulls ← flag ops attrs (site "__ignoreNulls") "__ignoreNulls"
  let mut acc : Fields := {}
  for (key, a) in attrs do
    if key == "__ignoreNulls" || (structured && key == "__structuredAttrs") then continue
    let pos := site key
    let v ← ops.force pos a
    if ignoreNulls then
      if let .null := v then continue
    acc ← field ops pos acc key v structured
  if acc.builder.isEmpty then failAt (site "builder") "missing" "required attribute 'builder' missing"
  if acc.system.isEmpty then failAt (site "system") "missing" "required attribute 'system' missing"
  -- Nix emits the platform as an unescaped string in ATerm syntax.
  if acc.system.any (fun c => c == '"' || c == '\\' || c.toNat < 32) then
    failAt (site "system") "unsupported" "system contains characters requiring ATerm escaping"
  if name.endsWith ".drv" then failAt namePos "derivation" "derivation names cannot end in .drv"
  let fixed ← match acc.outputHash with
    | none => pure none
    | some raw => do
      unless acc.outputs.toList == ["out"] do
        failAt (site "outputs") "derivation" "a fixed-output derivation requires exactly the output 'out'"
      match FixedOutput.parse raw acc.algorithm acc.ingestion with
      | .error (.invalid msg) => failAt (site "outputHash") "derivation" msg
      | .error (.unsupported msg) => failAt (site "outputHash") "unsupported" msg
      | .ok f =>
        if raw.isEmpty then
          IO.eprintln s!"warning: found empty hash, assuming '{f.algorithm.zeroSRI}'"
        pure (some f)
  for output in acc.outputs do
    if output == "__json" then failAt (site "outputs") "derivation" "output '__json' is reserved"
    let suffix := if output == "out" then name else name ++ "-" ++ output
    unless validName suffix do failAt (site "outputs") "derivation" s!"invalid output path name '{suffix}'"
  unless validName (name ++ ".drv") do failAt namePos "derivation" "derivation file name exceeds 211 bytes"
  if acc.outputs.size > 4096 then failAt (site "outputs") "resource" "more than 4096 derivation outputs"
  let env ← if structured then packed ops p acc.env else pure acc.env
  return {
    name, structured, system := acc.system, builder := acc.builder, args := acc.args,
    outputs := acc.outputs, inputs := acc.inputs, env, fixed }

/-- Describe an evaluated attribute set. Never register or realize paths. -/
def describe (ops : Ops) (p : Pos) (input : Value) : EvalM String := do
  let d ← collect ops p input
  let text := d.json.compress
  checkBytes p text.utf8ByteSize
  return text

end NixLean.Store
