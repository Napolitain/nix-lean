import NixLean.Store.Description

namespace NixLean.Store

open NixLean.Runtime

/-- A plan contains computed names and bytes only. No path is registered. -/
structure Plan where
  description : Description
  drvPath : String
  outputPaths : Environment
  aterm : String
  moduloHash : String

abbrev SHA256 := ByteArray → ByteArray

abbrev ProducerTable := Std.TreeMap String (String × Bool)

/-- Fixed producers provide the digest for their one named output. -/
def Plan.producer (result : Plan) : String × Bool :=
  (result.moduloHash, result.description.fixed.isSome)

private def hexDigits := "0123456789abcdef".toList.toArray
private def nixDigits := "0123456789abcdfghijklmnpqrsvwxyz".toList.toArray

private def digest (sha256 : SHA256) (input : ByteArray) : Except String ByteArray := do
  let bytes := sha256 input
  unless bytes.size == 32 do throw "SHA-256 provider returned an invalid digest length"
  return bytes

def hexBytes (sha256 : SHA256) (input : ByteArray) : Except String String := do
  let bytes ← digest sha256 input
  let mut result := ""
  for b in bytes do
    let some hi := hexDigits[b.toNat / 16]? | throw "invalid hexadecimal digit"
    let some lo := hexDigits[b.toNat % 16]? | throw "invalid hexadecimal digit"
    result := (result.push hi).push lo
  return result

def hexDigest (sha256 : SHA256) (text : String) : Except String String :=
  hexBytes sha256 text.toUTF8

/-- Nix32 emits the most significant digit first over little-endian bytes.
    A five-bit group spans at most two consecutive bytes. -/
def encode32 (bytes : ByteArray) : String := Id.run do
  let count := (bytes.size * 8 + 4) / 5
  let mut result := ""
  for i in [:count] do
    let bit := 5 * (count - 1 - i)
    let j := bit / 8
    let lo := (bytes[j]?.getD 0).toNat
    let hi := (bytes[j + 1]?.getD 0).toNat
    let k := ((lo + 256 * hi) >>> (bit % 8)) % 32
    have hk : k < nixDigits.size := Nat.mod_lt _ (by decide : 0 < 32)
    result := result.push nixDigits[k]
  return result

/-- Compress the digest to 20 bytes before computing its 32-digit name. -/
private def storeHash (sha256 : SHA256) (payload : String) : Except String String := do
  let bytes ← digest sha256 payload.toUTF8
  let mut compact := ByteArray.emptyWithCapacity 20
  for j in [:20] do
    let some low := bytes[j]? | throw "invalid store digest"
    let high := bytes[j + 20]?.getD 0
    compact := compact.push (low ^^^ high)
  return encode32 compact

def pathFor (sha256 : SHA256) (kind fingerprint suffix : String) : Except String String := do
  unless validName suffix do throw "invalid store path name"
  unless fingerprint.length == 64 && fingerprint.all hexDigits.contains do
    throw "invalid SHA-256 fingerprint"
  let payload := kind ++ ":sha256:" ++ fingerprint ++ ":" ++ storeDir ++ ":" ++ suffix
  let hash ← storeHash sha256 payload
  return storeDir ++ "/" ++ hash ++ "-" ++ suffix

/-- Known hashes come only from previously computed plans. Input-addressed
    producers contribute unmasked term digests. Fixed producers contribute
    the digest for "out". Equal keys combine all requested output names. -/
private def substitute (d : Description) (known : ProducerTable) : Except String Description := do
  let mut producers : Std.TreeMap String Names := {}
  for (path, names) in d.inputs.producers do
    let some (key, fixed) := known.get? path | throw "no read-only plan for an input derivation"
    if fixed && names.toList != ["out"] then throw "unknown output of a fixed-output derivation"
    unless key.length == 64 && key.all (fun c => hexDigits.contains c) do
      throw "invalid input derivation hash"
    let entries := producers.getD key {}
    producers := producers.insert key (entries ∪ names)
  return { d with inputs := { d.inputs with producers } }

def fixedPath (sha256 : SHA256) (f : FixedOutput) (name : String) : Except String String := do
  unless f.canonical do throw "invalid fixed-output digest"
  if f.method == .nar && f.algorithm == .sha256 then
    pathFor sha256 "source" f.hash name
  else
    let fingerprint ← hexDigest sha256 ("fixed:out:" ++ f.tag ++ ":" ++ f.hash ++ ":")
    pathFor sha256 "output:out" fingerprint name

/-- Pure read-only analogue of Nix 2.35.6's fillInOutputPaths,
    computeStorePath and hashDerivationModulo. -/
def Description.planUsing (d : Description) (sha256 : SHA256) (known : ProducerTable) :
    Except String Plan := do
  let substituted ← substitute d known
  let paths ← (match d.fixed with
    | none => do
      let fingerprint ← hexDigest sha256 substituted.maskedATerm
      let mut paths : Environment := {}
      for name in d.outputs do
        let suffix := if name == "out" then d.name else d.name ++ "-" ++ name
        paths := paths.insert name (← pathFor sha256 ("output:" ++ name) fingerprint suffix)
      pure paths
    | some f => do
      let path ← fixedPath sha256 f d.name
      pure (({} : Environment).insert "out" path))
  let aterm ← d.unmaskedATerm paths
  let kind := String.intercalate ":" ("text" :: d.inputs.references.toList)
  let content ← hexDigest sha256 aterm
  let drvPath ← pathFor sha256 kind content (d.name ++ ".drv")
  let moduloHash ← (match d.fixed with
    | some f => do
      let some out := paths.get? "out" | throw "fixed-output derivation lacks 'out'"
      hexDigest sha256 ("fixed:out:" ++ f.tag ++ ":" ++ f.hash ++ ":" ++ out)
    | none => do
      if d.inputs.producers.isEmpty then pure content
      else hexDigest sha256 (← substituted.unmaskedATerm paths))
  return { description := d, drvPath, outputPaths := paths, aterm, moduloHash }

def Description.plan (d : Description) (sha256 : SHA256) : Except String Plan :=
  d.planUsing sha256 {}

def Plan.json (result : Plan) : Json :=
  let paths := result.outputPaths.toList.map fun (name, value) => (name, toJson value)
  Json.mkObj ([("drvPath", toJson result.drvPath), ("outputPaths", Json.mkObj paths),
    ("aterm", toJson result.aterm), ("registered", toJson false)] ++ result.description.jsonFields)

/-- Read the producer table after evaluating all fields, since demanding an
    argument may have evaluated a new producer in the same machine. -/
def checkedPlan (sha256 : SHA256) (ops : Ops) (p : Pos) (input : Value)
    (known : EvalM ProducerTable := pure {}) : EvalM Plan := do
  let d ← collect ops p input
  let available ← known
  for (path, names) in d.inputs.producers do
    let some (_, fixed) := available.get? path
      | failAt p "unsupported" "an input derivation has no known read-only plan"
    if fixed && names.toList != ["out"] then
      failAt p "derivation" "no hash for a requested fixed-output derivation output"
  match d.planUsing sha256 available with
  | .error msg => failAt p "internal" msg
  | .ok result => return result

def plan (sha256 : SHA256) (ops : Ops) (p : Pos) (input : Value)
    (known : EvalM ProducerTable := pure {}) : EvalM String := do
  let result ← checkedPlan sha256 ops p input known
  let text := result.json.compress
  checkBytes p text.utf8ByteSize
  return text

end NixLean.Store
