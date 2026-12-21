import NixLean.Runtime.StringContext
import NixLean.Store.Fixed
import NixLean.Runtime.JsonOutput

namespace NixLean.Store

abbrev Names := Std.TreeSet String
abbrev Environment := Std.TreeMap String String

/-- Only references directly expressible without traversing the store.
    A derivation file can occur as both an opaque source and a producer. -/
structure Inputs where
  sources : Names := {}
  producers : Std.TreeMap String Names := {}
  deriving Inhabited

def Inputs.addSource (r : Inputs) (path : String) : Inputs :=
  { r with sources := r.sources.insert path }

def Inputs.addOutput (r : Inputs) (path output : String) : Inputs :=
  { r with producers := r.producers.insert path ((r.producers.getD path {}).insert output) }

/-- Project a string's dependencies onto direct references. A deep
    dependency requires a closure query and must never disappear silently. -/
def Inputs.record (r : Inputs) : List Dependency → Option Inputs
  | [] => some r
  | .path path :: rest => (r.addSource path).record rest
  | .output path name :: rest => (r.addOutput path name).record rest
  | .allOutputs _ :: _ => none

def Inputs.references (r : Inputs) : Names :=
  r.producers.keys.foldl (fun paths key => paths.insert key) r.sources

/-- Empty output environment variables in the masked, input-addressed form.
    All other bindings retain their actual coerced values. -/
def maskEnv (env : Environment) (outputs : List String) : Environment :=
  outputs.foldl (fun m name => m.insert name "") env

structure Description where
  name : String
  system : String
  builder : String
  args : Array String
  outputs : Names
  env : Environment
  inputs : Inputs
  structured : Bool
  fixed : Option FixedOutput := none

/-- Nix 2.35.6 ATerm string escaping differs from both JSON and Nix source. -/
def literal (text : String) : String := Id.run do
  let mut result := "\""
  for c in text do
    match c with
    | '"' => result := result ++ "\\\""
    | '\\' => result := result ++ "\\\\"
    | '\n' => result := result ++ "\\n"
    | '\r' => result := result ++ "\\r"
    | '\t' => result := result ++ "\\t"
    | _ => result := result.push c
  return result.push '"'

private def vector (xs : List String) : String :=
  "[" ++ String.intercalate "," xs ++ "]"

private def pair (key rhs : String) : String :=
  "(" ++ literal key ++ "," ++ rhs ++ ")"

private def serialize (d : Description) (paths : Environment) : String :=
  let (method, hash) := match d.fixed with
    | none => ("", "")
    | some f => (f.tag, f.hash)
  let ports := paths.toList.map fun (name, path) =>
    pair name (String.intercalate "," [literal path, literal method, literal hash])
  let producers := d.inputs.producers.toList.map fun (path, names) =>
    pair path (vector (names.toList.map literal))
  let env := (d.env ∪ paths).toList.map fun (key, value) => pair key (literal value)
  "Derive(" ++ String.intercalate "," [
    vector ports, vector producers, vector (d.inputs.sources.toList.map literal),
    literal d.system, literal d.builder, vector (d.args.toList.map literal), vector env] ++ ")"

/-- Corresponds to Derivation::unparse(store, true, nullptr). Producer keys
    are paths here. Replacing those paths with recursive derivation hashes
    is a separate operation which requires access to the producer graph. -/
def Description.maskedATerm (d : Description) : String :=
  serialize d (maskEnv {} d.outputs.toList)

def Description.unmaskedATerm (d : Description) (paths : Environment) : Except String String := do
  unless paths.keys == d.outputs.toList && paths.values.all (!·.isEmpty) do
    throw "expected a nonempty path for every output"
  return serialize d paths

def Description.jsonFields (d : Description) : List (String × Json) :=
  let outputs := d.outputs.toList
  let producers := d.inputs.producers.toList.map fun (path, names) => (path, toJson names.toList)
  let env := (maskEnv d.env outputs).toList.map fun (name, value) => (name, toJson value)
  let addressing := if d.fixed.isSome then "fixed-output" else "input-addressed"
  let fields := [
    ("schema", toJson "nixlean.derivation-description.v1"),
    ("addressing", toJson addressing),
    ("name", toJson d.name), ("system", toJson d.system), ("builder", toJson d.builder),
    ("args", toJson d.args), ("outputs", toJson outputs), ("env", Json.mkObj env),
    ("structuredAttrs", toJson d.structured),
    ("inputSrcs", toJson d.inputs.sources.toList), ("inputDrvs", Json.mkObj producers),
    ("references", toJson d.inputs.references.toList), ("maskedATerm", toJson d.maskedATerm)]
  match d.fixed with
  | none => fields
  | some f =>
    let method := if f.method == .nar then "nar" else "flat"
    let details := Json.mkObj [("method", toJson method), ("algorithm", toJson f.algorithm.label),
      ("hash", toJson f.hash)]
    ("fixedOutput", details) :: fields

def Description.json (d : Description) : Json := Json.mkObj d.jsonFields

end NixLean.Store
