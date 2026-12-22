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

/-- The escape sequence of a character that cannot stand for itself. -/
@[inline] def escape? (c : Char) : Option String :=
  match c with
  | '"' => some "\\\""
  | '\\' => some "\\\\"
  | '\n' => some "\\n"
  | '\r' => some "\\r"
  | '\t' => some "\\t"
  | _ => none

/-- Copy the text from `start` in runs of ordinary characters. -/
def literalFrom (text : String) (start p : text.Pos) (result : String) : String :=
  if h : p = text.endPos then result ++ text.extract start p
  else match escape? (p.get h) with
    | none => literalFrom text start (p.next h) result
    | some code => literalFrom text (p.next h) (p.next h) (result ++ text.extract start p ++ code)
termination_by p

def literalFast (text : String) : String :=
  (literalFrom text text.startPos text.startPos "\"").push '"'

private def add (result : String) (c : Char) : String :=
  match escape? c with
  | none => result.push c
  | some code => result ++ code

private theorem literal_fold (text : String) :
    literal text = (text.toList.foldl add "\"").push '"' := by
  have loop : literal text = Id.run (do
      let result ← forIn text "\"" fun c r => pure (.yield (add r c))
      return result.push '"') := by
    unfold literal
    refine congrArg (fun f => Id.run (forIn text "\"" f >>= fun r => pure (r.push '"'))) ?_
    funext c r
    unfold add escape?
    split <;> first | rfl | simp_all
  rw [loop, String.forIn_eq_forIn_toList, List.forIn_pure_yield_eq_foldl]
  rfl

private theorem prefix_extract {text : String} {start p : text.Pos} (le : start ≤ p) :
    (text.sliceTo start).copy ++ text.extract start p = (text.sliceTo p).copy := by
  rw [← String.toByteArray_inj, String.toByteArray_append, String.copy_toByteArray_sliceTo,
    String.copy_toByteArray_sliceTo, String.extract_eq_copy_slice _ _ le, String.toByteArray_copy_slice,
    ByteArray.extract_append_extract]
  have : start.offset.byteIdx ≤ p.offset.byteIdx := le
  simp [Nat.max_eq_right this]

private theorem extract_next {text : String} {start p : text.Pos} (le : start ≤ p) (h : p ≠ text.endPos) :
    text.extract start (p.next h) = (text.extract start p).push (p.get h) := by
  have next : (text.sliceTo (p.next h)).copy = (text.sliceTo p).copy ++ String.singleton (p.get h) :=
    (p.next h).splits.eq_left (p.splits_next h)
  rw [← prefix_extract (String.Pos.le_trans le (String.Pos.le_of_lt String.Pos.lt_next)), ← prefix_extract le,
    String.append_assoc, String.append_right_inj] at next
  rw [next, String.append_singleton]

private theorem extract_self {text : String} (p : text.Pos) : text.extract p p = "" := by
  rw [String.extract_eq_copy_slice p p (String.Pos.le_refl _), String.copy_slice_self]

private theorem literalFrom_eq (text : String) (start p : text.Pos) (result left right : String)
    (le : start ≤ p) (at' : p.Splits left right) :
    literalFrom text start p result = right.toList.foldl add (result ++ text.extract start p) := by
  induction start, p, result using literalFrom.induct (text := text) generalizing left right with
  | case1 start result =>
    obtain ⟨rfl, rfl⟩ := String.splits_endPos_iff.mp at'
    rw [literalFrom, dite_eq_left rfl]
    rfl
  | case2 start p result h plain ih =>
    obtain ⟨rfl⟩ : right = String.singleton (p.get h) ++ (text.sliceFrom (p.next h)).copy :=
      at'.eq_right (p.splits_next_right h)
    rw [literalFrom, dite_eq_right h]
    simp only [plain]
    rw [ih _ _ (String.Pos.le_trans le (String.Pos.le_of_lt String.Pos.lt_next)) (p.splits_next h), extract_next le h]
    simp [add, plain, ← String.append_singleton, String.append_assoc]
  | case3 start p result h code special ih =>
    obtain ⟨rfl⟩ : right = String.singleton (p.get h) ++ (text.sliceFrom (p.next h)).copy :=
      at'.eq_right (p.splits_next_right h)
    rw [literalFrom, dite_eq_right h]
    simp only [special]
    rw [ih _ _ (String.Pos.le_refl _) (p.splits_next h), extract_self]
    simp [add, special]

/-- Copying runs gives the same text as appending one character at a time. -/
@[csimp] theorem literal_eq_fast : @literal = @literalFast := by
  funext text
  rw [literal_fold, literalFast,
    literalFrom_eq _ _ _ _ _ _ (String.Pos.le_refl _) (String.splits_startPos text), extract_self,
    String.append_empty]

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
