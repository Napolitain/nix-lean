import NixLean.VM.Bytecode

namespace NixLean.VM
open Core

abbrev Slots := Array (Thunk Outcome)
abbrev Stack := List Scalar
abbrev Result := Except Diagnostic Stack

def malformed (message : String) : Diagnostic :=
  ⟨"other", s!"invalid scalar bytecode ({message})", {}⟩

def finish : Result → Outcome
  | .ok [value] => .ok value
  | .ok _ => .error (malformed "expected a single result")
  | .error err => .error err

/-- One successful block pushes a value. The generated code is acyclic.
    Recursion is structural on code, including inside delayed producers.
    A thunk keeps the old lexical slots and never the caller's stack. -/
def run : Code → Slots → Stack → Result
  | .halt, _, stack => .ok stack
  | .fail err, _, _ => .error err
  | .push v next, slots, stack => run next slots (v :: stack)
  | .load i next, slots, stack =>
    match slots[i]? with
    | none => .error (malformed "missing lexical slot")
    | some cell =>
      match cell.get with
      | .error err => .error err
      | .ok v => run next slots (v :: stack)
  | .unary p op next, slots, stack =>
    match stack with
    | [] => .error (malformed "unary underflow")
    | a :: rest =>
      match Core.unary p op a with
      | .error err => .error err
      | .ok v => run next slots (v :: rest)
  | .binary p op next, slots, stack =>
    match stack with
    | b :: a :: rest =>
      match Core.binary p op a b with
      | .error err => .error err
      | .ok v => run next slots (v :: rest)
    | _ => .error (malformed "binary underflow")
  | .branch p yes no next, slots, stack =>
    match stack with
    | [] => .error (malformed "branch underflow")
    | .bool b :: rest =>
      match (if b then run yes slots rest else run no slots rest) with
      | .error err => .error err
      | .ok values => run next slots values
    | _ :: _ => .error (typeError p "expected a Boolean condition")
  | .bind rhs body next, slots, stack =>
    let cell := Thunk.mk fun _ => finish (run rhs slots [])
    match run body (slots.push cell) stack with
    | .error err => .error err
    | .ok values => run next slots values

def execute (code : Code) : Outcome := finish (run code #[] [])

end NixLean.VM
