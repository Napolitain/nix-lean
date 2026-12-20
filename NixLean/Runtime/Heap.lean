import Std

namespace NixLean.Heap

abbrev Addr := Nat

/-- A reservation for a recursive environment is filled before the body runs.
    Only suspended cells enter the evaluation protocol. -/
inductive Cell (Task Value Error : Type) where
  | reserved
  | suspended (work : Task)
  | evaluating
  | evaluated (result : Except Error Value)
  deriving Inhabited

inductive Demand (Task Value Error : Type) where
  | run (work : Task)
  | cached (result : Except Error Value)
  | reentry
  | invalid

def inspect : Cell τ ν ε → Demand τ ν ε
  | .reserved => .invalid
  | .suspended t => .run t
  | .evaluating => .reentry
  | .evaluated result => .cached result

def write (h : Array (Cell τ ν ε)) (a : Addr) (v : Cell τ ν ε) : Array (Cell τ ν ε) :=
  h.setIfInBounds a v

/-- Resource exhaustion may be retried under a new budget. Language
    exceptions, like values, complete a thunk for the lifetime of the heap. -/
def complete (retry : ε → Bool) (t : τ) (out : Except ε ν) : Cell τ ν ε :=
  match out with
  | .error e => if retry e then .suspended t else .evaluated out
  | .ok _ => .evaluated out

end NixLean.Heap
