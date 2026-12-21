/-!
One recursive slot, independent of the runtime heap. Direct aliases
denote the same slot. A closure may ignore another binding, its formal.
Observing a view is separate from demanding a finite prefix of it.
-/
namespace NixLean.Recursive

/-- `x = x`, `x = [ x ]`, and `x = y: x` with a distinct formal. -/
inductive Producer where
  | self | singleton | constant
  deriving DecidableEq, Repr

inductive View where
  | recursion | list | function
  deriving DecidableEq, Repr

def meaning : Producer → View
  | .self => .recursion
  | .singleton => .list
  | .constant => .function

/-- Finite observations of a productive cycle. A list has itself as its
    only element. The constant function returns itself for any argument. -/
inductive Observe : View → Nat → View → Prop where
  | stop (v) : Observe v 0 v
  | head : Observe .list n v → Observe .list (n+1) v
  | call : Observe .function n v → Observe .function (n+1) v

/-- A finite execution budget is external to the language view. -/
inductive Reply where
  | answer (v : View)
  | beforeDemand | beforeBody | beforeRead | noSteps
  deriving DecidableEq, Repr

/-- Events exposed by one demand, independent of any concrete heap layout. -/
inductive Event where
  | refused | hit | retry | retryRead | settle
  deriving DecidableEq, Repr

structure Ledger where
  cached : Bool := false
  starts : Nat := 0
  reads : Nat := 0
  visits : Nat := 0
  deriving Repr

def Ledger.record (l : Ledger) : Event → Ledger
  | .refused => l
  | .hit => {l with reads := l.reads + 1}
  | .retry => {l with starts := l.starts + 1}
  | .retryRead => {l with starts := l.starts + 1, visits := l.visits + 1}
  | .settle => {l with cached := true, starts := l.starts + 1, visits := l.visits + 1}

/-- Depth counts remaining operation boundaries. A direct self reference
    must cross a further boundary to inspect its own active slot. -/
def request (kind : Producer) (cached room : Bool) (depth : Nat) : Reply × Event :=
  match depth with
  | 0 => (.beforeDemand, .refused)
  | n+1 =>
    if cached then (.answer (meaning kind), .hit)
    else if n = 0 then (.beforeBody, .retry)
    else if !room then (.noSteps, .retry)
    else if n = 1 ∧ kind = .self then (.beforeRead, .retryRead)
    else (.answer (meaning kind), .settle)

/-- A client may catch a diagnostic and make a later request. The depth
    allowance may vary between requests. The step allowance is cumulative. -/
def predict (kind : Producer) (steps : Nat) (l : Ledger) :
    List Nat → List Reply × Ledger
  | [] => ([], l)
  | depth :: rest =>
    let (answer, event) := request kind l.cached (decide (l.visits < steps)) depth
    let (answers, final) := predict kind steps (l.record event) rest
    (answer :: answers, final)

end NixLean.Recursive
