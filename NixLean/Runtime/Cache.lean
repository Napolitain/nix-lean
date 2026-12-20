import NixLean.Semantics.Scalar

/-!
Pure, in-memory reuse for terminating scalar terms. The caller supplies
already-materialized input observations. Looking up an input never runs
a suspended expression or performs IO.
-/

namespace NixLean.Cache
open Core

/-- The first binding of a name shadows all later bindings. -/
abbrev Inputs := List (String × Outcome)

/-- Missing is distinct from a binding that itself raises an error. -/
abbrev Snapshot := List (String × Option Outcome)

def environment (inputs : Inputs) : Env :=
  inputs.map fun (name, value) => (name, fun _ => value)

def occurrences : Term → List String
  | .literal _ | .fail _ => []
  | .var _ x => [x]
  | .unary _ _ a => occurrences a
  | .binary _ _ l r => occurrences l ++ occurrences r
  | .branch _ c y n => occurrences c ++ occurrences y ++ occurrences n
  | .let1 x r b => occurrences r ++ (occurrences b).filter (· != x)

def dependencies (term : Term) : List String := (occurrences term).eraseDups

def snapshot (term : Term) (inputs : Inputs) : Snapshot :=
  (dependencies term).map fun x => (x, inputs.lookup x)

/-- Compare full observations, including the location of an input failure. -/
def same : Option Outcome → Option Outcome → Bool
  | none, none => true
  | some (.ok x), some (.ok y) => decide (x = y)
  | some (.error a), some (.error b) =>
    a.category == b.category && a.message == b.message &&
    a.pos.source == b.pos.source && a.pos.line == b.pos.line && a.pos.column == b.pos.column
  | _, _ => false

def matchesInputs (saved : Snapshot) (inputs : Inputs) : Bool :=
  saved.all fun (x, value) => same value (inputs.lookup x)

/-- Validity for one specific environment, with no reference to a reuse decision. -/
def ValidAt (term : Term) (saved : Snapshot) (answer : Outcome) (inputs : Inputs) : Prop :=
  saved = snapshot term inputs ∧ answer = eval term (environment inputs)

/-- The type index is the complete term, including positions. Evidence of
    origin lives in Prop, so it requires no runtime copy of prior inputs. -/
structure Entry (term : Term) where
  saved : Snapshot
  answer : Outcome
  origin : ∃ prior, ValidAt term saved answer prior

def Entry.current {term : Term} (entry : Entry term) (inputs : Inputs) : Prop :=
  ValidAt term entry.saved entry.answer inputs

def create (term : Term) (inputs : Inputs) : Entry term where
  saved := snapshot term inputs
  answer := eval term (environment inputs)
  origin := ⟨inputs, rfl, rfl⟩

structure Update (term : Term) where
  entry : Entry term
  hit : Bool

/-- On a hit, keep the same entry. Only the miss path constructs an
    environment, walks the term and evaluates the expression. -/
def refresh (term : Term) (prior : Option (Entry term)) (inputs : Inputs) : Update term :=
  match prior with
  | some entry =>
    if matchesInputs entry.saved inputs then ⟨entry, true⟩ else ⟨create term inputs, false⟩
  | none => ⟨create term inputs, false⟩

/-- Package different term indices together without discarding key identity. -/
structure Item where
  term : Term
  update : Update term

def start (terms : List Term) (inputs : Inputs) : List Item :=
  terms.map fun term => ⟨term, refresh term none inputs⟩

def refreshBatch (items : List Item) (inputs : Inputs) : List Item :=
  items.map fun item => ⟨item.term, refresh item.term (some item.update.entry) inputs⟩

def answers (items : List Item) : List Outcome :=
  items.map (·.update.entry.answer)

def hits (items : List Item) : List Bool :=
  items.map (·.update.hit)

end NixLean.Cache
