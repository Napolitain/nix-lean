import NixLean.Semantics.Recursive

/-! Any finite sequence of demands on a finite family of recursive slots. -/
namespace NixLean.Recursive.Interleave

/-- Each slot has a local cache bit. The visit budget and counters are
    shared, so a failed read in one slot can prevent a sibling's progress. -/
structure Log (n : Nat) where
  cached : Fin n → Bool := fun _ => false
  starts : Nat := 0
  reads : Nat := 0
  visits : Nat := 0

variable {n : Nat}

def Log.entry (l : Log n) (i : Fin n) : Ledger :=
  ⟨l.cached i, l.starts, l.reads, l.visits⟩

def Log.update (l : Log n) (i : Fin n) (event : Event) : Log n :=
  let r := (l.entry i).record event
  ⟨fun j => if i = j then r.cached else l.cached j, r.starts, r.reads, r.visits⟩

abbrev Request (n : Nat) := Fin n × Nat
abbrev Response (n : Nat) := Fin n × Reply

/-- The selected slot and the depth granted to this request form the
    schedule. Cache hits consume no expression steps, even after the
    shared expression budget has been exhausted. -/
def predict (kinds : Fin n → Producer) (steps : Nat) (l : Log n) :
    List (Request n) → List (Response n) × Log n
  | [] => ([], l)
  | (i, depth) :: tail =>
    let (answer, event) := request (kinds i) (l.cached i) (decide (l.visits < steps)) depth
    let (answers, final) := predict kinds steps (l.update i event) tail
    ((i, answer) :: answers, final)

end NixLean.Recursive.Interleave
