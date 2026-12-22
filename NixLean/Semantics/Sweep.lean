import NixLean.Semantics.Reuse

/-! The bottom-up phase of reuse. Before the outer value is demanded, saved
    results are settled in the order of the previous version, reads before
    readers. A value is only looked at if something it read has changed. -/
namespace NixLean.Reuse

/-- Saved results, and which of them are in doubt. A result that is not in
    doubt is used without looking at its reads again. -/
structure Sweep (A W V : Type) where
  saved : A → Option (Entry A W V)
  doubt : A → Bool

section Algorithm
variable {A W V : Type} [DecidableEq A] [DecidableEq W] [DecidableEq V]

/-- Whoever recorded a read of `a` is in doubt. -/
def Sweep.markReaders (s : Sweep A W V) (a : A) : Sweep A W V where
  saved := s.saved
  doubt b := s.doubt b || match s.saved b with
    | some e => e.reads.any (·.1 = a)
    | none => false

def Sweep.settle (s : Sweep A W V) (a : A) (e : Entry A W V) : Sweep A W V where
  saved b := if b = a then some e else s.saved b
  doubt b := if b = a then false else s.doubt b

/-- Answers that the value at `a` may use: settled ones that come before it. -/
def Sweep.known (s : Sweep A W V) (place : A → Nat) (a b : A) : Option V :=
  if s.doubt b = false ∧ place b < place a then (s.saved b).map (·.value) else none

/-- Run a computation on known answers only. -/
def follow (known : A → Option V) : Nat → Code A V → Option (V × Reads A V)
  | _, .done v => some (v, [])
  | 0, .read .. => none
  | n + 1, .read a next => do
    let v ← known a
    let (r, reads) ← follow known n (next v)
    return (r, (a, v) :: reads)

/-- Settle one address. If its run needs an answer that is not known, or too
    many steps, the address stays in doubt and so do its readers. A new result
    equal to the old one leaves the readers alone. -/
def Sweep.step (p : Program A W V) (place : A → Nat) (fuel : Nat) (s : Sweep A W V) (a : A) :
    Sweep A W V :=
  if s.doubt a then
    match s.saved a with
    | none => s
    | some e =>
      if e.work = p.work a ∧ ∀ r ∈ e.reads, s.known place a r.1 = some r.2 then s.settle a e
      else match follow (s.known place a) fuel (p.run (p.work a)) with
        | none => s.markReaders a
        | some (v, reads) =>
          let s' := s.settle a ⟨p.work a, reads, v⟩
          if v = e.value then s' else s'.markReaders a
  else s

def Sweep.run (p : Program A W V) (place : A → Nat) (fuel : Nat) (s : Sweep A W V) (order : List A) :
    Sweep A W V :=
  order.foldl (Sweep.step p place fuel) s

/-- Start the top-down phase. Every result that is not in doubt is current. -/
def Sweep.store (s : Sweep A W V) : Store A W V where
  saved := s.saved
  current a := if s.doubt a then none else (s.saved a).map (·.value)

/-- Continue with a new version. What the last answer did not establish stays
    in doubt, and so does every address whose work changes. -/
def Store.edit (s : Store A W V) (p : Program A W V) : Sweep A W V where
  saved := s.saved
  doubt a := match s.saved a, s.current a with
    | some e, some _ => decide (e.work ≠ p.work a)
    | _, _ => true

end Algorithm
end NixLean.Reuse
