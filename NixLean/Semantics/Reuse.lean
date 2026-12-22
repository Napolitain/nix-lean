import Std

/-! Reusing results of lazy values between evaluations. A value is named by
    an address. Its work is data that can be compared, and running the work
    reads other addresses one at a time. The next read may depend on every
    answer so far, so the set of dependencies is only known afterwards. -/
namespace NixLean.Reuse

/-- One step of a computation. Failures are ordinary answers in `V`. -/
inductive Code (A V : Type) where
  | done (value : V)
  | read (address : A) (next : V → Code A V)

abbrev Reads (A V : Type) := List (A × V)

/-- What one version of the inputs means: the work of each address. -/
structure Program (A W V : Type) where
  work : A → W
  run : W → Code A V

/-- Evaluation from scratch. It records each read with its answer. -/
inductive Fresh {A W V : Type} (p : Program A W V) : Code A V → Reads A V → V → Prop where
  | done : Fresh p (.done v) [] v
  | read : Fresh p (p.run (p.work a)) inner v → Fresh p (next v) rest r →
      Fresh p (.read a next) ((a, v) :: rest) r

/-- The meaning of an address in one version. -/
def Program.Means {A W V : Type} (p : Program A W V) (a : A) (v : V) : Prop :=
  ∃ reads, Fresh p (p.run (p.work a)) reads v

/-- A saved result. Nothing here refers to the version that produced it. -/
structure Entry (A W V : Type) where
  work : W
  reads : Reads A V
  value : V

/-- Follow recorded answers through a computation. -/
def replay {A V : Type} [DecidableEq A] : Code A V → Reads A V → Option V
  | .done v, [] => some v
  | .read a next, (b, v) :: rest => if a = b then replay (next v) rest else none
  | _, _ => none

/-- The only condition on a saved result. It is a fact about the entry
    alone: its work, given its recorded answers, produces its value. -/
def Entry.Honest {A W V : Type} [DecidableEq A] (run : W → Code A V) (e : Entry A W V) : Prop :=
  replay (run e.work) e.reads = some e.value

/-- Saved results, and the values already established in this version. -/
structure Store (A W V : Type) where
  saved : A → Option (Entry A W V)
  current : A → Option V

section Algorithm
variable {A W V : Type} [DecidableEq A] [DecidableEq W] [DecidableEq V]

def Store.finish (s : Store A W V) (a : A) (e : Entry A W V) : Store A W V where
  saved b := if b = a then some e else s.saved b
  current b := if b = a then some e.value else s.current b

/-- Answers of recorded reads, demanded in their original order. Stop at the
    first change: later reads may not be demanded in the new version. -/
def check (demand : Store A W V → A → Option (V × Store A W V)) :
    Store A W V → Reads A V → Option (Bool × Store A W V)
  | s, [] => some (true, s)
  | s, (a, old) :: rest => do
    let (new, s) ← demand s a
    if new = old then check demand s rest else return (false, s)

/-- Run a computation, demanding each read. Fuel bounds the reads of one
    computation separately from the nesting depth. -/
def execute (demand : Store A W V → A → Option (V × Store A W V)) :
    Nat → Store A W V → Code A V → Option (V × Reads A V × Store A W V)
  | _, s, .done v => some (v, [], s)
  | 0, _, .read .. => none
  | n + 1, s, .read a next => do
    let (v, s) ← demand s a
    let (r, reads, s) ← execute demand n s (next v)
    return (r, (a, v) :: reads, s)

/-- The value of an address in the new version. Reuse a saved result if its
    work is unchanged and every recorded read still has the same answer. A
    recomputed value that comes out equal stops the change from spreading. -/
def demand (p : Program A W V) : Nat → Store A W V → A → Option (V × Store A W V)
  | 0, _, _ => none
  | n + 1, s, a =>
    match s.current a with
    | some v => some (v, s)
    | none =>
      let rerun (s : Store A W V) : Option (V × Store A W V) := do
        let (v, reads, s) ← execute (demand p n) n s (p.run (p.work a))
        return (v, s.finish a ⟨p.work a, reads, v⟩)
      match s.saved a with
      | none => rerun s
      | some e =>
        if e.work = p.work a then do
          let (same, s) ← check (demand p n) s e.reads
          if same then return (e.value, s.finish a e) else rerun s
        else rerun s

end Algorithm
end NixLean.Reuse
