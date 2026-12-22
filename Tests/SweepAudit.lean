import NixLean.Proofs.Sweep

open NixLean.Reuse

#print axioms Sweep.Sound.means
#print axioms Sweep.Sound.ahead
#print axioms Sweep.Sound.step
#print axioms Sweep.Sound.run
#print axioms Sweep.Sound.stop
#print axioms Sweep.Sound.store
#print axioms Sweep.Sound.ends
#print axioms empty_ready
#print axioms demand_links
#print axioms order_exists
#print axioms session_correct
#print axioms session_complete

/-! A list that gets shorter, and a cycle. Both caused defects in the engine. -/

private inductive Work where
  | const (n : Nat)
  /-- Count from `i` up to the length stored at address 0. -/
  | count (i : Nat)
  | copy (a : Nat)
  /-- Read `b` if the value at `c` is zero, and otherwise answer 1. -/
  | guard (c b : Nat)
  deriving DecidableEq

private def run : Work → Code Nat Nat
  | .const n => .done n
  | .count i => .read 0 fun len => if len = i then .done 0 else .read (i + 2) fun n => .done (n + 1)
  | .copy a => .read a .done
  | .guard c b => .read c fun n => if n = 0 then .read b .done else .done 1

/-- Address `i + 1` counts from `i`. Beyond the end that never finishes. -/
private def list (length : Nat) : Program Nat Work Nat where
  run := run
  work
    | 0 => .const length
    | i + 1 => .count i

private def empty : Store Nat Work Nat := ⟨fun _ => none, fun _ => none⟩

/-- Reads come first: the length, then the counts from the last to the first. -/
private def place : Nat → Nat
  | 0 => 0
  | i + 1 => 10 - i

private def shorter : Option (Sweep Nat Work Nat) :=
  (demand (list 3) 9 empty 1).map fun x => (x.2.edit (list 1)).run (list 1) place 9 [0, 4, 3, 2, 1]

-- Counting from 3 and 2 cannot finish any more. Both stay in doubt, and the
-- phase still settles the count from 1 and with it the answer.
example : (shorter.map fun s => ([0, 4, 3, 2, 1].map s.doubt, s.store.current 1)) =
    some ([false, true, true, false, false], some 1) := by decide

/-- Addresses 2 and 3 read each other if address 0 is zero. -/
private def ring (switch : Nat) : Program Nat Work Nat where
  run := run
  work
    | 0 => .const switch
    | 1 => .const 1
    | 2 => .guard 0 3
    | _ => .copy 2

private def closed (s : Sweep Nat Work Nat) : Sweep Nat Work Nat :=
  s.run (ring 0) id 9 [0, 1, 2, 3]

-- The cycle has no value. Both of its addresses stay in doubt.
example : ((demand (ring 5) 9 empty 3).map fun x => [2, 3].map (closed (x.2.edit (ring 0))).doubt) =
    some [true, true] := by decide

/-- Results that agree with their reads, all around the cycle. -/
private def fooled : Sweep Nat Work Nat where
  saved
    | 0 => some ⟨.const 0, [], 0⟩
    | 2 => some ⟨.guard 0 3, [(0, 0), (3, 1)], 1⟩
    | 3 => some ⟨.copy 2, [(2, 1)], 1⟩
    | _ => none
  doubt a := a = 1

-- Every result is honest and every read has the recorded answer.
example : ([0, 2, 3].all fun a => (fooled.saved a).any fun e =>
    replay (run e.work) e.reads = some e.value && e.work = (ring 0).work a &&
      e.reads.all fun r => fooled.store.current r.1 = some r.2) = true := by decide

-- Yet the value does not exist. So `Sound` has to demand an order.
example (place : Nat → Nat) (rest : List Nat) : ¬ fooled.Sound (ring 0) place rest := fun h => by
  have a := (h.reads 2 _ rfl rfl (3, 1) (by decide)).1
  have b := (h.reads 3 _ rfl rfl (2, 1) (by decide)).1
  simp only at a b
  omega
