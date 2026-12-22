import NixLean.Proofs.Reuse

open NixLean.Reuse

#print axioms Fresh.unique
#print axioms fresh_of_replay
#print axioms demand_good
#print axioms reuse_correct
#print axioms reuse_complete
#print axioms reuse_hit

/-! Four versions of one small program. The number of runs shows which
    values were recomputed, and the answers must match a fresh store. -/

private inductive Work where
  | const (n : Nat) | parity (a : Nat) | pick (c x y : Nat) | sum (x y : Nat)
  deriving DecidableEq

private def run : Work → Code Nat Nat
  | .const n => .done n
  | .parity a => .read a fun n => .done (n % 2)
  | .pick c x y => .read c fun n => if n = 0 then .read x .done else .read y .done
  | .sum x y => .read x fun a => .read y fun b => .done (a + b)

private def version (input : Nat) (left : Work := .const 10) : Program Nat Work Nat where
  run := run
  work
    | 0 => .const input
    | 1 => .parity 0
    | 2 => left
    | 3 => .const 20
    | 4 => .pick 1 2 3
    | 5 => .sum 4 4
    | _ => .const 0

private def empty : Store Nat Work Nat := ⟨fun _ => none, fun _ => none⟩

private def after (p : Program Nat Work Nat) (s : Store Nat Work Nat) : Option (Nat × Store Nat Work Nat) :=
  demand p 9 s.reopen 5

-- An even input selects address 2. Address 3 is never demanded.
example : ((after (version 4) empty).map fun x => (x.1, (x.2.saved 3).isNone)) = some (20, true) := by decide
-- The input changes and its parity does not, so the change stops at address 1.
example : ((after (version 4) empty).bind fun x => (after (version 6) x.2).map fun y =>
    (y.1, y.2.current 1, (y.2.saved 3).isNone)) = some (20, some 0, true) := by decide
-- An odd input demands a different address, unknown until then.
example : ((after (version 4) empty).bind fun x => (after (version 7) x.2).map fun y =>
    (y.1, y.2.current 2)) = some (40, none) := by decide
-- Edit the selected definition.
example : ((after (version 4) empty).bind fun x => (after (version 4 (.sum 3 3)) x.2).map (·.1)) = some 80 := by decide
