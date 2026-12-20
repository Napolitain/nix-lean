import NixLean.Eval.Interpreter
import NixLean.Proofs.Scalar
import NixLean.Semantics.Surface

/-!
Comparison between the actual arithmetic in the reference evaluator and the
checked scalar specification. The interpreter stores integers as `Int` while
the scalar language stores `Int64`. No floating-point rule is used here.
-/
namespace NixLean.Interpreter
open NixLean.Runtime

def value : Core.Scalar → Value
  | .int i => .int i.toInt
  | .bool b => .bool b
  | .str text => .string text
  | .null => .null

def observe : Core.Outcome → Except Diagnostic Value
  | .ok v => .ok (value v)
  | .error d => .error d

theorem range_iff (i : Int) :
    inIntRange i ↔ -(2^63) ≤ i ∧ i < 2^63 := by
  simp [inIntRange]
  omega

/-- Every mathematical intermediate is either the very same integer in
    both representations or the very same overflow diagnostic. -/
theorem checkedInt_correct (p : Pos) (i : Int) :
    checkedInt p i = ofExcept (observe (Core.checked p i)) := by
  by_cases h : inIntRange i
  · have ⟨hl, hu⟩ := (range_iff i).mp h
    rw [Core.checked, ite_eq_left (And.intro hl hu), observe, value, Int64.toInt_ofInt_of_le hl hu]
    simp [checkedInt, h]
    rfl
  · rw [Core.checked, ite_eq_right (mt (range_iff i).mpr h)]
    simp [checkedInt, h]
    rfl

def operator : Core.Binary → BinOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .eq => .eq
  | .lt => .lt

private theorem division (p : Pos) (x y : Int64) :
    arithmetic p .div (.int x.toInt) (.int y.toInt) =
      if y == 0 then failAt p "division" "division by zero"
      else checkedInt p (x.toInt.tdiv y.toInt) := by
  change (do
    if y.toInt == 0 then failAt p "division" "division by zero"
    checkedInt p (x.toInt.tdiv y.toInt) : EvalM Value) = _
  have zero : (y.toInt == 0) = (y == 0) := by
    apply Bool.eq_iff_iff.mpr
    simpa using (Int64.toInt_inj (x := y) (y := 0))
  rw [zero]
  split <;> rfl

/-- Equality of actions, covering successes, division by zero, and overflow
    including the minimum signed integer divided by minus one. -/
theorem arithmetic_correct (p : Pos) (op : Core.Binary) (x y : Int64)
    (arith : op ≠ .eq ∧ op ≠ .lt) :
    arithmetic p (operator op) (.int x.toInt) (.int y.toInt) =
      ofExcept (observe (Core.binary p op (.int x) (.int y))) := by
  cases op with
  | add => exact checkedInt_correct p (x.toInt + y.toInt)
  | sub => exact checkedInt_correct p (x.toInt - y.toInt)
  | mul => exact checkedInt_correct p (x.toInt * y.toInt)
  | div =>
    rw [operator, division, Core.binary]
    split
    · rfl
    · exact checkedInt_correct p (x.toInt.tdiv y.toInt)
  | eq | lt => simp at arith

theorem division_exact (p : Pos) (x y z : Int64)
    (nonzero : y ≠ 0) (quotient : z.toInt = x.toInt.tdiv y.toInt) :
    arithmetic p .div (.int x.toInt) (.int y.toInt) = pure (.int z.toInt) := by
  rw [← show operator .div = .div from rfl, arithmetic_correct p .div x y (by simp),
    (Core.div_exact p x y z).mpr ⟨nonzero, quotient⟩]
  rfl

theorem division_overflow (p : Pos) :
    arithmetic p .div (.int (-(2^63))) (.int (-1)) =
      failAt p "overflow" "integer overflow" := by
  rw [show -(2^63 : Int) = Int64.minValue.toInt from rfl,
      show (-1 : Int) = (-1 : Int64).toInt from rfl, division]
  rw [ite_eq_right (by decide), checkedInt_correct,
      (Core.checked_overflow _ _).mpr (by decide)]
  rfl

end NixLean.Interpreter
