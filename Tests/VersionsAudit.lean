import NixLean.Eval.Builtins.Versions

namespace NixLean.Runtime.BitOp

/-- Mathematical digit of the unsigned residue modulo 2⁶⁴, with the
    least significant digit at zero. -/
def digit (n : Int) (i : Nat) : Bool :=
  decide (((n % 2^64).toNat / 2^i) % 2 = 1)

private theorem digit_int64 (n : Int64) (i : Nat) :
    digit n.toInt i = n.toBitVec.getLsbD i := by
  have h : BitVec.ofInt 64 n.toInt = n.toBitVec := by
    rw [← Int64.toBitVec_ofInt, Int64.ofInt_toInt]
  rw [← h, BitVec.getLsbD, BitVec.toNat_ofInt, Nat.testBit_eq_decide_div_mod_eq]
  rfl

/-- Every result is in range. Its digits satisfy the corresponding
    Boolean truth table even at the sign bit. -/
theorem apply_exact (op : BitOp) (x y : Int) (hx : inIntRange x) (hy : inIntRange y) :
    let n := (op.apply (Int64.ofInt x) (Int64.ofInt y)).toInt
    inIntRange n ∧ ∀ i, digit n i =
      match op with
      | .and => digit x i && digit y i
      | .or => digit x i || digit y i
      | .xor => digit x i ^^ digit y i := by
  simp only [inIntRange, Bool.and_eq_true, decide_eq_true_eq] at *
  have xl : -2 ^ 63 ≤ x := by omega
  have xu : x < 2 ^ 63 := by omega
  have yl : -2 ^ 63 ≤ y := by omega
  have yu : y < 2 ^ 63 := by omega
  constructor
  · have lo := Int64.le_toInt (op.apply (Int64.ofInt x) (Int64.ofInt y))
    have hi := Int64.toInt_lt (op.apply (Int64.ofInt x) (Int64.ofInt y))
    omega
  · intro i
    have xi := digit_int64 (Int64.ofInt x) i
    have yi := digit_int64 (Int64.ofInt y) i
    rw [Int64.toInt_ofInt_of_le xl xu] at xi
    rw [Int64.toInt_ofInt_of_le yl yu] at yi
    cases op <;> simp [apply, xi, yi, digit_int64]

#print axioms apply_exact
end NixLean.Runtime.BitOp
