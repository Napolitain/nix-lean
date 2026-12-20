import NixLean.Syntax.Integer

namespace NixLean.Lexer.Integer

/-- The specification reads bytes by position. The empty suffix is
    permitted during the induction, but an integer token is nonempty. -/
def digits (s : String) (start : Nat) : Nat → Prop
  | 0 => True
  | count + 1 =>
    (48 ≤ byte s start ∧ byte s start < 58) ∧ digits s (start+1) count

/-- The value of a decimal span as a sum of digits times place values.
    This specification has no accumulator or machine-integer bound. -/
def positional (s : String) (start : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 =>
    (byte s start - 48) * 10^count + positional s (start+1) count

theorem scan_exact (s : String) (start acc count n : Nat) :
    scan s start acc count = some n ↔
      digits s start count ∧ n = acc * 10^count + positional s start count ∧ n < 2^63 := by
  induction count generalizing start acc with
  | zero =>
    simp only [scan, digits, positional, Nat.pow_zero, Nat.mul_one, Nat.add_zero, true_and]
    split <;> simp_all <;> omega
  | succ count ih =>
    have shifted : (10 * acc + (byte s start - 48)) * 10^count + positional s (start+1) count =
        acc * 10^(count+1) + positional s start (count+1) := by
      rw [positional, Nat.add_mul, Nat.pow_succ]
      simp only [Nat.add_assoc, Nat.mul_comm, Nat.mul_assoc]
    have lower : acc ≤ acc * 10^(count+1) + positional s start (count+1) := by
      have positive : 0 < 10^(count+1) := by exact Nat.pow_pos (by decide)
      exact Nat.le_trans (Nat.le_mul_of_pos_right _ positive) (Nat.le_add_right _ _)
    rw [scan, digits]
    split
    · rename_i h
      rw [ih, shifted]
      simp [h.2.1, h.2.2]
    · rename_i h
      simp only [reduceCtorEq, false_iff]
      intro h'
      exact h ⟨by omega, h'.1.1⟩

/-- Exact token-level contract, for arbitrary inputs and spans, including
    empty, malformed and out-of-bounds ones. Token *boundaries* and the
    lexer choice between floats, paths and integers are separate concerns. -/
theorem literal_exact (s : String) (start count : Nat) (p : Pos) (k : TokenKind) :
    literal s start count p = .ok k ↔
      count ≠ 0 ∧ digits s start count ∧ positional s start count < 2^63 ∧
        k = .integer (positional s start count) := by
  by_cases h : count = 0
  · simp [literal, h]
  simp only [literal, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte,
    Ne, h, not_false_eq_true, true_and]
  cases hs : scan s start 0 count with
  | none =>
    simp only [reduceCtorEq, false_iff]
    intro hex
    have := (scan_exact s start 0 count (positional s start count)).mpr
      ⟨hex.1, by simp, hex.2.1⟩
    rw [hs] at this
    contradiction
  | some n =>
    obtain ⟨hd, hn, hb⟩ := (scan_exact _ _ _ _ _).mp hs
    simp only [Nat.zero_mul, Nat.zero_add] at hn
    subst n
    simp [hd, hb, eq_comm]

end NixLean.Lexer.Integer
