import NixLean.Syntax.Parser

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

private theorem ascii_width {c : Char} (h : c.isDigit) : c.utf8Size = 1 := by
  apply Char.utf8Size_eq_one_iff.mpr
  rw [UInt32.le_iff_toNat_le]
  have hc := (Char.isDigit_iff_toNat.mp h).2
  change c.toNat ≤ 127
  change c.toNat ≤ 57 at hc
  omega

private theorem digit_byte (pre post : String) (c : Char) (h : c.isDigit) :
    byte (pre ++ (String.singleton c ++ post)) pre.utf8ByteSize = c.toNat := by
  have hw := ascii_width h
  have bound : pre.utf8ByteSize < (pre ++ (String.singleton c ++ post)).utf8ByteSize := by
    simp [hw]
    omega
  rw [byte, dite_eq_left bound, String.getUTF8Byte_eq_getElem]
  simp only [String.toByteArray_append]
  rw [ByteArray.getElem_append_right (by simp)]
  rw [ByteArray.getElem_append_left (by simp [List.utf8Encode_singleton, String.utf8EncodeChar_eq_singleton hw])]
  have hc := (Char.isDigit_iff_toNat.mp h).2
  change c.toNat ≤ 57 at hc
  simp [String.toByteArray_singleton, List.utf8Encode_singleton,
    String.utf8EncodeChar_eq_singleton hw, List.getElem_toByteArray,
    -Char.toUInt8_val, Nat.mod_eq_of_lt (by omega : c.toNat < 256)]

private theorem digit_list (pre : String) (cs : List Char) (h : ∀ c ∈ cs, c.isDigit) :
    (String.ofList cs).utf8ByteSize = cs.length ∧
    digits (pre ++ String.ofList cs) pre.utf8ByteSize cs.length ∧
    positional (pre ++ String.ofList cs) pre.utf8ByteSize cs.length = Nat.ofDigitChars 10 cs 0 := by
  induction cs generalizing pre with
  | nil => simp [digits, positional]
  | cons c cs ih =>
    have hd := h c (by simp)
    obtain ⟨hl, ha, hp⟩ := ih (pre ++ String.singleton c) (fun d hm => h d (by simp [hm]))
    simp only [String.append_assoc, String.utf8ByteSize_append,
      String.utf8ByteSize_singleton, ascii_width hd] at ha hp
    rw [String.ofList_cons, List.length_cons, positional, digits, digit_byte pre _ c hd]
    have hc := Char.isDigit_iff_toNat.mp hd
    change 48 ≤ c.toNat ∧ c.toNat ≤ 57 at hc
    constructor
    · simp [ascii_width hd, hl, Nat.add_comm]
    constructor
    · exact ⟨by omega, ha⟩
    rw [hp, Nat.ofDigitChars_cons, Nat.ofDigitChars_eq_ofDigitChars_zero (init := 10 * 0 + _)]
    simp [Nat.mul_comm]

/-- Rendered decimal naturals round-trip through the actual token decoder
    precisely within the nonnegative signed 64-bit range. -/
theorem literal_repr (n : Nat) (p : Pos) :
    literal n.repr 0 n.repr.utf8ByteSize p = .ok (.integer n) ↔ n < 2 ^ 63 := by
  obtain ⟨hl, hd, hp⟩ := digit_list "" (Nat.toDigits 10 n)
    (fun _ hm => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm)
  simp only [String.empty_append, String.utf8ByteSize_empty, Nat.ofDigitChars_ten_toDigits] at hd hp
  rw [literal_exact, Nat.repr_eq_ofList_toDigits, hl, hp]
  exact ⟨fun h => h.2.2.1, fun h => ⟨Nat.ne_of_gt Nat.length_toDigits_pos, hd, h, rfl⟩⟩

end NixLean.Lexer.Integer

namespace NixLean.Parser

open Lexer.Integer

/-- A token-level round trip through the executable precedence parser.
    Supply spans and operator boundaries, leaving the numeral decoder,
    AST construction, positions and operator grouping to the frontend. -/
theorem sumProduct_roundtrip (a b c : Nat) (pa pp pb pm pc pe : Pos)
    (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (hc : c < 2 ^ 63) :
    (do
      let ka ← literal a.repr 0 a.repr.utf8ByteSize pa
      let kb ← literal b.repr 0 b.repr.utf8ByteSize pb
      let kc ← literal c.repr 0 c.repr.utf8ByteSize pc
      parseTokens #[⟨ka, pa⟩, ⟨.symbol "+", pp⟩, ⟨kb, pb⟩,
        ⟨.symbol "*", pm⟩, ⟨kc, pc⟩, ⟨.eof, pe⟩]) =
      .ok (.loc pp (.binary .add (.loc pa (.int a))
        (.loc pm (.binary .mul (.loc pb (.int b)) (.loc pc (.int c)))))) := by
  rw [(literal_repr a pa).mpr ha, (literal_repr b pb).mpr hb, (literal_repr c pc).mpr hc]
  rfl'

end NixLean.Parser
