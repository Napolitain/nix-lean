import NixLean.Syntax.Lexer
import NixLean.Proofs.Advance
import NixLean.Proofs.Punctuation

namespace NixLean.Lexer.Scan

private theorem low {b : UInt8} (h : b < 128) : b &&& 0x80 = 0 := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_and]
  change b.toNat &&& 2 ^ 7 = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases e : 7 = i
  · subst i
    simp [Nat.testBit_lt_two_pow (x := b.toNat) (i := 7) h]
  · simp [e]

private theorem ascii_head (c : Char)
    (h : (String.utf8EncodeChar c)[0]'(by simp [c.utf8Size_pos]) < 128) :
    c = Char.ofUInt8 ((String.utf8EncodeChar c)[0]'(by simp [c.utf8Size_pos])) := by
  have one : c.utf8Size = 1 := by
    have e := ByteArray.utf8Size_utf8DecodeChar (b := [c].utf8Encode) (i := 0)
      (h := (by simp))
    rw [List.utf8DecodeChar_utf8Encode_cons] at e
    simpa [List.utf8Encode_singleton, UInt8.utf8ByteSize, low h] using e
  simp only [String.utf8EncodeChar_eq_singleton one, List.getElem_cons_zero]
  have hc := UInt32.le_iff_toNat_le.mp (Char.utf8Size_eq_one_iff.mp one)
  change c.val.toNat ≤ 127 at hc
  apply Char.ext
  apply UInt32.toNat_inj.mp
  change c.val.toNat = c.val.toNat % 256
  exact (Nat.mod_eq_of_lt (by omega)).symm

/-- UTF-8 continuation bytes cannot be mistaken for standalone ASCII,
    even at arbitrary byte offsets. -/
private theorem ascii_at (cs : List Char) (p : String.Pos.Raw) (i : Nat)
    (hi : i < cs.utf8Encode.size) (h : cs.utf8Encode[i] < 128) :
    String.Pos.Raw.utf8GetAux cs p ⟨p.byteIdx+i⟩ = Char.ofUInt8 cs.utf8Encode[i] := by
  induction cs generalizing p i with
  | nil => simp at hi
  | cons c cs ih =>
    simp only [List.utf8Encode_cons (l := cs) (c := c)] at hi h ⊢
    rw [String.Pos.Raw.utf8GetAux]
    by_cases inHead : i < [c].utf8Encode.size
    · rw [ByteArray.getElem_append_left inHead] at h ⊢
      have zero := List.isUTF8FirstByte_getElem_utf8Encode_singleton.mp (Or.inl (low h))
      subst i
      simp [List.utf8Encode_singleton] at h ⊢
      exact ascii_head c h
    · rw [ByteArray.getElem_append_right (by omega)] at h ⊢
      have bound : i - [c].utf8Encode.size < cs.utf8Encode.size := by
        rw [ByteArray.size_append] at hi
        omega
      have sz : [c].utf8Encode.size = c.utf8Size := by simp [List.utf8Encode_singleton]
      rw [ite_eq_right (by
        rw [String.Pos.Raw.ext_iff]
        dsimp only
        have := c.utf8Size_pos
        omega)]
      simpa only [String.Pos.Raw.byteIdx_add_char, show p.byteIdx+c.utf8Size+(i-[c].utf8Encode.size) =
        p.byteIdx+i by omega] using ih (p+c) _ bound h

theorem read_eq : read = atByte := by
  funext s i
  unfold read atByte
  split
  · rename_i hi
    dsimp only
    split
    · rename_i hb
      obtain ⟨cs, rfl⟩ := s.exists_eq_ofList
      simpa [String.Pos.Raw.get, String.getUTF8Byte] using (ascii_at cs 0 i hi hb).symm
    · rfl
  · rfl

private theorem skip_step (s : String) (i : Nat) (accept : Char → Bool) :
    skip s i accept =
      if i < s.utf8ByteSize then
        if accept (atByte s i) then skip s (i+(atByte s i).utf8Size) accept else i
      else i := by
  rw [skip, ← read_eq]
  unfold read
  split
  · rename_i h
    dsimp only
    split
    · rename_i hb
      have hw : (Char.ofUInt8 (s.getUTF8Byte ⟨i⟩ h)).utf8Size = 1 := by
        apply Char.utf8Size_eq_one_iff.mpr
        apply UInt32.le_iff_toNat_le.mpr
        change (s.getUTF8Byte ⟨i⟩ h).toNat ≤ 127
        exact Nat.le_of_lt_succ hb
      rw [hw]
    · rfl
  · rfl

/-- An iteration of the reference loop consumes at least one byte.
    Its extra range counter cannot stop it before the cursor reaches EOF. -/
theorem skip_eq : skip = skipWhile := by
  funext s i accept
  unfold skipWhile
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  suffices ∀ count j k, s.utf8ByteSize ≤ j + count →
      skip s j accept = forIn (List.range' k count) j (fun _ x => do
        if x ≥ s.utf8ByteSize then return ForInStep.done x
        let c := atByte s x
        if !accept c then return ForInStep.done x
        return ForInStep.yield (x + c.utf8Size) : Nat → Nat → Id (ForInStep Nat)) by
    exact this _ i i (by simp [Std.Legacy.Range.size]; omega)
  intro count
  induction count with
  | zero =>
    intro j k hj
    rw [skip_step, ite_eq_right (by omega)]
    rfl
  | succ count ih =>
    intro j k hj
    rw [skip_step, List.range'_succ, List.forIn_cons]
    by_cases h : j < s.utf8ByteSize
    · have hnot := Nat.not_le.mpr h
      cases hc : accept (atByte s j)
      · simp [h, hnot, hc]
        rfl
      · simp [h, hnot, hc]
        simpa using ih (j+(atByte s j).utf8Size) (k+1) (by have := (atByte s j).utf8Size_pos; omega)
    · simp [h, Nat.le_of_not_gt h]
      rfl

/-- For *any* predicates, a scanner can resume after a prefix accepted
    by both. No grammar-specific implication needs to hold in reverse. -/
theorem resume (short long : Char → Bool) (impl : ∀ c, short c → long c)
    (s : String) (i : Nat) :
    skip s (skip s i short) long = skip s i long := by
  rw [skip_step s i short]
  split
  · split
    · rename_i h hc
      conv => rhs; rw [skip_step, ite_eq_left h, ite_eq_left (impl _ hc)]
      exact resume short long impl s _
    · rfl
  · rfl
termination_by s.utf8ByteSize - i
decreasing_by have := (atByte s i).utf8Size_pos; omega

private theorem restart (p : Char → Bool) (impl : ∀ c, common c → p c) (s : String) (i : Nat) :
    let j := skip s i common
    (if p (read s j) then skip s j p else j) = skip s i p := by
  let j := skip s i common
  rw [← resume common p impl s i]
  dsimp only
  split
  · rfl
  · rename_i h
    rw [read_eq] at h
    rw [skip_step s (skip s i common) p, ite_eq_right h]
    split <;> rfl

theorem fused_eq : fused = separate skipWhile := by
  funext s i c slash colon
  rw [fused, ← skip_eq]
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hc, hs⟩, ht⟩ := h
    have path : pathChar c = true := by simp [pathChar, Char.isAlphanum, hc]
    simp only [separate, hs, ht, hc, path, idStart, Bool.true_or, Bool.or_true, Bool.true_and,
      decide_true, ↓reduceIte]
    refine Prod.ext (restart _ ?_ _ _) (Prod.ext (restart _ ?_ _ _) (restart _ ?_ _ _))
    all_goals
      intro d hd
      simp only [common, pathChar, schemeChar, idContinue, idStart, Char.isAlphanum,
        Bool.or_eq_true] at hd ⊢
      rcases hd with (h|h)|h <;> simp [h]
  · rfl

theorem single_eq : single = singleReference := by
  funext c
  unfold single singleReference
  split <;> try rfl
  have chars : "()[];:.=,?@+-*/<>!".toList = ['(', ')', '[', ']', ';', ':', '.', '=', ',', '?',
    '@', '+', '-', '*', '/', '<', '>', '!'] := rfl
  rw [chars]
  simp_all

end NixLean.Lexer.Scan

namespace NixLean.Lexer

/-- Substitution in the shared lexer preserves successes (including every
    token and position) and failures (including the full diagnostic). -/
theorem lex_eq_reference (input source : String) : lex input source = lexReference input source := by
  rw [lex, lexReference, Scan.fused_eq, Scan.skip_eq, Scan.read_eq, Scan.dispatch_eq,
    Scan.single_eq, Scan.advance_eq]

end NixLean.Lexer
