import NixLean.Proofs.Integer
import NixLean.Proofs.Lexer
import NixLean.Proofs.InterpreterRun
import Lean.PrivateName

/-!
A source-language round trip and end-to-end results for decimal literals
and their binary products. All positions are part of the statements.
-/

namespace NixLean.Lexer

/- The lexer is a pre-module-system file, so `import all` cannot open
   its implementation details. These local shorthands only form names
   for the actual private constants and Lean's ordinary unfold tactic. -/
local macro:max "lexer!" id:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `NixLean.Syntax.Lexer (`NixLean.Lexer ++ id.getId)))

local macro "unfold_lexer " id:ident : tactic => do
  let name := Lean.mkIdent (Lean.mkPrivateNameCore `NixLean.Syntax.Lexer (`NixLean.Lexer ++ id.getId))
  `(tactic| unfold $name:ident)

local macro:max "integer!" id:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `NixLean.Proofs.Integer (`NixLean.Lexer.Integer ++ id.getId)))

/-! ## Locating a numeral in UTF-8 source -/

private theorem byte_width {c : Char} (h : c.isDigit) : c.utf8Size = 1 := by
  apply Char.utf8Size_eq_one_iff.mpr
  rw [UInt32.le_iff_toNat_le]
  have hc := (Char.isDigit_iff_toNat.mp h).2
  change c.toNat ≤ 127
  change c.toNat ≤ 57 at hc
  omega

private theorem get_digit (cs tail : List Char) (h : ∀ c ∈ cs, c.isDigit)
    (p : String.Pos.Raw) (i : Nat) (hi : i < (String.ofList cs).utf8ByteSize) :
    (String.Pos.Raw.utf8GetAux (cs ++ tail) p ⟨p.byteIdx + i⟩).isDigit := by
  induction cs generalizing p i with
  | nil => simp at hi
  | cons c cs ih =>
    have hc := h c (by simp)
    rw [String.ofList_cons, String.utf8ByteSize_append,
      String.utf8ByteSize_singleton, byte_width hc] at hi
    rw [List.cons_append, String.Pos.Raw.utf8GetAux]
    split
    · exact hc
    · rename_i hne
      rw [String.Pos.Raw.ext_iff] at hne
      change p.byteIdx ≠ p.byteIdx + i at hne
      have hh := ih (fun d hd => h d (by simp [hd])) (p + c) (i-1) (by omega)
      rwa [String.Pos.Raw.byteIdx_add_char, byte_width hc, show p.byteIdx + 1 + (i-1) = p.byteIdx + i by omega] at hh

private theorem after_chars (cs tail : List Char) (p : String.Pos.Raw) (i : Nat) :
    String.Pos.Raw.utf8GetAux (cs ++ tail) p ⟨p.byteIdx + ((String.ofList cs).utf8ByteSize + i)⟩ =
      String.Pos.Raw.utf8GetAux tail ⟨p.byteIdx + (String.ofList cs).utf8ByteSize⟩
        ⟨p.byteIdx + ((String.ofList cs).utf8ByteSize + i)⟩ := by
  induction cs generalizing p with
  | nil => simp
  | cons c cs ih =>
    rw [List.cons_append, String.Pos.Raw.utf8GetAux, String.ofList_cons,
      String.utf8ByteSize_append, String.utf8ByteSize_singleton]
    have hc := c.utf8Size_pos
    split
    · rename_i h
      rw [String.Pos.Raw.ext_iff] at h
      dsimp only at h
      omega
    · simpa only [String.Pos.Raw.byteIdx_add_char, Nat.add_assoc] using ih (p + c)

private theorem after_prefix (pre tail : String) (i : Nat) (h : i < tail.utf8ByteSize) :
    Scan.atByte (pre ++ tail) (pre.utf8ByteSize + i) =
    String.Pos.Raw.utf8GetAux tail.toList ⟨pre.utf8ByteSize⟩ ⟨pre.utf8ByteSize + i⟩ := by
  unfold Scan.atByte
  rw [ite_eq_left (by simp [h]), String.Pos.Raw.get, String.toList_append]
  simpa using after_chars pre.toList tail.toList 0 i

private theorem byte_append (s tail : String) (i : Nat) (hi : i < s.utf8ByteSize) :
    Integer.byte (s ++ tail) i = Integer.byte s i := by
  rw [Integer.byte, Integer.byte, dite_eq_left hi,
    dite_eq_left (by simp; omega), String.getUTF8Byte_eq_getElem, String.getUTF8Byte_eq_getElem]
  simp only [String.toByteArray_append]
  rw [ByteArray.getElem_append_left (by simpa using hi)]

/-- Scanning an entire numeral remains valid when an operator and a
    second numeral are appended to the source string. -/
private theorem scan_append (s tail : String) (i acc len : Nat) (hi : i + len ≤ s.utf8ByteSize) :
    Integer.scan (s ++ tail) i acc len = Integer.scan s i acc len := by
  induction len generalizing i acc with
  | zero => rfl
  | succ len ih =>
    rw [Integer.scan, Integer.scan, byte_append s tail i (by omega)]
    split
    · exact ih _ _ (by omega)
    · rfl

private theorem numeral_at (pre tail : String) (n : Nat) (h : n < 2 ^ 63) (p : Pos) :
    Integer.literal (pre ++ (n.repr ++ tail)) pre.utf8ByteSize n.repr.utf8ByteSize p =
      .ok (.integer n) := by
  obtain ⟨hl, hd, hp⟩ := integer! digit_list pre (Nat.toDigits 10 n)
    (fun _ hm => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm)
  rw [← String.append_assoc, Integer.literal, scan_append _ _ _ _ _ (by simp)]
  change Integer.literal (pre ++ n.repr) pre.utf8ByteSize n.repr.utf8ByteSize p = _
  rw [Integer.literal_exact, Nat.repr_eq_ofList_toDigits, hl, hp, Nat.ofDigitChars_ten_toDigits]
  exact ⟨Nat.ne_of_gt Nat.length_toDigits_pos, hd, h, rfl⟩

private theorem repr_pos (n : Nat) : 0 < n.repr.utf8ByteSize := by
  rw [Nat.repr_eq_ofList_toDigits]
  have hh : 0 < (Nat.toDigits 10 n).length := Nat.length_toDigits_pos
  cases h : Nat.toDigits 10 n with
  | nil => simp [h] at hh
  | cons c cs =>
    rw [String.ofList_cons, String.utf8ByteSize_append, String.utf8ByteSize_singleton]
    exact Nat.add_pos_left c.utf8Size_pos _

private theorem eof (s : String) : Scan.atByte s s.utf8ByteSize = '\x00' := by
  unfold Scan.atByte
  exact ite_eq_right (Nat.lt_irrefl _)

/-! ## Longest-match lookahead and byte advancement -/

/-- A nonempty run of digits followed by a zero byte or a multiplication sign.
    Both printable forms use the zero byte only as the lexer's EOF marker. -/
private structure Decimal (s : String) (a b : Nat) : Prop where
  nonempty : a < b
  fits : b ≤ s.utf8ByteSize
  digit : ∀ i, a ≤ i → i < b → (Scan.atByte s i).isDigit
  boundary : Scan.atByte s b = '\x00' ∨ Scan.atByte s b = '*'

private theorem repr_segment (pre tail : String) (n : Nat)
    (after : Scan.atByte (pre ++ (n.repr ++ tail))
      (pre.utf8ByteSize + n.repr.utf8ByteSize) = '\x00' ∨
      Scan.atByte (pre ++ (n.repr ++ tail))
      (pre.utf8ByteSize + n.repr.utf8ByteSize) = '*') :
    Decimal (pre ++ (n.repr ++ tail)) pre.utf8ByteSize (pre.utf8ByteSize + n.repr.utf8ByteSize) := by
  refine ⟨by simpa using repr_pos n, by simp, ?_, after⟩
  intro i lo hi
  rw [show i = pre.utf8ByteSize + (i-pre.utf8ByteSize) by omega,
    after_prefix _ _ _ (by simp; omega), String.toList_append, Nat.repr_eq_ofList_toDigits, String.toList_ofList]
  apply get_digit
  · exact fun _ hm => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm
  · rw [← Nat.repr_eq_ofList_toDigits]
    omega

private theorem repr_digits (n : Nat) : Decimal n.repr 0 n.repr.utf8ByteSize := by
  simpa using repr_segment "" "" n (Or.inl (by simp [eof]))

/-- A loop which advances one byte per iteration can stop at an early
    delimiter or consume its entire range. -/
private theorem scan_range {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type}
    (st : Nat → β) {a b n : Nat} {f : Nat → β → m (ForInStep β)}
    (lo : a ≤ b) (hi : b ≤ n)
    (step : ∀ k, a ≤ k → k < b → f k (st k) = pure (.yield (st (k+1))))
    (stop : b < n → f b (st b) = pure (.done (st b))) :
    forIn [a:n] (st a) f = pure (st b) := by
  have aux : ∀ count i, a ≤ i → i ≤ b → i + count = n →
      forIn (List.range' i count) (st i) f = pure (st b) := by
    intro count
    induction count with
    | zero =>
      intro i _ _ _
      simp [show i = b by omega]
    | succ count ih =>
      intro i h1 h2 h3
      rw [List.range'_succ, List.forIn_cons]
      by_cases h : i = b
      · subst i
        rw [stop (by omega), pure_bind]
      · rw [step i h1 (by omega), pure_bind]
        exact ih (i+1) (by omega) (by omega) (by omega)
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact aux _ _ (by simp) lo (by simp [Std.Legacy.Range.size]; omega)

private theorem skip_decimal {s : String} {a b : Nat} (hs : Decimal s a b) (accept : Char → Bool)
    (ha : ∀ c : Char, c.isDigit → accept c) (hstar : accept '*' = false)
    (hnul : accept '\x00' = false) :
    Scan.skipWhile s a accept = b := by
  unfold Scan.skipWhile
  dsimp only
  rw [scan_range (fun i => i) (Nat.le_of_lt hs.nonempty) hs.fits]
  · rfl
  · intro i lo hi
    have d := hs.digit i lo hi
    simp [Nat.not_le.mpr (Nat.lt_of_lt_of_le hi hs.fits), ha _ d, byte_width d]
  · intro hi
    rcases hs.boundary with h | h <;> simp [h, hstar, hnul]

private def step (b : Nat) (k : TokenKind) :=
  lexer! Step.mk b (some k) (lexer! Transition.stay)

private theorem number_decimal {s : String} {a b : Nat} (p : Pos) (hs : Decimal s a b) :
    lexer! number Scan.atByte Scan.skipWhile s a p = (do
      let k ← Integer.literal s a (b-a) p
      return step b k) := by
  unfold_lexer number
  rw [skip_decimal hs Char.isDigit (fun _ h => h) rfl rfl]
  dsimp only
  rcases hs.boundary with h | h <;> rw [h] <;> rfl

private theorem is_path_char (c : Char) (hc : c.isDigit) : Scan.pathChar c := by
  unfold Scan.pathChar
  simp [Char.isAlphanum, hc]

private theorem is_not_alpha (c : Char) (hc : c.isDigit) : c.isAlpha = false := by
  have hb := Char.isDigit_iff_toNat.mp hc
  change 48 ≤ c.val.toNat ∧ c.val.toNat ≤ 57 at hb
  simp only [Char.isAlpha, Char.isUpper, Char.isLower, Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, ge_iff_le, UInt32.le_iff_toNat_le]
  change ¬ (65 ≤ c.val.toNat ∧ c.val.toNat ≤ 90) ∧ (¬ 97 ≤ c.val.toNat ∨ ¬ c.val.toNat ≤ 122)
  omega

private theorem ne_digit {c : Char} (hc : c.isDigit) (d : Char) (hd : d.isDigit = false) :
    (c == d) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro he
  rw [he, hd] at hc
  contradiction

private theorem is_not_space (c : Char) (hc : c.isDigit) : c.isWhitespace = false := by
  simp [Char.isWhitespace, (beq_eq_false_iff_ne.mp (ne_digit hc ' ' rfl)),
    (beq_eq_false_iff_ne.mp (ne_digit hc '\t' rfl)),
    (beq_eq_false_iff_ne.mp (ne_digit hc '\r' rfl)),
    (beq_eq_false_iff_ne.mp (ne_digit hc '\n' rfl))]

private theorem normal_decimal {s : String} {a b ident : Nat} (p : Pos) (hs : Decimal s a b) :
    lexer! normal Scan.atByte Scan.skipWhile (Scan.original Scan.atByte Scan.singleReference) s a b 0 ident p = (do
      let k ← Integer.literal s a (b-a) p
      return step b k) := by
  have h := hs.digit a (Nat.le_refl _) hs.nonempty
  have noSlash : (Scan.atByte s b == '/') = false := by
    rcases hs.boundary with e | e <;> rw [e] <;> rfl
  unfold_lexer normal
  unfold_lexer isHole
  unfold Scan.idStart
  simp only [is_not_space _ h, is_not_alpha _ h, ne_digit h '#' rfl, ne_digit h '/' rfl,
    ne_digit h '"' rfl, ne_digit h '\'' rfl, ne_digit h '{' rfl, ne_digit h '}' rfl,
    ne_digit h '$' rfl, ne_digit h '~' rfl, ne_digit h '<' rfl, ne_digit h '_' rfl,
    is_path_char _ h, h, noSlash, Bool.false_or, Bool.true_or, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  exact number_decimal p hs

/-! ## One complete source numeral, including out-of-range rejection -/

private theorem first_two {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type}
    {x : β} (y z : β) {n : Nat} {f : Nat → β → m (ForInStep β)} (h : 2 ≤ n)
    (first : f 0 x = pure (.yield y))
    (second : f 1 y = pure (.done z)) :
    forIn [0:n] x f = pure z := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [show n = n-2+1+1 by omega, List.range'_succ, List.forIn_cons, first, pure_bind]
  simp only [List.range'_succ, List.forIn_cons, second, pure_bind]

private theorem lex_decimal (s source : String) (hs : Decimal s 0 s.utf8ByteSize) (h0 : 0 < s.utf8ByteSize)
    {k : TokenKind} (hk : Integer.literal s 0 s.utf8ByteSize ⟨source,1,1⟩ = .ok k) :
    lex s source = .ok #[⟨k, ⟨source,1,1⟩⟩, ⟨.eof, ⟨source,1,s.utf8ByteSize+1⟩⟩] := by
  let token : Token := ⟨k, ⟨source,1,1⟩⟩
  let endToken : Token := ⟨.eof, ⟨source,1,s.utf8ByteSize+1⟩⟩
  let state := fun (out : Option (Array Token)) =>
    (out, s.utf8ByteSize, 1, 0, ([] : List (lexer! Mode)), #[token], s.utf8ByteSize, 0)
  rw [lex_eq_reference]
  unfold lexReference lexWith
  dsimp only [Scan.separate]
  rw [first_two (state none) (state (some #[token,endToken])) (by omega)]
  · rfl
  · have hc := hs.digit 0 (Nat.le_refl _) h0
    have same : (lexer! Mode.normal == lexer! Mode.normal) = true := rfl
    simp only [List.headD, ne_digit hc '/' rfl, is_path_char _ hc, is_not_alpha _ hc,
      Nat.sub_zero, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt h0), Bool.false_and,
      Bool.false_or, Bool.false_eq_true, Bool.and_false, same,
      show decide (0 ≥ 0) = true by rfl, Bool.true_and, ↓reduceIte,
      skip_decimal hs _ is_path_char rfl rfl, normal_decimal _ hs, hk, step,
      show Except.ok k = (pure k : Except Diagnostic TokenKind) by rfl, pure_bind]
    rw [scan_range (fun i => ((none : Option (Array Token)), i, 1, 0)) (Nat.le_of_lt h0) (Nat.le_refl _)]
    · rfl
    · intro i lo hi
      simp only [Nat.not_le.mpr hi, ne_digit (hs.digit i lo hi) '\x00' rfl,
        ne_digit (hs.digit i lo hi) '\n' rfl, byte_width (hs.digit i lo hi), Bool.false_eq_true, ↓reduceIte]
    · intro he
      exact absurd he (Nat.lt_irrefl _)
  · simp only [state, Nat.sub_zero, beq_self_eq_true]
    rfl

/-- The executable tokenizer for a complete decimal natural, including
    overflow bounds on the numeral and the exact location of EOF. -/
theorem lex_repr (n : Nat) (source : String) (h : n < 2 ^ 63) :
    lex n.repr source = .ok #[⟨.integer n, ⟨source,1,1⟩⟩,
      ⟨.eof, ⟨source,1,n.repr.utf8ByteSize+1⟩⟩] :=
  lex_decimal n.repr source (repr_digits n) (repr_pos n) ((Integer.literal_repr n _).mpr h)

private def overflow (p : Pos) : Diagnostic :=
  ⟨"syntax", "invalid integer, expected decimal digits in signed 64-bit range", p⟩

private theorem overflow_literal (n : Nat) (p : Pos) (h : 2 ^ 63 ≤ n) :
    Integer.literal n.repr 0 n.repr.utf8ByteSize p = .error (overflow p) := by
  obtain ⟨hl, _, hp⟩ := integer! digit_list "" (Nat.toDigits 10 n)
    (fun _ hm => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm)
  simp only [String.empty_append, String.utf8ByteSize_empty, Nat.ofDigitChars_ten_toDigits] at hp
  rw [Integer.literal, Nat.repr_eq_ofList_toDigits, hl]
  split
  · rfl
  · split
    · rfl
    · rename_i k hs
      obtain ⟨_, hk, hb⟩ := (Integer.scan_exact _ _ _ _ _).mp hs
      rw [hp, Nat.zero_mul, Nat.zero_add] at hk
      omega

private theorem first_error {β : Type}
    {x : β} {n : Nat} {f : Nat → β → Except Diagnostic (ForInStep β)}
    (d : Diagnostic) (h : 0 < n) (first : f 0 x = .error d) :
    forIn [0:n] x f = .error d := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [show n = n-1+1 by omega, List.range'_succ, List.forIn_cons, first]
  rfl

private theorem lex_overflow (n : Nat) (source : String) (h : 2 ^ 63 ≤ n) :
    lex n.repr source = .error (overflow ⟨source,1,1⟩) := by
  rw [lex_eq_reference]
  unfold lexReference lexWith
  dsimp only [Scan.separate]
  rw [first_error (overflow ⟨source,1,1⟩) (by omega)]
  · rfl
  · have hs := repr_digits n
    have h0 := repr_pos n
    have hc := hs.digit 0 (Nat.le_refl _) h0
    have same : (lexer! Mode.normal == lexer! Mode.normal) = true := rfl
    simp only [List.headD, ne_digit hc '/' rfl, is_path_char _ hc, is_not_alpha _ hc,
      Nat.sub_zero, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt h0), Bool.false_and,
      Bool.false_or, Bool.false_eq_true, Bool.and_false, same,
      show decide (0 ≥ 0) = true by rfl, Bool.true_and, ↓reduceIte,
      skip_decimal hs _ is_path_char rfl rfl, normal_decimal _ hs, overflow_literal n _ h]
    rfl

/-! ## Both numeral tokens, their separator and the EOF token -/

private theorem first_four {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type}
    {x : β} (a b c d : β) {n : Nat} {f : Nat → β → m (ForInStep β)} (h : 4 ≤ n)
    (first : f 0 x = pure (.yield a)) (second : f 1 a = pure (.yield b))
    (third : f 2 b = pure (.yield c)) (last : f 3 c = pure (.done d)) :
    forIn [0:n] x f = pure d := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  rw [show n = n-4+1+1+1+1 by omega]
  simp only [List.range'_succ, List.forIn_cons, first, second, third, last, pure_bind]

private theorem normal_star {s : String} {i ident : Nat} (p : Pos) (h : Scan.atByte s i = '*') :
    lexer! normal Scan.atByte Scan.skipWhile (Scan.original Scan.atByte Scan.singleReference) s i i 0 ident p = .ok (step (i+1) (.symbol "*")) := by
  unfold_lexer normal
  unfold_lexer isHole
  dsimp only [Scan.original]
  rw [h]
  rfl

private theorem star_at (pre tail : String) :
    Scan.atByte (pre ++ ("*" ++ tail)) pre.utf8ByteSize = '*' := by
  rw [← Nat.add_zero pre.utf8ByteSize,
    after_prefix _ _ _ (by simp [show "*".utf8ByteSize = 1 by rfl]; omega),
    String.toList_append, show "*".toList = ['*'] by rfl, List.cons_append,
    String.Pos.Raw.utf8GetAux, Nat.add_zero, ite_eq_left rfl]

private def position (source : String) (i : Nat) : Pos := ⟨source,1,i+1⟩

private theorem lex_product (a b : Nat) (source : String) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    lex (a.repr ++ ("*" ++ b.repr)) source = .ok #[
      ⟨.integer a, position source 0⟩,
      ⟨.symbol "*", position source a.repr.utf8ByteSize⟩,
      ⟨.integer b, position source (a.repr.utf8ByteSize+1)⟩,
      ⟨.eof, position source (a.repr ++ ("*" ++ b.repr)).utf8ByteSize⟩] := by
  let s := a.repr ++ ("*" ++ b.repr)
  let r := a.repr.utf8ByteSize
  let x : Token := ⟨.integer a, position source 0⟩
  let op : Token := ⟨.symbol "*", position source r⟩
  let y : Token := ⟨.integer b, position source (r+1)⟩
  let doneToken : Token := ⟨.eof, position source s.utf8ByteSize⟩
  let state := fun (i slash : Nat) (tokens : Array Token) (out : Option (Array Token)) =>
    (out, i, 1, 0, ([] : List (lexer! Mode)), tokens, slash, 0)
  have size : s.utf8ByteSize = r+1+b.repr.utf8ByteSize := by
    simp [s, r, show "*".utf8ByteSize = 1 by rfl, Nat.add_assoc]
  have star : Scan.atByte s r = '*' := star_at _ _
  have lhs : Decimal s 0 r := by
    simpa [s, r] using repr_segment "" ("*" ++ b.repr) a
      (Or.inr (by simpa using star_at a.repr b.repr))
  have rhs : Decimal s (r+1) s.utf8ByteSize := by
    have d := repr_segment (a.repr ++ "*") "" b (Or.inl (by
      rw [String.append_empty, ← String.utf8ByteSize_append, eof]))
    simpa [s, r, show "*".utf8ByteSize = 1 by rfl, Nat.add_assoc, String.append_assoc] using d
  have left (p : Pos) : Integer.literal s 0 r p = .ok (.integer a) := by
    simpa [s, r] using numeral_at "" ("*" ++ b.repr) a ha p
  have right (p : Pos) : Integer.literal s (r+1) (s.utf8ByteSize-(r+1)) p = .ok (.integer b) := by
    rw [size, Nat.add_sub_cancel_left]
    simpa [s, r, show "*".utf8ByteSize = 1 by rfl, String.append_assoc] using
      numeral_at (a.repr ++ "*") "" b hb p
  have h0 := lhs.nonempty
  have h1 := rhs.nonempty
  have same : (lexer! Mode.normal == lexer! Mode.normal) = true := rfl
  change lex s source = .ok #[x,op,y,doneToken]
  rw [lex_eq_reference]
  unfold lexReference lexWith
  dsimp only [Scan.separate]
  rw [first_four (state r r #[x] none) (state (r+1) r #[x,op] none)
    (state s.utf8ByteSize s.utf8ByteSize #[x,op,y] none)
    (state s.utf8ByteSize s.utf8ByteSize #[x,op,y] (some #[x,op,y,doneToken])) (by omega)]
  · rfl
  · have hc := lhs.digit 0 (Nat.le_refl _) h0
    simp only [List.headD, ne_digit hc '/' rfl, is_path_char _ hc, is_not_alpha _ hc,
      Nat.sub_zero, beq_eq_false_iff_ne.mpr (by omega : 0 ≠ s.utf8ByteSize), Bool.false_and,
      Bool.false_or, Bool.false_eq_true, Bool.and_false, same,
      show decide (0 ≥ 0) = true by rfl, Bool.true_and, ↓reduceIte,
      skip_decimal lhs _ is_path_char rfl rfl, normal_decimal _ lhs, left, step,
      show Except.ok (.integer a) = (pure (.integer a) : Except Diagnostic TokenKind) by rfl, pure_bind]
    rw [scan_range (fun i => ((none : Option (Array Token)), i, 1, 0)) (Nat.le_of_lt h0) (Nat.le_refl _)]
    · rfl
    · intro i lo hi
      simp only [Nat.not_le.mpr hi, ne_digit (lhs.digit i lo hi) '\x00' rfl,
        ne_digit (lhs.digit i lo hi) '\n' rfl, byte_width (lhs.digit i lo hi), Bool.false_eq_true, ↓reduceIte]
    · intro he
      exact absurd he (Nat.lt_irrefl _)
  · simp only [state, List.headD, Nat.sub_zero, beq_eq_false_iff_ne.mpr (by omega : r ≠ s.utf8ByteSize),
      Bool.false_and, Bool.false_eq_true, same, ↓reduceIte, star,
      show ('*' == '/') = false by rfl, show Scan.pathChar '*' = false by rfl,
      show '*'.isAlpha = false by rfl, Bool.false_or, Bool.and_false, normal_star _ star,
      show Except.ok (step (r+1) (.symbol "*")) =
        (pure (step (r+1) (.symbol "*")) : Except Diagnostic (lexer! Step)) by rfl, pure_bind]
    simp only [step]
    rw [scan_range (fun i => ((none : Option (Array Token)), i, 1, 0)) (Nat.le_succ r) (Nat.le_refl _)]
    · rfl
    · intro i lo hi
      rw [show i = r by omega]
      simp only [Nat.not_le.mpr (Nat.lt_succ_self r), star, ↓reduceIte]
      rfl
    · intro he
      exact absurd he (Nat.lt_irrefl _)
  · have hc := rhs.digit (r+1) (Nat.le_refl _) h1
    simp only [state, List.headD, ne_digit hc '/' rfl, is_path_char _ hc, is_not_alpha _ hc,
      Nat.sub_zero, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt h1), Bool.false_and,
      Bool.false_or, Bool.false_eq_true, Bool.and_false, same,
      show decide (r+1 ≥ r) = true by simp, Bool.true_and, ↓reduceIte,
      skip_decimal rhs _ is_path_char rfl rfl, normal_decimal _ rhs, right, step,
      show Except.ok (.integer b) = (pure (.integer b) : Except Diagnostic TokenKind) by rfl, pure_bind]
    rw [scan_range (fun i => ((none : Option (Array Token)), i, 1, 0)) (Nat.le_of_lt h1) (Nat.le_refl _)]
    · rfl
    · intro i lo hi
      simp only [Nat.not_le.mpr hi, ne_digit (rhs.digit i lo hi) '\x00' rfl,
        ne_digit (rhs.digit i lo hi) '\n' rfl, byte_width (rhs.digit i lo hi), Bool.false_eq_true, ↓reduceIte]
    · intro he
      exact absurd he (Nat.lt_irrefl _)
  · simp only [state, Nat.sub_zero, beq_self_eq_true]
    rfl

end NixLean.Lexer

namespace NixLean

/-- All nonnegative signed 64-bit literals round-trip through the
    production lexer and parser, retaining the supplied source name. -/
theorem parse_repr (n : Nat) (source : String) (h : n < 2 ^ 63) :
    parse n.repr source = .ok (.loc ⟨source,1,1⟩ (.int n)) := by
  unfold parse
  rw [Lexer.lex_repr n source h]
  rfl'

/-- Beyond the upper bound the entire parser rejects decimal source at
    the numeral, even if the natural would exceed a host machine word. -/
theorem parse_repr_overflow (n : Nat) (source : String) (h : 2 ^ 63 ≤ n) :
    parse n.repr source = .error
      ⟨"syntax", "invalid integer, expected decimal digits in signed 64-bit range", ⟨source,1,1⟩⟩ := by
  unfold parse
  rw [Lexer.lex_overflow n source h]
  rfl

/-- The two operands are independently quantified. Their mathematical
    product need not fit in a signed word because parsing does not evaluate it. -/
theorem parse_product (a b : Nat) (source : String) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    parse (a.repr ++ "*" ++ b.repr) source =
      .ok (.loc ⟨source,1,a.repr.utf8ByteSize+1⟩ (.binary .mul
        (.loc ⟨source,1,1⟩ (.int a)) (.loc ⟨source,1,a.repr.utf8ByteSize+2⟩ (.int b)))) := by
  unfold parse
  rw [String.append_assoc, Lexer.lex_product a b source ha hb]
  rfl'

end NixLean

/-! ## A finite source fragment and its independent numerical specification -/

namespace NixLean.Roundtrip

abbrev Operand := Fin (2 ^ 63)

/-- The domain of the restricted pretty-printer. Bounds apply independently
    to each unsigned literal, including the factors of overflowing products. -/
inductive Form where
  | numeral (a : Operand)
  | product (a b : Operand)

def pretty : Form → String
  | .numeral a => a.val.repr
  | .product a b => a.val.repr ++ "*" ++ b.val.repr

private def star (source : String) (a : Operand) : Pos :=
  ⟨source, 1, a.val.repr.utf8ByteSize+1⟩

def located (source : String) : Form → Expr
  | .numeral a => .loc ⟨source, 1, 1⟩ (.int a.val)
  | .product a b => .loc (star source a) (.binary .mul
      (.loc ⟨source, 1, 1⟩ (.int a.val))
      (.loc ⟨source, 1, a.val.repr.utf8ByteSize+2⟩ (.int b.val)))

theorem parse_pretty (e : Form) (source : String) :
    parse (pretty e) source = .ok (located source e) := by
  cases e with
  | numeral a => exact parse_repr _ source a.isLt
  | product a b => exact parse_product _ _ source a.isLt b.isLt

/-- Import parsing observes the same syntax tree and leaves the caller's
    complete symbol table untouched. No freshness hypothesis is needed. -/
theorem parse_pretty_symbols (e : Form) (source : String) (symbols : Parser.Symbols) :
    parseWithSymbols (pretty e) source symbols = .ok (located source e, symbols) := by
  cases e with
  | numeral a =>
    rw [pretty, parseWithSymbols, Lexer.lex_repr _ _ a.isLt]
    rfl'
  | product a b =>
    rw [pretty, parseWithSymbols, String.append_assoc, Lexer.lex_product _ _ _ a.isLt b.isLt]
    rfl'

/-- Arithmetic in the naturals, followed by the signed positive bound.
    A product overflow must point at the multiplication operator. -/
def expected (source : String) : Form → Except Diagnostic String
  | .numeral a => .ok a.val.repr
  | .product a b =>
    if a.val * b.val < 2 ^ 63 then .ok (a.val * b.val).repr
    else .error ⟨"overflow", "integer overflow", star source a⟩

/-! ## Connecting the two executable back ends to the numerical specification -/

private def word (a : Operand) := Int64.ofInt a.val

private theorem toInt_word (a : Operand) : (word a).toInt = (a.val : Int) := by
  have ha := a.isLt
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private def term (source : String) : Form → Core.Term
  | .numeral a => .literal (.int (word a))
  | .product a b => .binary (star source a) .mul
      (.literal (.int (word a))) (.literal (.int (word b)))

private theorem lower_lit (p q : Pos) (a : Operand) :
    Pipeline.lowerExpr (.loc p (.int a.val)) [] q = .ok (.literal (.int (word a))) := by
  rw [Pipeline.lowerExpr, Pipeline.lowerExpr, (Core.checked_exact _ _ _).mpr (toInt_word a)]

private theorem lower_located (e : Form) (source : String) :
    Pipeline.lower (located source e) = .ok (term source e) := by
  cases e with
  | numeral a => exact lower_lit _ _ _
  | product a b =>
    rw [Pipeline.lower, located, Pipeline.lowerExpr, Pipeline.lowerExpr, lower_lit, lower_lit]
    rfl

private theorem fragment_lit (p : Pos) (a : Operand) :
    Interpreter.Fragment (.loc p (.int a.val)) .int 1 := by
  simpa only [toInt_word] using Interpreter.Fragment.int p (word a)

private theorem located_fragment (e : Form) (source : String) :
    ∃ budget, budget ≤ 3 ∧ Interpreter.Fragment (located source e) .int budget := by
  cases e with
  | numeral a => exact ⟨1, by decide, fragment_lit _ _⟩
  | product a b => exact ⟨3, by decide, .binary _ .mul (fragment_lit _ _) (fragment_lit _ _)⟩

private theorem checked_text (p : Pos) (n : Nat) :
    (Core.checked p n).map Pipeline.scalarJSON =
      if n < 2 ^ 63 then .ok n.repr else .error ⟨"overflow", "integer overflow", p⟩ := by
  split
  · rename_i h
    rw [(Core.checked_exact _ _ _).mpr (toInt_word ⟨n,h⟩)]
    change Except.ok (toString (word ⟨n,h⟩).toInt) = _
    rw [toInt_word]
    rfl
  · rw [(Core.checked_overflow _ _).mpr (by omega)]
    rfl

private theorem term_text (e : Form) (source : String) :
    (Core.eval (term source e) []).map Pipeline.scalarJSON = expected source e := by
  cases e with
  | numeral a =>
    change Except.ok (toString (word a).toInt) = _
    rw [toInt_word]
    rfl
  | product a b =>
    change (Core.checked (star source a) ((word a).toInt * (word b).toInt)).map
      Pipeline.scalarJSON = _
    rw [toInt_word, toInt_word, ← Int.natCast_mul, checked_text]
    rfl

private theorem fits (e : Form) (source : String) (opts : Core.Optimizations) :
    let code := Compiler.compile (term source e) opts
    code.count ≤ 4 ∧ code.depth = 0 := by
  cases e <;> simp only [term, Compiler.compile, Core.optimize]
  · split <;> simp [Compiler.emit, VM.Code.count, VM.Code.depth]
  · split
    · split
      · simp only [Core.foldBinary, Core.foldResult]
        split <;> simp [Compiler.emit, VM.Code.count, VM.Code.depth]
      · simp [Compiler.emit, VM.Code.count, VM.Code.depth]
    · simp [Compiler.emit, VM.Code.count, VM.Code.depth]

/-- From text through the checked VM, including every optimization setting.
    Parsing, lowering, evaluation and both static resource guards are conclusions. -/
theorem execute_pretty (e : Form) (source : String) (opts : Core.Optimizations) :
    (do
      let tree ← parse (pretty e) source
      let t ← Pipeline.lower tree
      Pipeline.execute (Pipeline.compileWith t opts)) = expected source e := by
  rw [parse_pretty]
  change (Pipeline.lower (located source e) >>= fun t =>
    Pipeline.execute (Pipeline.compileWith t opts)) = _
  rw [lower_located]
  change Pipeline.execute (Compiler.compile (term source e) opts) = _
  obtain ⟨count, depth⟩ := fits e source opts
  rw [Compiler.checked_compile_correct _ _ (by omega) (by omega), term_text]

/-- The interpreter's JSON entry point reaches the same result with its
    default limits. It visits at most three expressions and ends with
    the same heap size as the installed global image. -/
theorem run_pretty (e : Form) (source : String) (prim : Runtime.Primitives)
    (files : Runtime.Files) (cache : Bool) (dir : String) :
    let config : Runtime.Config := {files, cacheGlobals := cache}
    ∃ tree, parse (pretty e) source = .ok tree ∧
      ∃ spent, 0 < spent ∧ spent ≤ 3 ∧
        Runtime.run prim config dir tree .json 1024 = pure (expected source e,
          {expressions := spent}, (Interpreter.initial config).heap.size) := by
  let config : Runtime.Config := {files, cacheGlobals := cache}
  obtain ⟨budget, bound, frag⟩ := located_fragment e source
  obtain ⟨t, hl, spent, pos, hi, hr⟩ := Interpreter.run_json frag prim config dir 1024
    (Interpreter.default_capacity files cache) (by omega)
    (by
      change budget ≤ 2000000
      omega)
  rw [lower_located] at hl
  cases hl
  rw [term_text] at hr
  exact ⟨_, parse_pretty e source, spent, pos, Nat.le_trans hi bound, hr⟩

end NixLean.Roundtrip
