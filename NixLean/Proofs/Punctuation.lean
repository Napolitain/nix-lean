import NixLean.Syntax.Punctuation

namespace NixLean.Lexer.Scan

private theorem characters : "=!<>&|-+/".toList = ['=', '!', '<', '>', '&', '|', '-', '+', '/'] := rfl

private theorem pairStart_eq (c : Char) : pairStart c = candidate c := by
  apply Bool.eq_iff_iff.mpr
  simp [pairStart, candidate, characters, or_assoc]

private theorem initial {c : Char} (h : candidate c) :
    c.utf8Size = 1 ∧ c ≠ default ∧ c ≠ '\x00' := by
  simp [candidate, characters] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private theorem one_eq (c : Char) : oneToken c = fromSingle single c := by
  unfold oneToken fromSingle
  split <;> try rfl
  have hs : single c = none := by
    unfold single
    split <;> first | rfl | contradiction
  rw [hs]

private theorem trailing (c : Char) (h : candidate c) :
    pair c '\x00' = fromPair single c (String.ofList [c]) := by
  simp [candidate, characters] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem pair_eq (c d : Char) :
    pair c d = fromPair single c (String.ofList [c,d]) := by
  unfold pair
  split <;> try rfl
  rw [one_eq]
  have text : ∀ x y : String, x = y ↔ x.toList = y.toList := fun _ _ =>
    ⟨congrArg String.toList, String.ext⟩
  have pipe1 : "<|".toList = ['<','|'] := rfl
  have pipe2 : "|>".toList = ['|','>'] := rfl
  have eq : "==".toList = ['=','='] := rfl
  have ne : "!=".toList = ['!','='] := rfl
  have le : "<=".toList = ['<','='] := rfl
  have ge : ">=".toList = ['>','='] := rfl
  have conj : "&&".toList = ['&','&'] := rfl
  have disj : "||".toList = ['|','|'] := rfl
  have arrow : "->".toList = ['-','>'] := rfl
  have slash : "//".toList = ['/','/'] := rfl
  have plus : "++".toList = ['+','+'] := rfl
  simp_all [fromPair]
  split <;> grind

open String.Pos.Raw

private theorem size_cons (c : Char) (cs : List Char) :
    (c::cs).utf8Encode.size = c.utf8Size + cs.utf8Encode.size := by
  rw [List.utf8Encode_cons]
  simp [List.utf8Encode_singleton]

private theorem before {p : String.Pos.Raw} {i : Nat} {cs : List Char}
    (h : utf8GetAux cs p ⟨i⟩ ≠ default) : p.byteIdx ≤ i := by
  induction cs generalizing p with
  | nil => exact (h rfl).elim
  | cons c cs ih =>
    rw [utf8GetAux] at h
    split at h
    · subst p
      exact Nat.le_refl _
    · have hp := ih h
      rw [byteIdx_add_char] at hp
      omega

private theorem finish (cs : List Char) (p : String.Pos.Raw) :
    extract.go₂ cs p p = [] := by
  cases cs <;> simp [extract.go₂]

/-- At each possible operator start, the reference slice has either
    two complete code points or a single character immediately before
    EOF. The second character can have arbitrary UTF-8 width. -/
private theorem adjacent (cs : List Char) (p : String.Pos.Raw) (i : Nat) (c : Char)
    (hc : utf8GetAux cs p ⟨i⟩ = c) (one : c.utf8Size = 1) (real : c ≠ default) :
    let d := if i+1 < p.byteIdx + cs.utf8Encode.size then utf8GetAux cs p ⟨i+1⟩ else '\x00'
    let letters := extract.go₁ cs p ⟨i⟩ ⟨i+1+d.utf8Size⟩
    letters = [c, d] ∨ (letters = [c] ∧ d = '\x00') := by
  induction cs generalizing p with
  | nil => exact (real hc.symm).elim
  | cons x xs ih =>
    have lower := before (i := i) (p := p) (cs := x::xs) (hc ▸ real)
    rw [utf8GetAux] at hc
    by_cases start : p = ⟨i⟩
    · subst p
      rw [ite_eq_left rfl] at hc
      subst x
      have next : (⟨i⟩ : String.Pos.Raw) + c = ⟨i+1⟩ := by ext; simp [one]
      cases xs with
      | nil =>
        simp [size_cons, one, extract.go₁, extract.go₂, String.Pos.Raw.ext_iff]
        exact Or.inr (by omega)
      | cons d tail =>
        have fits : i+1 < i + (c::d::tail).utf8Encode.size := by
          rw [size_cons, size_cons, one]
          have := d.utf8Size_pos
          omega
        have second : utf8GetAux (c::d::tail) ⟨i⟩ ⟨i+1⟩ = d := by
          rw [utf8GetAux, ite_eq_right (by simp [String.Pos.Raw.ext_iff]), next,
            utf8GetAux, ite_eq_left rfl]
        dsimp only
        rw [ite_eq_left fits, second]
        left
        have h1 : (⟨i⟩ : String.Pos.Raw) ≠ ⟨i+1+d.utf8Size⟩ := by
          rw [ne_eq, String.Pos.Raw.ext_iff]
          dsimp only
          omega
        have h2 : (⟨i+1⟩ : String.Pos.Raw) ≠ ⟨i+1+d.utf8Size⟩ := by
          rw [ne_eq, String.Pos.Raw.ext_iff]
          dsimp only
          have := d.utf8Size_pos
          omega
        rw [extract.go₁, ite_eq_left rfl, extract.go₂, ite_eq_right h1, next,
          extract.go₂, ite_eq_right h2, add_char_eq, finish]
    · have later : p ≠ ⟨i+1⟩ := by
        rw [ne_eq, String.Pos.Raw.ext_iff]
        dsimp only
        omega
      rw [ite_eq_right start] at hc
      have h := ih (p+x) hc
      simp only [size_cons, utf8GetAux, ite_eq_right later, extract.go₁, ite_eq_right start,
        byteIdx_add_char, Nat.add_assoc] at h ⊢
      exact h

theorem dispatch_eq : dispatch atByte = original atByte single := by
  funext s i
  unfold dispatch original
  dsimp only
  rw [pairStart_eq]
  split
  · rename_i h
    obtain ⟨one, real, nonzero⟩ := initial h
    have hi : i < s.utf8ByteSize := by
      by_cases hi : i < s.utf8ByteSize
      · exact hi
      · exact (nonzero (ite_eq_right hi)).elim
    have hc : utf8GetAux s.toList 0 ⟨i⟩ = atByte s i := (ite_eq_left hi).symm
    have hh := adjacent s.toList 0 i (atByte s i) hc one real
    simp only [byteIdx_zero, Nat.zero_add, String.utf8Encode_toList, String.size_toByteArray] at hh
    change (let d := atByte s (i+1)
            let letters := extract.go₁ s.toList 0 ⟨i⟩ ⟨i+1+d.utf8Size⟩
            letters = [atByte s i,d] ∨ (letters = [atByte s i] ∧ d = '\x00')) at hh
    rw [one, extract, ite_eq_right (by dsimp only; omega)]
    rcases hh with ok | ⟨last, eof⟩
    · rw [ok, pair_eq]
    · rw [last, eof, trailing _ h]
  · exact one_eq _

end NixLean.Lexer.Scan
