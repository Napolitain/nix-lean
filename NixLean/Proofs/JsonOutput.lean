import NixLean.Runtime.JsonOutput
import Lean.PrivateName

/-! Compare the production UTF-8 scan and encoder with a character-level
    JSON quoting specification, including all ASCII control characters. -/

namespace NixLean.Json
open Std

/- This local shorthand names the existing private byte scan, as in the
   lexer round-trip proof. It has no role in the executable. -/
local macro "needs!" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `NixLean.Runtime.JsonOutput `NixLean.Json.needsEscape))
local macro "unfold_needs" : tactic => do
  let name := Lean.mkIdent <|
    Lean.mkPrivateNameCore `NixLean.Runtime.JsonOutput `NixLean.Json.needsEscape
  `(tactic| unfold $name:ident)

/-- Proof-module alias for the original private byte scan. -/
abbrev scan (s : String) : Bool := needs! s

/-- Control characters, quotation mark and reverse solidus. -/
def requiresEscape (n : Nat) : Prop := n < 32 ∨ n = 34 ∨ n = 92

private abbrev Cursor := Option Bool × Unit

private theorem scan_loop (todo : List Nat) (test : Nat → Prop)
    (step : ∀ i, i ∈ todo → Cursor → Id (ForInStep Cursor))
    (hit : ∀ i h, test i → step i h (none, ()) = .done (some true, ()))
    (miss : ∀ i h, ¬test i → step i h (none, ()) = .yield (none, ())) :
    (forIn' todo (none, ()) step).1.getD false = true ↔ ∃ i ∈ todo, test i := by
  induction todo with
  | nil => simp; rfl
  | cons i todo ih =>
    rw [List.forIn'_cons]
    by_cases h : test i
    · rw [hit i _ h]
      exact ⟨fun _ => ⟨i, by simp, h⟩, fun _ => rfl⟩
    · rw [miss i _ h]
      simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, h, false_or]
      exact ih (fun j hj => step j (List.mem_cons_of_mem _ hj))
        (fun _ _ => hit _ _) (fun _ _ => miss _ _)

private theorem byte_test (b : UInt8) :
    (b < 32 || b == 34 || b == 92) = true ↔ requiresEscape b.toNat := by
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj, or_assoc]
  rfl

private theorem scan_bytes (s : String) :
    needs! s = true ↔ ∃ b ∈ s.toByteArray.data.toList, requiresEscape b.toNat := by
  let test := fun i : Nat => requiresEscape (s.toByteArray[i]?.getD 0).toNat
  have indices : (∃ i ∈ List.range' 0 [:s.utf8ByteSize].size, test i) ↔
      ∃ b ∈ s.toByteArray.data.toList, requiresEscape b.toNat := by
    constructor
    · rintro ⟨i, hi, h⟩
      have n : i < s.toByteArray.size := by simpa [List.mem_range', Legacy.Range.size] using hi
      simp only [test, getElem?_pos s.toByteArray i n, Option.getD_some] at h
      refine ⟨s.toByteArray[i], List.mem_iff_getElem.mpr ⟨i, by simpa using n, ?_⟩, h⟩
      simp [ByteArray.getElem_eq_getElem_data]
    · rintro ⟨b, hb, h⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
      have n : i < s.toByteArray.size := by simpa using hi
      refine ⟨i, by simpa [List.mem_range', Legacy.Range.size] using n, ?_⟩
      simpa [test, getElem?_pos s.toByteArray i n, ByteArray.getElem_eq_getElem_data] using h
  rw [← indices]
  unfold_needs
  rw [Legacy.Range.forIn'_eq_forIn'_range']
  refine scan_loop _ test _ ?_ ?_
  all_goals
    intro i hi h
    have n : i < s.toByteArray.size := by simpa [List.mem_range', Legacy.Range.size] using hi
    simp only [test, getElem?_pos s.toByteArray i n, Option.getD_some] at h
    simp only [String.getUTF8Byte_eq_getElem, byte_test, h]
    rfl

/-- Multi-byte sequences consist entirely of bytes greater than ASCII.
    For an ASCII character its sole byte carries the exact code point. -/
private theorem escape_utf8 (c : Char) :
    (∃ b ∈ String.utf8EncodeChar c, requiresEscape b.toNat) ↔ requiresEscape c.toNat := by
  unfold String.utf8EncodeChar
  dsimp only
  split
  · simp only [List.mem_singleton, exists_eq_left]
    change requiresEscape (c.val.toNat % 256) ↔ requiresEscape c.val.toNat
    rw [Nat.mod_eq_of_lt (by omega)]
  · have same : c.val.toNat = c.toNat := rfl
    split
    · simp [requiresEscape] <;> omega
    · split <;> simp [requiresEscape] <;> omega

private theorem encoded (cs : List Char) :
    (∃ b ∈ cs.utf8Encode.data.toList, requiresEscape b.toNat) ↔
      ∃ c ∈ cs, requiresEscape c.toNat := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.utf8Encode_cons, List.utf8Encode_singleton]
    simp only [ByteArray.data_append,
      List.data_toByteArray, Array.toList_append, List.mem_append,
      List.mem_cons, or_and_right, exists_or, exists_eq_left, escape_utf8, ih]

/-- The optimization's byte scan detects exactly the characters that
    require escaping, for arbitrary Lean strings. -/
theorem scan_exact (s : String) :
    scan s = true ↔ ∃ c ∈ s.toList, requiresEscape c.toNat := by
  rw [scan, scan_bytes, ← String.utf8Encode_toList, encoded]

namespace Reference

/-- Hex digits in the chosen lowercase spelling, indexed by a nibble. -/
def hex (i : Fin 16) : Char := "0123456789abcdef".toList[i.val]'i.isLt

/-- The selected JSON spelling of each Unicode scalar value. -/
def escape (c : Char) : List Char :=
  let n := c.toNat
  if n = 34 then ['\\', '"'] else if n = 92 then ['\\', '\\'] else
  if n = 8 then ['\\', 'b'] else if n = 9 then ['\\', 't'] else
  if n = 10 then ['\\', 'n'] else if n = 12 then ['\\', 'f'] else
  if n = 13 then ['\\', 'r'] else if h : n < 32 then
    ['\\', 'u', '0', '0', hex ⟨n / 16, by omega⟩, hex ⟨n % 16, by omega⟩]
  else [c]

/-- Plain character-by-character traversal. No byte scan or early return. -/
def quote (s : String) : String :=
  String.ofList ('"' :: (s.toList.flatMap escape ++ ['"']))

end Reference

private theorem hex_correct (n : Nat) (small : n < 16) :
    n.digitChar = Reference.hex ⟨n, small⟩ := by
  have all : ∀ i : Fin 16, i.val.digitChar = Reference.hex i := by decide +kernel
  exact all ⟨n, small⟩

private theorem clean (cs : List Char) (valid : ∀ c ∈ cs, ¬requiresEscape c.toNat) :
    cs.flatMap Reference.escape = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have h := valid c (by simp)
    unfold requiresEscape at h
    have single : Reference.escape c = [c] := by
      unfold Reference.escape
      dsimp only
      repeat rw [ite_eq_right (by omega)]
      rw [dite_eq_right (by omega)]
    rw [List.flatMap_cons, single, ih (fun x hx => valid x (List.mem_cons_of_mem _ hx))]
    rfl

private theorem walk (cs : List Char) (out : String)
    (step : Char → String → Id (ForInStep String))
    (one : ∀ c s, step c s = .yield (s ++ String.ofList (Reference.escape c))) :
    forIn cs out step = out ++ String.ofList (cs.flatMap Reference.escape) := by
  induction cs generalizing out with
  | nil => simp; rfl
  | cons c cs ih =>
    rw [List.forIn_cons, one, List.flatMap_cons, String.ofList_append, ← String.append_assoc]
    exact ih _

/-- Exact JSON output for all strings, even if a multi-byte code point
    immediately precedes a control character, quotation mark or backslash. -/
theorem quote_correct (s : String) : quote s = Reference.quote s := by
  unfold quote
  split
  next h =>
    have ok : ∀ c ∈ s.toList, ¬requiresEscape c.toNat := by
      intro c mem need
      have : needs! s = true := (scan_exact s).mpr ⟨c, mem, need⟩
      simp [this] at h
    rw [Reference.quote, clean _ ok]
    change ("\"" ++ s).push '"' = _
    apply String.toList_inj.mp
    simp only [String.toList_push, String.toList_append, String.toList_ofList]
    rfl
  next =>
    dsimp only
    rw [String.forIn_eq_forIn_toList, walk]
    · change ("\"" ++ String.ofList (s.toList.flatMap Reference.escape)).push '"' = _
      apply String.toList_inj.mp
      simp only [Reference.quote, String.toList_push, String.toList_append, String.toList_ofList]
      rfl
    · intro c out
      split <;> try rfl
      rename_i _ dq bs nl cr tab back form
      have ne (d : Char) (h : c ≠ d) : c.toNat ≠ d.toNat := fun eq => h (Char.toNat_inj.mp eq)
      unfold Reference.escape
      dsimp only
      erw [ite_eq_right (ne _ dq), ite_eq_right (ne _ bs), ite_eq_right (ne _ back),
        ite_eq_right (ne _ tab), ite_eq_right (ne _ nl), ite_eq_right (ne _ form),
        ite_eq_right (ne _ cr)]
      split
      · rw [hex_correct (c.toNat / 16) (by omega), hex_correct (c.toNat % 16) (by omega)]
        simp only [String.push_eq_append, String.append_assoc]
        apply congrArg (fun t => ForInStep.yield (out ++ t))
        apply String.toList_inj.mp
        simp only [String.toList_append, String.toList_singleton, String.toList_ofList]
        rfl
      · rw [String.push_eq_append]
        rfl

/-- The wrapper used by scalar JSON serialization emits the same text. -/
theorem str_correct (s : String) : (str s).compress = Reference.quote s :=
  quote_correct s

end NixLean.Json
