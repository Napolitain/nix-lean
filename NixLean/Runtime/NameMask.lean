import Std

/-! A 64-bit summary of the names in a scope. Most scopes do not bind the name
    that a lookup asks for. One bit then replaces several string comparisons. -/
namespace NixLean.Runtime

/-- One of 64 bits, from the length and three bytes of the name. -/
def nameBit (name : String) : UInt64 :=
  let n := name.utf8ByteSize
  let code : UInt64 := if h : n = 0 then 0 else
    let byte (i : Nat) (hi : i < n) : UInt64 := (name.getUTF8Byte ⟨i⟩ hi).toUInt64
    n.toUInt64 + (byte 0 (by omega) <<< 8) + (byte (n / 2) (by omega) <<< 16) + (byte (n - 1) (by omega) <<< 24)
  (1 : UInt64) <<< ((code * 0x9E3779B97F4A7C15) >>> 58)

/-- Every bound name has its bit set. The converse need not hold. -/
structure NameMask (names : Std.TreeMap String Nat) where
  bits : UInt64
  sound : ∀ name ∈ names, bits &&& nameBit name = nameBit name

namespace NameMask

/-- No information, always valid. -/
def full {names : Std.TreeMap String Nat} : NameMask names :=
  ⟨0xFFFFFFFFFFFFFFFF, fun name _ => UInt64.toBitVec_inj.mp (BitVec.allOnes_and (x := (nameBit name).toBitVec))⟩

private theorem keeps {bits bit : UInt64} (more : UInt64) (h : bits &&& bit = bit) :
    (bits ||| more) &&& bit = bit := by
  apply UInt64.toBitVec_inj.mp
  have h := congrArg UInt64.toBitVec h
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or] at h ⊢
  ext i hi
  have := congrArg (·.getLsbD i) h
  simp only [BitVec.getLsbD_and] at this
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases hb : bit.toBitVec.getLsbD i <;> simp_all

private theorem includes (bits bit : UInt64) : (bits ||| bit) &&& bit = bit := by
  apply UInt64.toBitVec_inj.mp
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or]
  ext i hi
  simp +contextual

private theorem collected (names : List String) (bits : UInt64) :
    (∀ bit, bits &&& bit = bit → names.foldl (fun b n => b ||| nameBit n) bits &&& bit = bit) ∧
      ∀ name ∈ names, names.foldl (fun b n => b ||| nameBit n) bits &&& nameBit name = nameBit name := by
  induction names generalizing bits with
  | nil => simp
  | cons head tail ih =>
    refine ⟨fun bit h => (ih _).1 bit (keeps _ h), ?_⟩
    intro name member
    rcases List.mem_cons.mp member with rfl | later
    · exact (ih _).1 _ (includes _ _)
    · exact (ih _).2 name later

def of (names : Std.TreeMap String Nat) : NameMask names :=
  ⟨names.foldl (fun bits name _ => bits ||| nameBit name) 0, fun name member => by
    rw [Std.TreeMap.foldl_eq_foldl_keys (f := fun bits name => bits ||| nameBit name)]
    exact (collected _ 0).2 name (Std.TreeMap.mem_keys.mpr member)⟩

@[inline] def excludes {names : Std.TreeMap String Nat} (mask : NameMask names) (bit : UInt64) : Bool :=
  mask.bits &&& bit != bit

/-- A name whose bit is missing is not bound. -/
theorem excludes_sound {names : Std.TreeMap String Nat} (mask : NameMask names) {name : String}
    (h : mask.excludes (nameBit name)) : names.get? name = none := by
  apply Std.TreeMap.getElem?_eq_none
  intro member
  simp [excludes, mask.sound name member] at h

end NameMask
end NixLean.Runtime
