import NixLean.Source.Archive

namespace NixLean.Source.Nar

/-- Interpret the low byte first, independently of the encoder. -/
def decodeLE : List UInt8 → Nat
  | [] => 0
  | byte :: rest => byte.toNat + 256 * decodeLE rest

theorem littleEndian_exact (width n : Nat) (fits : n < 256 ^ width) :
    decodeLE (littleEndian n width) = n := by
  induction width generalizing n with
  | zero =>
    simp [littleEndian, decodeLE] at *
    omega
  | succ width ih =>
    rw [littleEndian, decodeLE, ih (n / 256) (by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 256)]
      simpa only [Nat.pow_succ] using fits)]
    change n % 256 + 256 * (n / 256) = n
    exact Nat.mod_add_div n 256

theorem littleEndian_length (n width : Nat) :
    (littleEndian n width).length = width := by
  induction width generalizing n with
  | zero => rfl
  | succ width ih => simp [littleEndian, ih]

theorem field_size (out value : ByteArray) :
    (field out value).size = out.size + 8 + 8 * ((value.size + 7) / 8) := by
  simp only [field, ByteArray.size_append, List.size_toByteArray,
    littleEndian_length, List.length_replicate, padding]
  omega

private theorem middle (before bytes after : ByteArray) :
    (before ++ bytes ++ after).extract before.size (before.size + bytes.size) =
    bytes := by
  rw [← ByteArray.size_append, ByteArray.extract_append_size_left]
  exact ByteArray.extract_append_eq_right rfl ByteArray.size_append

/-- Decode one NAR field at a given byte offset. The returned offset skips
    over the field to the next eight-byte boundary. Used only on valid
    encodings, this projection does not validate malformed input. -/
def readField (input : ByteArray) (i : Nat) : ByteArray × Nat :=
  let n := decodeLE (input.extract i (i + 8)).data.toList
  (input.extract (i + 8) (i + 8 + n), i + 8 + 8 * ((n + 7) / 8))

theorem field_read (out value rest : ByteArray) (fits : value.size < 256 ^ 8) :
    readField (field out value ++ rest) out.size = (value, (field out value).size) := by
  let size := (littleEndian value.size 8).toByteArray
  have sz : size.size = 8 := by simp [size, littleEndian_length]
  have first : (field out value ++ rest).extract out.size (out.size + 8) = size := by
    unfold field
    rw [ByteArray.append_assoc, ByteArray.append_assoc]
    rw [← sz]
    exact middle _ _ _
  have payload : (field out value ++ rest).extract (out.size + 8)
      (out.size + 8 + value.size) = value := by
    unfold field
    rw [ByteArray.append_assoc]
    rw [← sz, ← ByteArray.size_append]
    exact middle _ _ _
  have length : decodeLE size.data.toList = value.size := by
    simp [size, littleEndian_exact 8 _ fits]
  unfold readField
  simp only [first, length, payload, field_size]

theorem field_zero_padding (out value rest : ByteArray) :
    (field out value ++ rest).extract (out.size + 8 + value.size) (field out value).size =
      (List.replicate (padding value.size) (0 : UInt8)).toByteArray := by
  let before := out ++ (littleEndian value.size 8).toByteArray ++ value
  have length : before.size = out.size + 8 + value.size := by
    simp [before, littleEndian_length]
  let pad := (List.replicate (padding value.size) (0 : UInt8)).toByteArray
  rw [← length]
  unfold field
  rw [ByteArray.size_append (a := before) (b := pad)]
  exact middle before pad rest

/-- Inspect a fixed number of consecutive length-prefixed fields. -/
def readFields (input : ByteArray) (i : Nat) : Nat → List ByteArray × Nat
  | 0 => ([], i)
  | n + 1 =>
    let (value, j) := readField input i
    let (values, k) := readFields input j n
    (value :: values, k)

private theorem add_prefix (out value : ByteArray) :
    field out value = out ++ field ByteArray.empty value := by
  simp only [field, ByteArray.empty_append, ByteArray.append_assoc]

/-- Splitting a regular file before its permission marker preserves its
    complete serialized representation, under any previously emitted bytes
    and any continuation. This is the local law used by the batched reader. -/
theorem insert_permission (initial chunk payload suffix : ByteArray) (bit : Bool) :
    let head := initial ++ beginNode chunk "regular"
    let marked := if bit then head ++ executableMarker else head
    marked ++ (regularContents ByteArray.empty payload ++ suffix) =
      regular (initial ++ chunk) payload bit ++ suffix := by
  cases bit <;>
    simp only [regularContents, regular, beginNode, executableMarker, text,
      field, ByteArray.empty_append, ByteArray.append_assoc, Bool.false_eq_true,
      ↓reduceIte]

private theorem fields_prefix (out : ByteArray) (values : List ByteArray) :
    values.foldl field out = out ++ values.foldl field ByteArray.empty := by
  induction values generalizing out with
  | nil => simp
  | cons value values ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, ih (field ByteArray.empty _),
      add_prefix out, ByteArray.append_assoc]

/-- Every length, payload and boundary is recovered, even in a stream
    with unrelated bytes on either side. -/
theorem fields_read (out rest : ByteArray) (values : List ByteArray)
    (fits : ∀ value ∈ values, value.size < 256 ^ 8) :
    readFields (values.foldl field out ++ rest) out.size values.length =
      (values, (values.foldl field out).size) := by
  induction values generalizing out with
  | nil => rfl
  | cons value values ih =>
    rw [List.foldl_cons, List.length_cons, readFields]
    have first :
        readField (values.foldl field (field out value) ++ rest) out.size =
          (value, (field out value).size) := by
      rw [fields_prefix, ByteArray.append_assoc]
      exact field_read _ _ _ (fits value (by simp))
    rw [first]
    simp only [ih _ (fun x hx => fits x (List.mem_cons_of_mem _ hx))]

/-- The expected complete list of NAR fields for an ordinary root file. -/
def fileFields (contents : ByteArray) (executable : Bool) : List ByteArray :=
  ["nix-archive-1".toUTF8, "(".toUTF8, "type".toUTF8, "regular".toUTF8] ++
    (if executable then ["executable".toUTF8, ByteArray.empty] else []) ++
    ["contents".toUTF8, contents, ")".toUTF8]

/-- Decode actual regular-file output including the complete payload,
    optional executable marker and final offset. -/
theorem regular_read (contents : ByteArray) (executable : Bool) (fits : contents.size ≤ maxAllowedBytes) :
    let nar := regular header contents executable
    readFields nar 0 (if executable then 9 else 7) =
      (fileFields contents executable, nar.size) := by
  have fit : ∀ value ∈ fileFields contents executable, value.size < 256 ^ 8 := by
    have small : contents.size < 256 ^ 8 :=
      Nat.lt_of_le_of_lt fits (by decide : maxAllowedBytes < 256 ^ 8)
    cases executable <;> simp [fileFields, small] <;> decide
  have result := fields_read ByteArray.empty ByteArray.empty _ fit
  rw [ByteArray.append_empty, ByteArray.size_empty] at result
  cases executable <;> exact result


private theorem readFields_take (input : ByteArray) (i k n : Nat) (le : k ≤ n) :
    (readFields input i k).1 = (readFields input i n).1.take k := by
  induction k generalizing i n with
  | zero => simp [readFields]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [readFields, List.take_succ_cons, ih _ n (Nat.le_of_succ_le_succ le)]

/-- Recover both the payload and the execute flag from the bytes alone.
    As for readField, the input is assumed to be a valid encoding. -/
def readRegular (input : ByteArray) : Option (ByteArray × Bool) :=
  let executable := (readFields input 0 5).1[4]? == some "executable".toUTF8
  let fields := (readFields input 0 (if executable then 9 else 7)).1
  fields[if executable then 7 else 5]?.map (·, executable)

theorem regular_roundtrip (contents : ByteArray) (executable : Bool)
    (fits : contents.size ≤ maxAllowedBytes) :
    readRegular (regular header contents executable) = some (contents, executable) := by
  have full := regular_read contents executable fits
  have marker : ((readFields (regular header contents executable) 0 5).1[4]? ==
      some "executable".toUTF8) = executable := by
    rw [readFields_take _ _ _ (if executable then 9 else 7) (by cases executable <;> decide), full]
    cases executable <;> rfl
  unfold readRegular
  simp only [marker, full]
  cases executable <;> rfl

end NixLean.Source.Nar
