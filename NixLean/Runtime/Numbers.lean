import Std

namespace NixLean

def inIntRange (i : Int) : Bool :=
  -9223372036854775808 ≤ i && i ≤ 9223372036854775807

/-- The 64-bit limits are big integers at run time. Most values fit in 32
    bits, where both comparisons use machine words. -/
@[inline] def inIntRangeFast (i : Int) : Bool :=
  if -2147483648 ≤ i ∧ i ≤ 2147483647 then true else inIntRangeWide i
where
  @[noinline] inIntRangeWide (i : Int) : Bool :=
    -9223372036854775808 ≤ i && i ≤ 9223372036854775807

@[csimp] theorem inIntRange_eq_fast : @inIntRange = @inIntRangeFast := by
  funext i
  unfold inIntRange inIntRangeFast inIntRangeFast.inIntRangeWide
  split
  · rename_i small
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · rfl

namespace Decimal

/-- Multiply a nonnegative rational by a signed power, without introducing
    any intermediate floating-point rounding. -/
private def scale (n d base : Nat) (e : Int) : Nat × Nat :=
  if e ≥ 0 then (n * base ^ e.toNat, d) else (n, d * base ^ e.natAbs)

private def roundEven (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d * 2
  if r > d || (r == d && q % 2 == 1) then q + 1 else q

private def binary64 (n d : Nat) : Nat := Id.run do
  if n == 0 then return 0
  let guess := Int.ofNat n.log2 - Int.ofNat d.log2
  let (p, q) := scale n d 2 (-guess)
  let e := max (-1022) (if p < q then guess - 1 else guess)
  let (a, b) := scale n d 2 (52 - e)
  -- The implicit leading bit supplies the final unit of exponent bias.
  -- If rounding carries out of the significand the exponent increases too.
  return (e + 1022).toNat * 2^52 + roundEven a b

private def parseWith (jsonMode : Bool) (s : String) : Option Float := do
  let (mantissa, exponent) ← match (s.replace "E" "e").splitOn "e" with
    | [m] => some (m, (0 : Int))
    | [m, e] => do
      let signless := if e.startsWith "+" then (e.drop 1).toString else e
      some (m, ← signless.toInt?)
    | _ => none
  let (whole, frac) ← match mantissa.splitOn "." with
    | [m] => some (m, "")
    | [m, f] => some (m, f)
    | _ => none
  let digits := whole ++ frac
  let n ← digits.toNat?
  if n == 0 then return 0
  let e := exponent - Int.ofNat frac.length
  if jsonMode && e < -325 - Int.ofNat digits.length then return 0
  guard (e ≤ 309 && e ≥ -325 - Int.ofNat digits.length)
  let (a, b) := scale n 1 10 e
  let bits := binary64 a b
  guard ((jsonMode || bits ≥ 2^52) && bits < 2047 * 2^52)
  return Float.ofBits bits.toUInt64

def parse := parseWith false

def parseJSON := parseWith true

private def zeros (n : Nat) : String := String.ofList (List.replicate n '0')

private def showDigits (c : Nat) (scaleExp : Int) (jsonMode : Bool := true) : String := Id.run do
  let full := toString c
  let digits := (full.dropEndWhile (· == '0')).toString
  let e := scaleExp + Int.ofNat full.length - 1
  if e < -4 || e ≥ (if jsonMode then 15 else 6) then
    let frac := if digits.length == 1 then "" else "." ++ (digits.drop 1).toString
    let sign := if e < 0 then "-" else "+"
    let expDigits := toString e.natAbs
    return (digits.take 1).toString ++ frac ++ "e" ++ sign ++ zeros (2 - expDigits.length) ++ expDigits
  if e < 0 then return "0." ++ zeros (e.natAbs - 1) ++ digits
  let i := e.toNat + 1
  if i ≥ digits.length then return digits ++ zeros (i - digits.length) ++ (if jsonMode then ".0" else "")
  return (digits.take i).toString ++ "." ++ (digits.drop i).toString

/-- Nix 2.35.6 serializes through nlohmann JSON (src/libexpr/value-to-json.cc).
    Derive its Grisu2 scale without a table. Take the first power of ten
    with k ≡ 4 mod 8 and 10^k ≥ 2^(-61-e), giving a product exponent
    between -60 and -32 after rounding both factors to 64 bits. -/
private def decimalPower (e : Int) : Int × Nat × Int :=
  let (u, v) := scale 1 1 2 (-61 - e)
  let least := if u > 1 then Int.ofNat (toString u).length
    else 1 - Int.ofNat (toString v).length
  let k := 4 + 8 * ((least + 3) / 8)
  let (n, d) := scale 1 1 10 k
  -- The reciprocal of 10^(-k) for negative k lies strictly between
  -- consecutive powers of two.
  let exp := Int.ofNat n.log2 - Int.ofNat d.log2 - (if k < 0 then 64 else 63)
  let (a, b) := scale n d 2 (-exp)
  (k, (a + b / 2) / b, exp)

/-- The midpoint interval follows Loitsch, "Printing Floating-Point Numbers
    Quickly and Accurately with Integers" (PLDI 2010), Grisu2.
    Contract the rounded midpoint boundaries by one unit on each side.
    Search this closed interval on increasingly fine decimal grids, using
    exact integers throughout. The nearest point wins, with ties rounded up.
    Grisu2 can need more digits than the shortest binary64 round trip. -/
private def jsonDigits (exponent significand : Nat) : String := Id.run do
  let shift := 63 - significand.log2
  let gap := 2 ^ shift
  let w := significand * gap
  let e := Int.ofNat (max 1 exponent) - 1075 - Int.ofNat shift
  let (k, power, exp) := decimalPower e
  -- At a normal power of two above the smallest normal, the preceding
  -- binade has half the spacing. Subnormals retain the full spacing.
  let below := if exponent > 1 && significand == 2^52 then gap / 4 else gap / 2
  let project := fun x : Nat => (x * power + 2^63) / 2^64
  -- Convert a denominator of 2^h to 10^h by multiplying by 5^h.
  let h := (-e - exp - 64).toNat
  let factor := 5 ^ h
  let lo := (project (w - below) + 1) * factor
  let mid := project w * factor
  let hi := (project (w + gap / 2) - 1) * factor
  let base := -k - Int.ofNat h
  let width := (toString hi).length
  for digits in [1:width] do
    let places := width - digits
    let step := 10 ^ places
    let first := (lo + step - 1) / step
    let last := hi / step
    if first ≤ last then
      let nearest := (mid + step / 2) / step
      return showDigits (max first (min last nearest)) (base + Int.ofNat places)
  return showDigits mid base

private def decimal (x : Float) (jsonMode : Bool) : String := Id.run do
  if !x.isFinite then
    if jsonMode then return "null"
    return if x.isNaN then "nan" else if x < 0 then "-inf" else "inf"
  let raw := x.toBits.toNat
  let sign := if raw ≥ 2^63 then "-" else ""
  let bits := raw % 2^63
  if bits == 0 then return sign ++ (if jsonMode then "0.0" else "0")
  let exponent := bits / 2^52
  let significand := bits % 2^52 + if exponent == 0 then 0 else 2^52
  if jsonMode then return sign ++ jsonDigits exponent significand
  let (n, d) := scale significand 1 2 (Int.ofNat (max 1 exponent) - 1075)
  let guess := Int.ofNat (toString n).length - Int.ofNat (toString d).length
  let (p, q) := scale n d 10 (-guess)
  let e := if p < q then guess - 1 else guess
  let (a, b) := scale n d 10 (5 - e)
  return sign ++ showDigits (roundEven a b) (e - 5) false

/-- Grisu2-compatible decimal with Nix's JSON exponent thresholds. -/
def json (x : Float) : String := decimal x true

/-- Human-readable printing and trace use six significant digits. -/
def display (x : Float) : String := decimal x false

end Decimal

abbrev parseDecimal := Decimal.parse

end NixLean
