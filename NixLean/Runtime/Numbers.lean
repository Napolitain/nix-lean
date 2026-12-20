import Std

namespace NixLean

def inIntRange (i : Int) : Bool :=
  -9223372036854775808 ≤ i && i ≤ 9223372036854775807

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
  let (n, d) := scale significand 1 2 (Int.ofNat (max 1 exponent) - 1075)
  let guess := Int.ofNat (toString n).length - Int.ofNat (toString d).length
  let (p, q) := scale n d 10 (-guess)
  let e := if p < q then guess - 1 else guess
  if !jsonMode then
    let (a, b) := scale n d 10 (5 - e)
    return sign ++ showDigits (roundEven a b) (e - 5) false
  for i in [:17] do
    let k := e - Int.ofNat i
    let (a, b) := scale n d 10 (-k)
    let c := roundEven a b
    for candidate in [c, c + 1, c - 1] do
      let (u, v) := scale candidate 1 10 k
      if binary64 u v == bits then return sign ++ showDigits candidate k
  -- Binary64 always admits a 17-significant-digit round trip.
  let (a, b) := scale n d 10 (16 - e)
  return sign ++ showDigits (roundEven a b) (e - 16)

/-- Shortest round-tripping decimal, with Nix's JSON exponent thresholds. -/
def json (x : Float) : String := decimal x true

/-- Human-readable printing and trace use six significant digits. -/
def display (x : Float) : String := decimal x false

end Decimal

abbrev parseDecimal := Decimal.parse

end NixLean
