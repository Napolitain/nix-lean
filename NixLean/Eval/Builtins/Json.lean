import NixLean.Runtime.Types
import Std.Internal.Parsec

/-! JSON number syntax carries observable Nix type information. Keep exponent
    notation and signed zero until conversion, and never exponentiate an
    unbounded exponent supplied by a document. -/
namespace NixLean.Runtime.JsonInput

open Std.Internal.Parsec Std.Internal.Parsec.String

inductive Node where
  | scalar (value : Value)
  | array (items : Array Node)
  | object (items : Array (String × Node))

private def digits : Parser String := do
  let d ← digit
  return String.singleton d ++ (← manyChars digit)

private def number : Parser Value := do
  let negative := (← peek?) == some '-'
  if negative then skipChar '-'
  let mut raw ← if (← peek?) == some '0' then pstring "0" else digits
  let mut real := false
  if (← peek?) == some '.' then
    skipChar '.'
    raw := raw ++ "." ++ (← digits)
    real := true
  if let some ch ← peek? then
    if ch == 'E' || ch == 'e' then
      skipChar ch
      raw := raw.push 'e'
      if let some sign ← peek? then
        if sign == '-' || sign == '+' then skipChar sign; raw := raw.push sign
      raw := raw ++ (← digits)
      real := true
  if raw.length > 4096 then fail "JSON number exceeds digit limit"
  if !real then
    let some n := raw.toNat? | fail "invalid integer"
    let x := if negative then -Int.ofNat n else Int.ofNat n
    if inIntRange x then return .int x
    if !negative && n < 2^64 then fail "unsigned value outside the signed integer range"
  let some f := Decimal.parseJSON raw | fail "JSON number outside the floating-point range"
  return .float (if negative then -f else f)

private def codeUnit : Parser Nat := do
  let mut n := 0
  for _ in [:4] do
    let c ← any
    let d ← if c.isDigit then pure (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
      else if 'A' ≤ c && c ≤ 'F' then pure (c.toNat - 'A'.toNat + 10)
      else fail "invalid hex digit"
    n := 16 * n + d
  return n

private def escape : Parser Char := do
  let c ← any
  match c with
  | '"' | '\\' | '/' => return c
  | 't' => return '\t'
  | 'r' => return '\r'
  | 'n' => return '\n'
  | 'b' => return '\x08'
  | 'f' => return '\x0c'
  | 'u' =>
    let hi ← codeUnit
    if hi == 0 then fail "NUL in a JSON string"
    if hi < 0xd800 || hi > 0xdfff then return Char.ofNat hi
    if hi ≥ 0xdc00 then fail "unpaired low surrogate"
    skipString "\\u"
    let lo ← codeUnit
    if lo < 0xdc00 || lo > 0xdfff then fail "unpaired high surrogate"
    return Char.ofNat (0x10000 + (hi - 0xd800) * 1024 + (lo - 0xdc00))
  | _ => fail "invalid escape"

private def quoted : Parser String := do
  skipChar '"'
  let chars ← manyChars do
    let ch ← satisfy fun c => c != '"' && c.toNat ≥ 32
    if ch == '\\' then escape else return ch
  skipChar '"'
  return chars

private def entries (close : Char) (item : Parser α) : Parser (Array α) := do
  ws
  if (← peek?) == some close then skipChar close; return #[]
  let first ← item
  ws
  let tail ← many do
    skipChar ','
    ws
    let next ← item
    ws
    return next
  skipChar close
  return #[first] ++ tail

private def value : Nat → Parser Node
  | 0 => fail "JSON nesting limit exceeded"
  | n + 1 => do
    match ← peek? with
    | some '[' =>
      skipChar '['
      return .array (← entries ']' (value n))
    | some '{' =>
      skipChar '{'
      let fields ← entries '}' do
        let key ← quoted
        ws
        skipChar ':'
        ws
        return (key, ← value n)
      return .object fields
    | some '"' => return .scalar (.string (← quoted))
    | some 'f' => skipString "false"; return .scalar (.bool false)
    | some 't' => skipString "true"; return .scalar (.bool true)
    | some 'n' => skipString "null"; return .scalar .null
    | _ => return .scalar (← number)

private def materialize : Nat → Node → EvalM Value
  | 0, _ => failAt {} "resource" "JSON nesting limit exceeded"
  | _ + 1, .scalar v => pure v
  | n + 1, .array items => do
    let values ← items.mapM fun x => do ready (← materialize n x)
    return .list values
  | n + 1, .object items => do
    let mut fields : Attrs := {}
    for (k, v) in items do
      internName k
      let a ← ready (← materialize n v)
      fields := fields.insert k a
    return ← newAttrs fields

def fromJSON (p : Pos) (text : String) : EvalM Value := do
  let parser : Parser Node := do
    ws
    let x ← value 256
    ws
    eof
    return x
  let input := if text.startsWith "\uFEFF" then (text.drop 1).toString else text
  match parser.run input with
  | .error msg =>
    let category := if msg.contains "limit" then "resource" else "serialization"
    failAt p category s!"invalid JSON: {msg}"
  | .ok root => materialize 256 root

end NixLean.Runtime.JsonInput
