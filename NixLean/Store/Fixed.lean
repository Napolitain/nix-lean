import Std

namespace NixLean.Store

inductive Ingestion where
  | flat
  | nar
  deriving BEq, Repr, Inhabited

/-- Identifiers for predeclared digests in fixed-output derivations. The
    planner never computes these algorithms over the declared contents. -/
inductive DeclaredHash where
  | md5
  | sha1
  | sha256
  | sha512
  deriving BEq, DecidableEq, Repr

namespace DeclaredHash

def label : DeclaredHash → String
  | .md5 => "md5"
  | .sha1 => "sha1"
  | .sha256 => "sha256"
  | .sha512 => "sha512"

def ofLabel : String → Option DeclaredHash
  | "md5" => some .md5
  | "sha1" => some .sha1
  | "sha256" => some .sha256
  | "sha512" => some .sha512
  | _ => none

def bytes : DeclaredHash → Nat
  | .md5 => 16
  | .sha1 => 20
  | .sha256 => 32
  | .sha512 => 64

def zeroSRI (algo : DeclaredHash) : String :=
  let count := (algo.bytes * 8 + 5) / 6
  let padding := (algo.bytes + 2) / 3 * 4 - count
  algo.label ++ "-" ++ String.ofList (List.replicate count 'A' ++ List.replicate padding '=')

end DeclaredHash

/-- Preserve the declaration separately from the original spelling, which
    belongs to the environment. The local source path API uses SHA-256. -/
structure FixedOutput where
  method : Ingestion
  hash : String
  algorithm : DeclaredHash := .sha256
  deriving BEq, Repr

def FixedOutput.tag (f : FixedOutput) : String :=
  (if f.method == .nar then "r:" else "") ++ f.algorithm.label

inductive FixedError where
  | invalid (message : String)
  | unsupported (message : String)
  deriving Repr

namespace FixedOutput

private def hexDigits := "0123456789abcdef".toList.toArray
private def nixDigits := "0123456789abcdfghijklmnpqrsvwxyz".toList
private def base64Digits := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList

def canonical (f : FixedOutput) : Bool :=
  f.hash.length == 2 * f.algorithm.bytes && f.hash.all hexDigits.contains

/-- Match the pinned decoder's handling of linefeeds and the first padding
    character. Reject excess decoded bytes immediately. -/
private def decode64 (text : String) (size : Nat) : Option String := do
  let mut result := ""
  let mut bits := 0
  let mut pending := 0
  for c in text do
    if c == '=' then break
    if c == '\n' then continue
    let digit ← base64Digits.idxOf? c
    pending := 64 * pending + digit
    bits := bits + 6
    if bits ≥ 8 then
      bits := bits - 8
      let byte := pending >>> bits
      let hi ← hexDigits[byte / 16]?
      let lo ← hexDigits[byte % 16]?
      result := (result.push hi).push lo
      guard (result.utf8ByteSize ≤ 2 * size)
      pending := pending % (2 ^ bits)
  return result

private def decode32 (text : String) (size : Nat) : Option String := do
  let mut value := 0
  for c in text do
    let digit ← nixDigits.idxOf? c
    value := value * 32 + digit
  -- Nix32 is little-endian by byte. Any unused high bits must be zero.
  let mut result := ""
  for _ in [:size] do
    let hi ← hexDigits[(value / 16) % 16]?
    let lo ← hexDigits[value % 16]?
    result := (result.push hi).push lo
    value := value / 256
  guard (value == 0)
  return result

private def decode (sri : Bool) (text : String) (size : Nat) : Option String := do
  if sri || text.utf8ByteSize == (size + 2) / 3 * 4 then return ← decode64 text size
  if text.utf8ByteSize == (size * 8 + 4) / 5 then return ← decode32 text size
  guard (text.utf8ByteSize == 2 * size)
  return text.toLower

/-- Nix resolves a colon prefix first, then an SRI hyphen prefix.
    The decoded candidate needs validation against the original hint. -/
private def candidate (raw hint : String) (method : Ingestion) : Except FixedError FixedOutput := do
  if raw.utf8ByteSize > 4096 then
    throw (.unsupported "output hash spelling exceeds 4096 bytes")
  let sri := !raw.contains ':' && raw.contains '-'
  let marker := if sri then '-' else ':'
  let prefixed := raw.contains marker
  let label := if prefixed then (raw.takeWhile (· != marker)).toString else hint
  if label == "blake3" || hint == "blake3" then
    throw (.unsupported "BLAKE3 requires an experimental feature")
  let some algorithm := DeclaredHash.ofLabel label
    | throw (.invalid (if prefixed then s!"unknown hash algorithm '{label}'" else "output hash needs an algorithm"))
  if raw.isEmpty then
    return ⟨method, String.ofList (List.replicate (2 * algorithm.bytes) '0'), algorithm⟩
  let body := if prefixed then (raw.drop (label.length + 1)).toString else raw
  let some hash := decode sri body algorithm.bytes | throw (.invalid s!"invalid {label} output hash")
  return ⟨method, hash, algorithm⟩

/-- A recognized algorithm hint must match. Only complete hexadecimal
    digests of the declared width cross the parsing boundary. -/
def parse (raw hint : String) (method : Ingestion) : Except FixedError FixedOutput := do
  let f ← candidate raw hint method
  if let some expected := DeclaredHash.ofLabel hint then
    if expected != f.algorithm then throw (.invalid s!"output hash should have type '{hint}'")
  unless f.canonical do throw (.invalid s!"invalid {f.algorithm.label} output hash")
  return f

end FixedOutput
end NixLean.Store
