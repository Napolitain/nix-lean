import NixLean.Syntax.Token

namespace NixLean.Lexer.Integer

/-- A missing byte cannot be a decimal digit. No substring allocation is needed. -/
def byte (s : String) (start : Nat) : Nat :=
  if h : start < s.utf8ByteSize then (s.getUTF8Byte ⟨start⟩ h).toNat else 0

/-- Left-to-right decimal scan. Stop at the first overflow even if the
    token has a very long suffix. The sign is a separate Nix operator. -/
def scan (s : String) (start acc : Nat) : Nat → Option Nat
  | 0 => if acc < 2 ^ 63 then some acc else none
  | count + 1 =>
    let b := byte s start
    if acc < 2 ^ 63 ∧ 48 ≤ b ∧ b < 58 then
      scan s (start+1) (10 * acc + (b-48)) count
    else none

/-- Convert the unsigned span identified by the lexer to a located token. -/
def literal (s : String) (start count : Nat) (p : Pos) : Except Diagnostic TokenKind :=
  let err : Diagnostic := ⟨"syntax", "invalid integer, expected decimal digits in signed 64-bit range", p⟩
  if count == 0 then .error err
  else match scan s start 0 count with
    | none => .error err
    | some n => .ok (.integer n)

end NixLean.Lexer.Integer
