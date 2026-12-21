import NixLean.Syntax.Token

namespace NixLean.Lexer.Scan

abbrev Read := String → Nat → Char
abbrev Skip := String → Nat → (Char → Bool) → Nat
abbrev Lookahead := String → Nat → Char → Nat → Nat → Nat × Nat × Nat

def atByte (s : String) (i : Nat) : Char :=
  if i < s.utf8ByteSize then String.Pos.Raw.get s ⟨i⟩ else '\x00'

def skipWhile (s : String) (i : Nat) (accept : Char → Bool) : Nat := Id.run do
  let mut j := i
  for _ in [i:s.utf8ByteSize] do
    if j >= s.utf8ByteSize then break
    let c := atByte s j
    if !accept c then break
    j := j + c.utf8Size
  return j

@[inline] def idStart (c : Char) := c.isAlpha || c == '_'
@[inline] def idContinue (c : Char) := idStart c || c.isDigit || c == '\'' || c == '-'
@[inline] def pathChar (c : Char) := c.isAlphanum || c == '.' || c == '_' || c == '-' || c == '+'
@[inline] def schemeChar (c : Char) := c.isAlphanum || c == '+' || c == '-' || c == '.'

/-- Endpoints for path and URI lookahead, and the identifier at this position.
    The first two persist across tokens to keep dotted selectors linear. -/
@[inline] def separate (skip : Skip) (s : String) (i : Nat) (c : Char) (slash colon : Nat) :
    Nat × Nat × Nat :=
  (if i ≥ slash && (c == '/' || pathChar c) then skip s i pathChar else slash,
   if i ≥ colon && c.isAlpha then skip s i schemeChar else colon,
   if idStart c then skip s i idContinue else i)

/-- ASCII bytes are complete characters. The fallback handles both non-ASCII
    character boundaries and any out-of-boundary lookahead. -/
@[inline] def read (s : String) (i : Nat) : Char :=
  if h : i < s.utf8ByteSize then
    let b := s.getUTF8Byte ⟨i⟩ h
    if b < 128 then Char.ofUInt8 b else String.Pos.Raw.get s ⟨i⟩
  else '\x00'

/-- A single cursor replaces the range counter and the character offset.
    Predicate specialization avoids a boxed function application per byte. -/
@[specialize] def skip (s : String) (i : Nat) (accept : Char → Bool) : Nat :=
  if h : i < s.utf8ByteSize then
    let b := s.getUTF8Byte ⟨i⟩ h
    if b < 128 then
      if accept (Char.ofUInt8 b) then skip s (i+1) accept else i
    else
      let c := String.Pos.Raw.get s ⟨i⟩
      if accept c then skip s (i + c.utf8Size) accept else i
  else i
termination_by s.utf8ByteSize - i
decreasing_by
  · omega
  · have := (String.Pos.Raw.get s ⟨i⟩).utf8Size_pos
    omega

@[inline] def common (c : Char) := c.isAlphanum || c == '-'

/-- Read the common prefix once. Each language then continues at the first
    distinguishing character, retaining both previous lookahead caches. -/
@[inline] def fused (s : String) (i : Nat) (c : Char) (slash colon : Nat) : Nat × Nat × Nat :=
  if c.isAlpha && i ≥ slash && i ≥ colon then
    let j := skip s i common
    let d := read s j
    (if pathChar d then skip s j pathChar else j,
     if schemeChar d then skip s j schemeChar else j,
     if idContinue d then skip s j idContinue else j)
  else separate skip s i c slash colon

def singleReference (c : Char) : Option String :=
  if "()[];:.=,?@+-*/<>!".toList.contains c then some (String.singleton c) else none

/-- Static punctuation strings replace a fresh singleton for each occurrence. -/
def single : Char → Option String
  | '(' => some "("
  | ')' => some ")"
  | '[' => some "["
  | ']' => some "]"
  | ';' => some ";"
  | ':' => some ":"
  | '.' => some "."
  | '=' => some "="
  | ',' => some ","
  | '?' => some "?"
  | '@' => some "@"
  | '+' => some "+"
  | '-' => some "-"
  | '*' => some "*"
  | '/' => some "/"
  | '<' => some "<"
  | '>' => some ">"
  | '!' => some "!"
  | _ => none

end NixLean.Lexer.Scan
