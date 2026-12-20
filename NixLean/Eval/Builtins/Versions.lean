import NixLean.Runtime.Types

namespace NixLean.Runtime

namespace Version

private def separator (c : Char) := c == '.' || c == '-'

/-- Skip separators and take a maximal run of digits or non-digits.
    The component and remaining text share the input string. -/
def next (input : String.Slice) : String.Slice × String.Slice :=
  let s := input.dropWhile separator
  let numeric := s.front?.any Char.isDigit
  let stop := s.find fun c : Char => separator c || c.isDigit != numeric
  (s.sliceTo stop, s.sliceFrom stop)

/-- Nix's version order recognizes only components representable by
    a signed 32-bit int. Ignore leading zeros before checking the width. -/
private def numeric? (part : String.Slice) : Option Nat := do
  guard (part.front?.any Char.isDigit)
  let rest := part.dropWhile (· == '0')
  if rest.isEmpty then return 0
  guard (rest.utf8ByteSize ≤ 10)
  let n ← rest.toNat?
  guard (n < 2147483648)
  return n

/-- The special component "pre" sorts even before a missing component.
    Other text precedes numeric components. -/
private def order (a b : String.Slice) : Ordering :=
  if a == b then .eq
  else if a == "pre".toSlice then .lt
  else if b == "pre".toSlice then .gt
  else match numeric? a, numeric? b with
    | some x, some y => compare x y
    | some _, none => .gt
    | none, some _ => .lt
    | none, none => compare a b

def compareText (a b : String) : Int := Id.run do
  let mut lhs := a.toSlice
  let mut rhs := b.toSlice
  -- Each iteration consumes at least one byte from a nonempty side.
  for _ in [:a.utf8ByteSize + b.utf8ByteSize] do
    if lhs.isEmpty && rhs.isEmpty then break
    let (x, xs) := next lhs
    let (y, ys) := next rhs
    match order x y with
    | .lt => return -1
    | .gt => return 1
    | .eq => lhs := xs; rhs := ys
  return 0

/-- Split at the first dash followed by a non-letter. A final dash
    has no following character and remains part of the name. -/
def drvName (s : String) : String × String := Id.run do
  for pos in s.positions do
    if pos.val.get pos.property == '-' then
      let after := pos.val.next pos.property
      if let some c := after.get? then
        if !c.isAlpha then return ((s.sliceTo pos.val).toString, (s.sliceFrom after).toString)
  return (s, "")

end Version

private def plainText (ops : Ops) (p : Pos) (a : Addr) : EvalM String := do
  let s ← asStr p (← ops.force p a)
  unless s.context.isEmpty do failAt p "type" "version strings cannot refer to store paths"
  return s.text

def compareVersions (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let x ← plainText ops p a
  let y ← plainText ops p b
  return .int (Version.compareText x y)

def splitVersion (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let s ← plainText ops p a
  let mut rest := s.toSlice
  let mut items := #[]
  for _ in [:s.utf8ByteSize] do
    let (part, more) := Version.next rest
    if part.isEmpty then break
    items := items.push (← ready (.string part.toString))
    rest := more
  return .list items

def parseDrvName (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let (name, version) := Version.drvName (← plainText ops p a)
  let n ← ready (.string name)
  let v ← ready (.string version)
  return ← newAttrs (.ofList [("name", n), ("version", v)])

inductive BitOp where
  | and | or | xor

def BitOp.apply (op : BitOp) (x y : Int64) : Int64 :=
  match op with
  | .and => x &&& y
  | .or => x ||| y
  | .xor => x ^^^ y

private def signedArg (ops : Ops) (p : Pos) (a : Addr) : EvalM Int64 := do
  let n ← asInt p (← ops.force p a)
  unless inIntRange n do failAt p "overflow" "integer outside signed 64-bit range"
  return Int64.ofInt n

def bitwise (ops : Ops) (p : Pos) (op : BitOp) (a b : Addr) : EvalM Value := do
  let x ← signedArg ops p a
  let y ← signedArg ops p b
  return .int (op.apply x y).toInt

end NixLean.Runtime
