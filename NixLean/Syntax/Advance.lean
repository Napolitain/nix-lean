import NixLean.Syntax.Scan

namespace NixLean.Lexer.Scan

/-- Most matched spans end at the requested byte on the same line.
    Keep that case nullary. A NUL records the cursor before consuming it. -/
inductive Span where
  | plain
  | moved (next line lineStart : Nat)
  | nul (offset line lineStart : Nat)
  deriving Repr, BEq

abbrev Advance := String → Nat → Nat → Nat → Nat → Span

@[inline] def finish (stop first start i line lineStart : Nat) : Span :=
  if i == stop && line == first && lineStart == start then .plain
  else .moved i line lineStart

/-- Original position pass. Its range counts bytes while the cursor
    advances by whole characters. Only LF changes the line number. -/
@[specialize] def rangeAdvance (get : Read) (s : String) (begin stop first start : Nat) : Span := Id.run do
  let mut i := begin
  let mut line := first
  let mut lineStart := start
  for _ in [begin:stop] do
    if i >= stop then break
    let c := get s i
    if c == '\x00' then return .nul i line lineStart
    i := i + c.utf8Size
    if c == '\n' then
      line := line+1
      lineStart := i
  return finish stop first start i line lineStart

/-- The native ASCII path avoids the general UTF-8 size function. -/
@[inline] def stepWidth (c : Char) := if c.val ≤ 127 then 1 else c.utf8Size

theorem stepWidth_eq (c : Char) : stepWidth c = c.utf8Size := by
  unfold stepWidth
  split
  · exact (Char.utf8Size_eq_one_iff.mpr (by assumption)).symm
  · rfl

/-- A direct cursor has no range counter or per-character state tuples. -/
@[specialize] def advanceLoop (get : Read) (s : String)
    (stop first start i line lineStart : Nat) : Span :=
  if i >= stop then finish stop first start i line lineStart
  else
    let c := get s i
    if c == '\x00' then .nul i line lineStart
    else
      let j := i + stepWidth c
      if c == '\n' then advanceLoop get s stop first start j (line+1) j
      else advanceLoop get s stop first start j line lineStart
termination_by stop - i
decreasing_by
  all_goals
    have := (get s i).utf8Size_pos
    simp only [stepWidth_eq]
    omega

@[inline] def advance (get : Read) (s : String) (begin stop first start : Nat) : Span :=
  advanceLoop get s stop first start begin first start

end NixLean.Lexer.Scan
