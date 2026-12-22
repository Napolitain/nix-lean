import NixLean.Syntax.Advance

namespace NixLean.Lexer.Scan

/-- Expose the range index separately from the character cursor. During
    a multibyte scan the cursor can advance farther than the index. -/
private def replay (get : Read) (s : String) (stop first start : Nat)
    (index remaining initial current anchor : Nat) : Span := Id.run do
  let mut i := initial
  let mut line := current
  let mut lineStart := anchor
  for _ in List.range' index remaining do
    if i >= stop then break
    let c := get s i
    if c == '\x00' then return .nul i line lineStart
    i := i + c.utf8Size
    if c == '\n' then
      line := line+1
      lineStart := i
  return finish stop first start i line lineStart

private theorem loop_eq (get : Read) (s : String) (stop first start : Nat)
    (index remaining i line anchor : Nat) (fits : stop ≤ i + remaining) :
    advanceLoop get s stop first start i line anchor =
      replay get s stop first start index remaining i line anchor := by
  induction remaining generalizing index i line anchor with
  | zero =>
    rw [advanceLoop.eq_1, ite_eq_left (by omega)]
    rfl
  | succ n ih =>
    rw [advanceLoop.eq_1]
    simp only [stepWidth_eq]
    unfold replay
    dsimp only
    rw [List.range'_succ, List.forIn_cons]
    split
    · rfl
    · have := (get s i).utf8Size_pos
      dsimp only
      split
      · rfl
      · split
        · exact ih (index+1) _ _ _ (by omega)
        · exact ih (index+1) _ _ _ (by omega)

/-- No character-boundary, valid-range or token-shape premise. This
    includes empty, overshooting and NUL-terminated spans. -/
theorem advance_eq (get : Read) : advance get = rangeAdvance get := by
  funext s begin stop first start
  unfold advance rangeAdvance
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact loop_eq get s stop first start begin (Std.Legacy.Range.size [begin:stop])
    begin first start (by simp [Std.Legacy.Range.size]; omega)

end NixLean.Lexer.Scan
