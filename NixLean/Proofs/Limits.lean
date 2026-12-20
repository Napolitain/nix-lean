import NixLean.VM.Limits

namespace NixLean.VM

/-- Count the actual instructions, including both arms, every producer,
    every local body and each halt. -/
def Code.count : Code → Nat
  | .halt | .fail _ => 1
  | .push _ k | .load _ k | .unary _ _ k | .binary _ _ k => k.count + 1
  | .branch _ a b k | .bind a b k => a.count + b.count + k.count + 1

/-- Sequential instructions share a block. Only nested blocks add a level. -/
def Code.depth : Code → Nat
  | .halt | .fail _ => 0
  | .push _ k | .load _ k | .unary _ _ k | .binary _ _ k => k.depth
  | .branch _ a b k | .bind a b k => max (max (a.depth + 1) (b.depth + 1)) k.depth

private theorem count_pos (code : Code) : code.count > 0 := by
  cases code <;> simp [Code.count]

private def pending : List (Code × Nat) → Nat
  | [] => 0
  | (code, _) :: rest => code.count + pending rest

private def shallow (maxDepth : Nat) : List (Code × Nat) → Prop
  | [] => True
  | (code, d) :: rest => code.depth + d ≤ maxDepth ∧ shallow maxDepth rest

private theorem withinLimits_iff (d n : Nat) (todo : List (Code × Nat)) :
    withinLimits d n todo ↔ pending todo ≤ n ∧ shallow d todo := by
  induction n generalizing todo with
  | zero =>
    cases todo with
    | nil => simp [withinLimits, pending, shallow]
    | cons hd rest =>
      obtain ⟨code, level⟩ := hd
      have := count_pos code
      simp only [withinLimits, List.isEmpty_cons, Bool.false_eq_true, pending]
      grind
  | succ n ih =>
    cases todo with
    | nil => simp [withinLimits, pending, shallow]
    | cons hd rest =>
      obtain ⟨code, level⟩ := hd
      by_cases h : level > d
      · simp only [withinLimits, h, ↓reduceIte, Bool.false_eq_true, shallow]
        grind
      · cases code <;>
          simp only [withinLimits, h, ↓reduceIte, ih, pending, shallow, Code.count, Code.depth] <;>
          grind

/-- The CLI guard accepts exactly the programs within the declared static
    bounds. Its instruction budget is independent of branch demand. -/
theorem check_exact (code : Code) (n d : Nat) :
    check code n d = .ok () ↔ code.count ≤ n ∧ code.depth ≤ d := by
  simp [check, withinLimits_iff, pending, shallow]

end NixLean.VM
