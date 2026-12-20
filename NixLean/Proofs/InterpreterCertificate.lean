import NixLean.Proofs.Interpreter

/-! A checkable witness for membership of actual input in the fragment. -/
namespace NixLean.Interpreter

/-- The kernel-reducible character test used for lexer punctuation
    agrees with the string membership operation at every character. -/
theorem punctuation_eq (spelling : String) (c : Char) :
    spelling.toList.contains c = spelling.contains c := by
  simp [String.contains_char_eq]

structure Certificate (e : Expr) where
  kind : Kind
  budget : Nat
  proof : Fragment e kind budget

/-- Proof-producing syntax and resource check. Its result has no semantic
    preconditions and contains no computed outcome. -/
def certify : (e : Expr) → Option (Certificate e)
  | .loc p (.int n) =>
    if h : (Int64.ofInt n).toInt = n then
      some ⟨.int, 1, by simpa only [h] using Fragment.int p (Int64.ofInt n)⟩
    else none
  | .loc p (.binary op a b) => do
    let ⟨.int, i, left⟩ ← certify a | none
    let ⟨.int, j, right⟩ ← certify b | none
    return ← (match (motive := (op : BinOp) → Option (Certificate (.loc p (.binary op a b))))
        op with
      | .add => some ⟨.int, 1 + i + j, .binary p .add left right⟩
      | .sub => some ⟨.int, 1 + i + j, .binary p .sub left right⟩
      | .mul => some ⟨.int, 1 + i + j, .binary p .mul left right⟩
      | .div => some ⟨.int, 1 + i + j, .binary p .div left right⟩
      | .eq => some ⟨.bool, 1 + i + j, .binary p .eq left right⟩
      | .lt => some ⟨.bool, 1 + i + j, .binary p .lt left right⟩
      | _ => none)
  | .loc p (.unary .neg a) => do
    let ⟨.int, i, arg⟩ ← certify a | none
    return ⟨.int, 2 + i, .neg p arg⟩
  | .loc p (.ifThenElse c y n) => do
    let ⟨.bool, i, test⟩ ← certify c | none
    let ⟨ky, j, yes⟩ ← certify y
    let ⟨kn, l, no⟩ ← certify n
    return ← (match ky, kn, yes, no with
      | .int, .int, y', n' => some ⟨.int, 1 + i + max j l, .branch p test y' n'⟩
      | .bool, .bool, y', n' => some ⟨.bool, 1 + i + max j l, .branch p test y' n'⟩
      | _, _, _, _ => none)
  | .loc p (.assertIn c a) => do
    let ⟨.bool, i, test⟩ ← certify c | none
    let ⟨k, j, body⟩ ← certify a
    return ⟨k, 1 + i + max i j, .assertion p test body⟩
  | _ => none

theorem certify_complete {e : Expr} {k : Kind} {budget : Nat} (h : Fragment e k budget) :
    certify e = some ⟨k, budget, h⟩ := by
  induction h with
  | int p i => rw [certify, dite_eq_left (by simp)]
  | binary p op _ _ l r => rw [certify, l, r]; cases op <;> rfl
  | neg p _ arg => rw [certify, arg]; rfl
  | @branch p _ _ _ k _ _ _ _ _ _ c y n =>
    rw [certify, c, y, n]
    cases k <;> rfl
  | assertion p _ _ c a => rw [certify, c, a]; rfl

end NixLean.Interpreter
