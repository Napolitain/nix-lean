import NixLean.Compiler.Optimizer

namespace NixLean.Core

private theorem eval_foldResult (t : Term) (ρ : Env) :
    eval (foldResult t (eval t ρ)) ρ = eval t ρ := by
  cases h : eval t ρ with
  | ok v => rfl
  | error _ => exact h

theorem foldUnary_correct (p : Pos) (op : Unary) (a : Term) (ρ : Env) :
    eval (foldUnary p op a) ρ = eval (.unary p op a) ρ := by
  unfold foldUnary
  split
  · exact eval_foldResult _ ρ
  · rfl

theorem foldBinary_correct (p : Pos) (op : Binary) (a b : Term) (ρ : Env) :
    eval (foldBinary p op a b) ρ = eval (.binary p op a b) ρ := by
  unfold foldBinary
  split
  · exact eval_foldResult _ ρ
  · exact eval_foldResult _ ρ
  all_goals first | rfl | (split; exact eval_foldResult _ ρ; rfl)

/-- The compiler does not replace large string operations. This includes
    concatenations that will fail the runtime size check if demanded. -/
theorem defer_large_string (p : Pos) (op : Binary) (x y : String)
    (h : maxFoldStringBytes < x.utf8ByteSize + y.utf8ByteSize) :
    foldBinary p op (.literal (.str x)) (.literal (.str y)) =
      .binary p op (.literal (.str x)) (.literal (.str y)) := by
  cases op <;> simp [foldBinary, Nat.not_le.mpr h]

theorem fold_small_append (p : Pos) (x y : String)
    (h : x.utf8ByteSize + y.utf8ByteSize ≤ maxFoldStringBytes) :
    foldBinary p .add (.literal (.str x)) (.literal (.str y)) =
      .literal (.str (x ++ y)) := by
  have fit : x.utf8ByteSize + y.utf8ByteSize ≤ maxStringBytes :=
    Nat.le_trans h (by decide)
  simp [foldBinary, h, binary, appendString, fit, foldResult]

/-- Full result equality includes error messages and positions. No well-typedness,
    closedness or successful evaluation hypothesis is needed. -/
theorem optimize_correct (opts : Optimizations) (t : Term) (ρ : Env) :
    eval (optimize opts t) ρ = eval t ρ := by
  induction t generalizing ρ with
  | literal | fail | var => rfl
  | unary p op arg ih =>
    rw [optimize]
    split
    · rw [foldUnary_correct, eval, ih, eval]
    · rw [eval, ih, eval]
  | binary p op lhs rhs ihl ihr =>
    rw [optimize]
    split
    · rw [foldBinary_correct, eval, ihl, ihr, eval]
    · rw [eval, ihl, ihr, eval]
  | branch p cond yes no ihc ihy ihn =>
    rw [optimize, eval, ← ihc]
    generalize optimize opts cond = c
    split
    · split <;> simp only [eval, ihy] <;> rfl
    · split <;> simp only [eval, ihn] <;> rfl
    · rfl
    · rfl
    · simp only [eval, ihy, ihn]
  | let1 x r b ihr ihb =>
    rw [optimize, eval, ihb, eval, ihr]

theorem optimize_disabled (t : Term) : optimize .disabled t = t := by
  induction t <;> simp_all [optimize, Optimizations.disabled]
  split <;> rfl

/-- Bytes in all string literals, charging each occurrence in the term tree.
    Error messages, source labels and binding names are separate metadata. -/
def Term.literalBytes : Term → Nat
  | .literal (.str s) => s.utf8ByteSize
  | .unary _ _ a => a.literalBytes
  | .binary _ _ a b | .let1 _ a b => a.literalBytes + b.literalBytes
  | .branch _ c y n => c.literalBytes + y.literalBytes + n.literalBytes
  | _ => 0

private theorem unary_bytes (p : Pos) (op : Unary) (a : Term) :
    (foldUnary p op a).literalBytes ≤ a.literalBytes := by
  unfold foldUnary
  split
  · rename_i v
    cases op <;> cases v <;> simp only [unary, checked]
    all_goals try split
    all_goals simp [foldResult, Term.literalBytes]
  · exact Nat.le_refl _

private theorem binary_bytes (p : Pos) (op : Binary) (a b : Term) :
    (foldBinary p op a b).literalBytes ≤ a.literalBytes + b.literalBytes := by
  unfold foldBinary
  split
  · cases op <;> simp only [binary, checked]
    all_goals repeat' split
    all_goals simp [foldResult, Term.literalBytes]
  · simp [binary, foldResult, Term.literalBytes]
  all_goals simp [binary, appendString, Term.literalBytes]
  all_goals repeat' split
  all_goals simp [foldResult, Term.literalBytes]

theorem optimize_literalBytes (opts : Optimizations) (t : Term) :
    (optimize opts t).literalBytes ≤ t.literalBytes := by
  induction t with
  | literal | fail | var => exact Nat.le_refl _
  | unary p op arg ih =>
    rw [optimize, Term.literalBytes]
    split
    · exact Nat.le_trans (unary_bytes ..) ih
    · exact ih
  | binary p op lhs rhs ihl ihr =>
    rw [optimize, Term.literalBytes]
    split
    · exact Nat.le_trans (binary_bytes ..) (Nat.add_le_add ihl ihr)
    · exact Nat.add_le_add ihl ihr
  | branch p cond yes no ihc ihy ihn =>
    rw [optimize, Term.literalBytes]
    split
    · split
      · dsimp only; omega
      · rw [Term.literalBytes]; omega
    · split
      · dsimp only; omega
      · rw [Term.literalBytes]; omega
    all_goals rw [Term.literalBytes]; omega
  | let1 x r b ihr ihb => exact Nat.add_le_add ihr ihb

end NixLean.Core
