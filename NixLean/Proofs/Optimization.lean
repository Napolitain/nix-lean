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
  · rfl

private theorem choice_some {opts : Optimizations} {t : Term} {b : Bool}
    (h : choice opts t = some b) : t = .literal (.bool b) := by
  unfold choice at h
  split at h
  · split at h
    · cases h
      rfl
    · contradiction
  · contradiction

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
    rw [optimize]
    cases h : choice opts (optimize opts cond) with
    | none => simp only [eval, ihc, ihy, ihn]
    | some b =>
      have hc : eval cond ρ = .ok (.bool b) := by rw [← ihc, choice_some h, eval]
      cases b <;> rw [eval, hc]
      · exact ihn ρ
      · exact ihy ρ
  | let1 x r b ihr ihb =>
    rw [optimize, eval, ihb, eval, ihr]

theorem optimize_disabled (t : Term) : optimize .disabled t = t := by
  induction t <;> simp_all [optimize, Optimizations.disabled, choice]

end NixLean.Core
