import NixLean.Proofs.SurfaceGroups
import NixLean.Proofs.Compiler
import NixLean.Syntax.Parser

namespace NixLean.Pipeline
open Core

private def Corresponds (e : Expr) : Prop :=
  ∀ scope p t, lowerExpr e scope p = .ok t → ∀ ρ out,
    Surface.Observes e scope p ρ out ↔ Core.eval t ρ = out

private theorem int_correct (n : Int) : Corresponds (.int n) := by
  intro scope p t h ρ out
  rw [lowerExpr] at h
  split at h
  · rename_i v hv
    cases h
    obtain ⟨i, rfl⟩ : ∃ i, v = .int i := by
      unfold checked at hv
      split at hv
      · cases hv
        exact ⟨_, rfl⟩
      · contradiction
    rw [Surface.Observes, Core.eval]
    constructor
    · rintro ⟨j, hj, hj'⟩
      have he := (checked_exact p n j).mpr hj
      rw [hv] at he
      cases he
      exact hj'.symm
    · intro he
      exact ⟨i, (checked_exact p n i).mp hv, he.symm⟩
  · contradiction

private theorem var_correct (x : String) : Corresponds (.var x) := by
  intro scope p t h ρ out
  by_cases hx : x = "__curPos"
  · subst x
    rw [lowerExpr] at h
    exact (unsupported_ne_ok h).elim
  · rw [lowerExpr.eq_5 _ _ _ hx] at h
    simp only [List.contains_iff_mem] at h
    rw [Surface.Observes]
    split at h
    · rename_i hm
      cases h
      rw [ite_eq_left hm, Core.eval]
    · rename_i hm
      rw [ite_eq_right hm]
      exact constant_correct h ρ out

private theorem unary_correct (op : UnOp) (a : Expr) (ha : Corresponds a) :
    Corresponds (.unary op a) := by
  intro scope p t h ρ out
  rw [lowerExpr] at h
  have lowered : ∃ arg, lowerExpr a scope p = .ok arg ∧
      t = .unary p (if op == .neg then .neg else .not) arg := by
    split at h
    · rename_i hneg
      simp only [bind_success, pure_success] at h
      obtain ⟨_, _, arg, hx, rfl⟩ := h
      exact ⟨arg, hx, by rw [ite_eq_left hneg]⟩
    · rename_i hneg
      simp only [bind_success, pure_success] at h
      obtain ⟨arg, hx, rfl⟩ := h
      exact ⟨arg, hx, by rw [ite_eq_right hneg]⟩
  obtain ⟨arg, hx, rfl⟩ := lowered
  cases op <;> rw [Surface.Observes] <;> simp only [ha _ _ _ hx ρ, exists_eq_left'] <;> rfl

private theorem binary_correct (op : BinOp) (a b : Expr) (ha : Corresponds a) (hb : Corresponds b) :
    Corresponds (.binary op a b) := by
  intro scope p t h ρ out
  rw [lowerExpr] at h
  simp only [bind_success] at h
  obtain ⟨l, hl, r, hr, hop⟩ := h
  rw [Surface.Observes, lowerBinary_correct hop ρ]
  simp only [ha _ _ _ hl ρ, hb _ _ _ hr ρ, exists_eq_left']

private theorem if_correct (c y n : Expr) (hc : Corresponds c) (hy : Corresponds y)
    (hn : Corresponds n) : Corresponds (.ifThenElse c y n) := by
  intro scope p t h ρ out
  rw [lowerExpr] at h
  simp only [bind_success, pure_success] at h
  obtain ⟨cond, hcond, yes, hyes, no, hno, rfl⟩ := h
  rw [Surface.Observes, Core.eval]
  simp only [hc _ _ _ hcond ρ, exists_eq_left']
  cases Core.eval cond ρ with
  | error d => exact eq_comm
  | ok v =>
    cases v with
    | bool b =>
      cases b
      · exact hn _ _ _ hno ρ out
      · exact hy _ _ _ hyes ρ out
    | _ => exact eq_comm

private theorem assert_correct (c b : Expr) (hc : Corresponds c) (hb : Corresponds b) :
    Corresponds (.assertIn c b) := by
  intro scope p t h ρ out
  rw [lowerExpr] at h
  simp only [bind_success, pure_success] at h
  obtain ⟨cond, hcond, body, hbody, rfl⟩ := h
  rw [Surface.Observes, Core.eval]
  simp only [hc _ _ _ hcond ρ, exists_eq_left']
  cases Core.eval cond ρ with
  | error d => exact eq_comm
  | ok v =>
    cases v with
    | bool b =>
      cases b
      · exact eq_comm
      · exact hb _ _ _ hbody ρ out
    | _ => exact eq_comm

private theorem select_correct (base : Expr) (keys : List (Key Expr)) (fallback : Option Expr) :
    Corresponds (.select base keys fallback) := by
  intro scope p t h ρ out
  by_cases hs : ∃ name, keys = [.named name] ∧ fallback = none
  · obtain ⟨name, rfl, rfl⟩ := hs
    rw [lowerExpr] at h
    split at h
    · rename_i he
      simp only [bind_success, requireGlobal_success] at h
      obtain ⟨_, hglobal, hconst⟩ := h
      rw [Surface.Observes, and_iff_right he, and_iff_right hglobal]
      exact constant_correct hconst ρ out
    · exact (unsupported_ne_ok h).elim
  · rw [lowerExpr.eq_17 _ _ _ _ _ (fun x hk hf => hs ⟨x, hk, hf⟩)] at h
    exact (unsupported_ne_ok h).elim

private theorem app_correct (f a : Expr) (ha : Corresponds a)
    (hbody : ∀ x body, f.unloc = .lambda (.simple x) body → Corresponds body) :
    Corresponds (.app f a) := by
  intro scope p t h ρ out
  rw [lowerExpr] at h
  obtain ⟨arg, harg, hfn⟩ := bind_success.mp h
  rw [Surface.Observes]
  simp only [ha _ _ _ harg ρ, exists_eq_left']
  split at hfn
  · rename_i x body hf
    split at hfn
    · contradiction
    · simp only [bind_success, pure_success] at hfn
      obtain ⟨b, hb, rfl⟩ := hfn
      rw [hf]
      exact hbody x body hf _ _ _ hb ((x, fun _ => Core.eval arg ρ) :: ρ) out
  · rename_i name hf
    simp only [bind_success, requireGlobal_success] at hfn
    obtain ⟨_, hglobal, hcall⟩ := hfn
    rw [hf]
    exact (and_iff_right hglobal).trans (builtinApp_correct hcall ρ out)
  · rename_i base name hf
    split at hfn
    · rename_i he
      simp only [bind_success, requireGlobal_success] at hfn
      obtain ⟨_, hglobal, hcall⟩ := hfn
      rw [hf]
      exact (and_iff_right he).trans ((and_iff_right hglobal).trans (builtinApp_correct hcall ρ out))
    · exact (unsupported_ne_ok hfn).elim
  · exact (unsupported_ne_ok hfn).elim

private theorem corresponds (e : Expr) : Corresponds e := by
  induction e using (measure (fun e : Expr => sizeOf e)).wf.induction with
  | h e ih =>
    change ∀ child, sizeOf child < sizeOf e → Corresponds child at ih
    cases e with
    | loc q child =>
      intro scope p t h ρ out
      rw [lowerExpr] at h
      rw [Surface.Observes]
      exact ih child (by simp; omega) _ _ _ h ρ out
    | int n => exact int_correct n
    | str s =>
      intro scope p t h ρ out
      rw [lowerExpr] at h
      cases h
      rw [Surface.Observes, Core.eval]
      exact eq_comm
    | var x => exact var_correct x
    | unary op a => exact unary_correct op a (ih a (by simp; omega))
    | binary op a b => exact binary_correct op a b (ih a (by simp; omega)) (ih b (by simp; omega))
    | ifThenElse c y n =>
      exact if_correct c y n (ih c (by simp; omega)) (ih y (by simp; omega)) (ih n (by simp; omega))
    | assertIn c b => exact assert_correct c b (ih c (by simp; omega)) (ih b (by simp; omega))
    | select base keys fallback => exact select_correct base keys fallback
    | app f a =>
      apply app_correct f a (ih a (by simp; omega))
      intro x body hf
      apply ih
      have h := Surface.unloc_le f
      simp [hf] at h
      simp
      omega
    | letIn bs body =>
      intro scope p t h ρ out
      refine lowerGroup_correct bs body scope p t h ?_ ?_ ρ out
      · intro x rhs hm
        have hmem := List.sizeOf_lt_of_mem hm
        simp at hmem
        exact ih rhs (by simp; omega) _ _
      · exact ih body (by simp; omega) _ _
    | float | list | path | homePath | lambda | attrs | hasAttr | withIn | interpolate =>
      intro scope p t h
      rw [lowerExpr] at h
      exact (unsupported_ne_ok h).elim

/-- All successfully lowered surface expressions have exactly the observations
    of the scalar denotation in every environment. -/
theorem lowerExpr_correct {e : Expr} {scope : List String} {p : Pos} {t : Term}
    (h : lowerExpr e scope p = .ok t) (ρ : Env) (out : Outcome) :
    Surface.Observes e scope p ρ out ↔ Core.eval t ρ = out :=
  corresponds e scope p t h ρ out

/-- From the parser tree to bytecode, for every optimization configuration.
    The only hypothesis is successful executable fragment checking. -/
theorem surface_correct {e : Expr} {t : Term} (h : lower e = .ok t)
    (opts : Optimizations) (out : Outcome) :
    Surface.Observes e [] {} [] out ↔ VM.execute (compileWith t opts) = out := by
  rw [compileWith, Compiler.compile_correct]
  exact lowerExpr_correct h [] out

/-- Composition with the actual frontend. This relates bytecode to the
    observation of the returned syntax tree. It makes no independent grammar
    or parsing-correctness assertion. -/
theorem parsed_correct {text source : String} {t : Term}
    (h : (parse text source >>= lower) = .ok t) (opts : Optimizations) (out : Outcome) :
    (∃ e, parse text source = .ok e ∧ Surface.Observes e [] {} [] out) ↔
      VM.execute (compileWith t opts) = out := by
  obtain ⟨e, he, ht⟩ := bind_success.mp h
  rw [he]
  simp only [Except.ok.injEq, exists_eq_left']
  exact surface_correct ht opts out

end NixLean.Pipeline
