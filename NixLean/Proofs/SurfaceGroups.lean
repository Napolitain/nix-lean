import NixLean.Proofs.SurfaceOps
import NixLean.Proofs.Bindings

namespace NixLean.Pipeline
open Core

private theorem map_success {f : α → Except Diagnostic β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) :
    (∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y) ∧
    (∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y) := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, pure_success] at h
    subst ys
    simp
  | cons a xs ih =>
    simp only [List.mapM_cons, bind_success, pure_success] at h
    obtain ⟨b, hb, tail, ht, rfl⟩ := h
    obtain ⟨forward, backward⟩ := ih ht
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨b, .head _, hb⟩
      · obtain ⟨y, hy, he⟩ := forward x hx'
        exact ⟨y, .tail _ hy, he⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨a, .head _, hb⟩
      · obtain ⟨x, hx, he⟩ := backward y hy'
        exact ⟨x, .tail _ hx, he⟩

private def collectName (p : Pos) : Binding Expr → Except Diagnostic String
  | .assign (.named x) _ => pure x
  | _ => unsupported p "inherit or dynamic bindings"

private theorem collectNames_correct {p : Pos} {bs : List (Binding Expr)} {xs : List String}
    (h : bs.mapM (collectName p) = .ok xs) :
    Surface.namedOnly bs ∧ Surface.names bs = xs := by
  induction bs generalizing xs with
  | nil =>
    simp only [List.mapM_nil, pure_success] at h
    exact ⟨by simp [Surface.namedOnly], h⟩
  | cons b bs ih =>
    simp only [List.mapM_cons, bind_success, pure_success] at h
    obtain ⟨name, hn, tail, ht, rfl⟩ := h
    obtain ⟨honly, he⟩ := ih ht
    unfold collectName at hn
    split at hn
    · rename_i x rhs
      cases hn
      constructor
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact ⟨_, _, rfl⟩
        · exact honly z hz'
      · rw [← he]
        rfl
    · exact (unsupported_ne_ok hn).elim

private def lowerMember (bs : List (Binding Expr)) (scope : List String) (p : Pos)
    (item : {b // b ∈ bs}) : Except Diagnostic Defn := do
  match _hb : item.val with
  | .assign (.named x) rhs => return (x, ← lowerExpr rhs scope p)
  | _ => unsupported p "inherit or dynamic bindings"

private structure Aligned (bs : List (Binding Expr)) (scope : List String) (p : Pos)
    (ds : List Defn) : Prop where
  forward : ∀ x rhs, Binding.assign (.named x) rhs ∈ bs →
    ∃ t, (x,t) ∈ ds ∧ lowerExpr rhs scope p = .ok t
  backward : ∀ x t, (x,t) ∈ ds →
    ∃ rhs, Binding.assign (.named x) rhs ∈ bs ∧ lowerExpr rhs scope p = .ok t

private theorem align {bs : List (Binding Expr)} {scope : List String} {p : Pos} {ds : List Defn}
    (h : bs.attach.mapM (lowerMember bs scope p) = .ok ds) : Aligned bs scope p ds := by
  obtain ⟨forward, backward⟩ := map_success h
  constructor
  · intro x rhs hm
    obtain ⟨d, hd, he⟩ := forward ⟨_, hm⟩ (List.mem_attach _ _)
    simp only [lowerMember, bind_success, pure_success] at he
    obtain ⟨t, ht, rfl⟩ := he
    exact ⟨t, hd, ht⟩
  · intro x t hm
    obtain ⟨item, _, he⟩ := backward (x,t) hm
    unfold lowerMember at he
    split at he
    · rename_i y rhs heq
      simp only [bind_success, pure_success, Prod.mk.injEq] at he
      obtain ⟨term, ht, rfl, rfl⟩ := he
      exact ⟨rhs, heq ▸ item.property, ht⟩
    · exact (unsupported_ne_ok he).elim

/-- Characterize a successful surface group by simultaneous equations for
    its original right-hand sides rather than by a choice of evaluation order. -/
theorem lowerGroup_correct (bs : List (Binding Expr)) (body : Expr) (scope : List String)
    (p : Pos) (t : Term) (h : lowerExpr (.letIn bs body) scope p = .ok t)
    (rhsIH : ∀ x rhs, Binding.assign (.named x) rhs ∈ bs → ∀ r,
      lowerExpr rhs (Surface.names bs ++ scope) p = .ok r → ∀ σ out,
      Surface.Observes rhs (Surface.names bs ++ scope) p σ out ↔ eval r σ = out)
    (bodyIH : ∀ b, lowerExpr body (Surface.names bs ++ scope) p = .ok b → ∀ σ out,
      Surface.Observes body (Surface.names bs ++ scope) p σ out ↔ eval b σ = out)
    (ρ : Env) (out : Outcome) :
    Surface.Observes (.letIn bs body) scope p ρ out ↔ eval t ρ = out := by
  rw [lowerExpr] at h
  split at h
  · contradiction
  · simp only [bind_success] at h
    obtain ⟨names, hn, ds, hd, hs⟩ := h
    have ⟨named, he⟩ := collectNames_correct (p := p) (bs := bs) hn
    subst names
    have aligned := align (bs := bs) (scope := Surface.names bs ++ scope) (p := p) hd
    split at hs
    · exact (unsupported_ne_ok hs).elim
    · rename_i order horder
      simp only [bind_success, pure_success] at hs
      obtain ⟨b, hb, rfl⟩ := hs
      obtain ⟨existsSolution, transfer⟩ := schedule_correct horder ρ
      rw [Surface.Observes]
      constructor
      · rintro ⟨_, σ, bound, inherited, observed⟩
        have s : Solution ρ ds σ := by
          constructor
          · intro q d hmem
            obtain ⟨rhs, hm, hl⟩ := aligned.backward d.1 d.2 hmem
            exact ((rhsIH d.1 rhs hm d.2 hl σ _).mp (bound d.1 rhs hm q)).symm
          · intro q x hx
            apply inherited q x
            intro rhs hm
            obtain ⟨r, hr, _⟩ := aligned.forward x rhs hm
            exact hx r hr
        exact (transfer σ s b).trans ((bodyIH b hb σ out).mp observed)
      · intro hbody
        let σ := materialize ρ order
        refine ⟨named, σ, ?_, ?_, ?_⟩
        · intro x rhs hm q
          obtain ⟨r, hr, hl⟩ := aligned.forward x rhs hm
          exact (rhsIH x rhs hm r hl σ _).mpr (existsSolution.bound q (x,r) hr).symm
        · intro q x hx
          apply existsSolution.inherited q x
          intro r hr
          obtain ⟨rhs, hm, _⟩ := aligned.backward x r hr
          exact hx rhs hm
        · exact (bodyIH b hb σ out).mpr ((transfer σ existsSolution b).symm.trans hbody)

end NixLean.Pipeline
