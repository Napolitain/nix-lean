import NixLean.Proofs.ImportSymbols
import NixLean.Proofs.EvalState
import NixLean.Eval.Force

/-! Compare replay of a staged import with direct evaluation of the same
    intern operations. The two parser runs must supply the same stream. -/
namespace NixLean.Parser.SymbolView

open Std.DHashMap.Internal in
private theorem intern_present (base : Symbols) (name : String) (h : base.contains name) :
    base.intern name = base := by
  rcases base with ⟨⟨raw, wf⟩⟩
  simp only [Std.HashMap.contains, Std.DHashMap.contains, Raw₀.contains_eq_containsₘ] at h
  simp only [Symbols.intern, Std.HashMap.insertIfNew, Std.DHashMap.insertIfNew,
    Std.HashMap.mk.injEq, Std.DHashMap.mk.injEq]
  rw [Raw₀.insertIfNew_eq_insertIfNewₘ, Raw₀.insertIfNewₘ, ite_eq_left h]

private def Ready (base : Symbols) (v : SymbolView) : Prop :=
  v.inherited = some base ∧ ∀ k, (base.commit v.added).contains k =
    (base.contains k || v.ids.contains k)

private theorem ready_init (base : Symbols) : Ready base {inherited := some base} := by
  simp [Ready, Symbols.commit]

private theorem ready_step (base : Symbols) (v : SymbolView) (ready : Ready base v)
    (k : String) :
    Ready base (v.intern k) ∧ base.commit (v.intern k).added = (base.commit v.added).intern k := by
  rw [intern, ready.1]
  dsimp only
  split
  · rename_i h
    exact ⟨ready, (intern_present _ k (by rw [ready.2]; exact h)).symm⟩
  · have push : base.commit (v.added.push k) = (base.commit v.added).intern k := by
      rw [Symbols.commit, Array.foldl_push]
      rfl
    refine ⟨⟨rfl, ?_⟩, push⟩
    intro name
    dsimp only
    rw [push]
    simp only [Symbols.intern, Std.HashMap.contains_insertIfNew, ready.2]
    ac_rfl

private theorem replay (base : Symbols) (v : SymbolView) (ready : Ready base v)
    (names : List String) : base.commit (names.foldl intern v).added =
      names.foldl Symbols.intern (base.commit v.added) := by
  induction names generalizing v with
  | nil => rfl
  | cons name names ih =>
    have step := ready_step base v ready name
    rw [List.foldl_cons, List.foldl_cons, ih _ step.1, step.2]

theorem commit_exact (base : Symbols) (names : List String) :
    base.commit (names.foldl intern {inherited := some base}).added =
      names.foldl Symbols.intern base := by
  rw [replay base _ (ready_init base)]
  simp [Symbols.commit]

end NixLean.Parser.SymbolView

namespace NixLean.Runtime
open Parser

private theorem names_step (names : List String) (s : Machine) (w : Void IO.RealWorld) :
    (names.forM internName) s w =
      .ok () {s with symbols := names.foldl Symbols.intern s.symbols} w := by
  induction names generalizing s with
  | nil => rfl
  | cons name names ih =>
    exact ih {s with symbols := s.symbols.intern name}

/-- Replaying the staged additions before any effectful continuation gives
    exactly the same observation as interning all names one at a time.
    Neither the incoming table nor the continuation needs an invariant. -/
theorem staged_then {α : Type} (names : List String) (next : EvalM α) :
    (do
      let base := (← get).symbols
      let supplied := names.foldl SymbolView.intern {inherited := some base}
      modify fun s => {s with symbols := s.symbols.commit supplied.added}
      next) = (do
        names.forM internName
        next) := by
  funext s w
  change next {s with
    symbols := s.symbols.commit (names.foldl SymbolView.intern {inherited := some s.symbols}).added} w = _
  rw [SymbolView.commit_exact, EvalState.bind_world, names_step]

end NixLean.Runtime
