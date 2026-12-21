import NixLean.Proofs.Symbols
import NixLean.Syntax.ImportSymbols

namespace NixLean.Parser.SymbolView

private def lookup (base delta : Symbols) (k : String) : Option Nat :=
  match base[k]? with
  | some i => some i
  | none => delta[k]?.map (base.size + ·)

/-- Relate a staged parse, the direct table after the same operations
    and the table obtained by replaying the additions. -/
private structure Agrees (base : Symbols) (v : SymbolView) (full : Symbols) : Prop where
  inherited : v.inherited = some base
  size : base.size + v.ids.size = full.size
  get : ∀ k, lookup base v.ids k = full[k]?
  commit : Std.HashMap.Equiv (base.commit v.added) full
  count : v.added.size = v.ids.size
  order : ∀ i (hi : i < v.added.size),
    base[v.added[i]]? = none ∧ full[v.added[i]]? = some (base.size + i)

private theorem start (base : Symbols) : Agrees base {inherited := some base} base := by
  refine ⟨rfl, by simp, ?_, ?_, by simp, by simp⟩
  · intro k
    simp [lookup]
    cases base[k]? <;> rfl
  · simp [Symbols.commit]

private theorem Agrees.mem {base full : Symbols} {v : SymbolView} (h : Agrees base v full)
    (k : String) : k ∈ full ↔ k ∈ base ∨ k ∈ v.ids := by
  simp only [Std.HashMap.mem_iff_isSome_getElem?, ← h.get, lookup]
  cases base[k]? <;> simp

private theorem Agrees.intern {base full : Symbols} {v : SymbolView} (h : Agrees base v full)
    (k : String) : Agrees base (v.intern k) (full.intern k) := by
  rw [SymbolView.intern, h.inherited]
  dsimp only
  simp only [Bool.or_eq_true, Std.HashMap.contains_iff_mem, ← h.mem]
  split
  · rename_i present
    have same : Std.HashMap.Equiv full (full.intern k) := by
      apply Std.HashMap.Equiv.of_forall_getElem?_eq
      intro key
      simp [Symbols.intern, Std.HashMap.getElem?_insertIfNew, present]
    refine ⟨h.inherited, h.size.trans same.size_eq, fun key => (h.get key).trans same.getElem?_eq,
      h.commit.trans same, h.count, ?_⟩
    intro i hi
    exact ⟨(h.order i hi).1, same.getElem?_eq.symm.trans (h.order i hi).2⟩
  · rename_i fresh
    obtain ⟨unseen, new⟩ := not_or.mp (mt (h.mem k).mpr fresh)
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Symbols.intern, Std.HashMap.size_insertIfNew, new, fresh, Nat.add_assoc, ← h.size]
    · intro key
      by_cases eq : k = key
      · subst key
        simp only [lookup, Std.HashMap.getElem?_eq_none unseen, Symbols.intern,
          Std.HashMap.getElem?_insertIfNew, beq_self_eq_true, true_and, ite_eq_left new,
          ite_eq_left fresh, Option.map_some, h.size]
      · simp [lookup, Symbols.intern, Std.HashMap.getElem?_insertIfNew, eq, ← h.get]
    · change Std.HashMap.Equiv (base.commit (v.added.push k)) (full.intern k)
      rw [Symbols.commit, Array.foldl_push]
      change Std.HashMap.Equiv ((base.commit v.added).intern k) (full.intern k)
      rw [Symbols.intern, Symbols.intern, h.commit.size_eq]
      exact h.commit.insertIfNew _ _
    · simp [Symbols.intern, Std.HashMap.size_insertIfNew, new, h.count]
    · intro i hi
      dsimp only at hi ⊢
      by_cases earlier : i < v.added.size
      · rw [Array.getElem_push_lt earlier]
        exact ⟨(h.order i earlier).1, Symbols.stable (h.order i earlier).2 k⟩
      · rw [Array.size_push] at hi
        have eq : i = v.added.size := by omega
        subst i
        rw [Array.getElem_push_eq]
        exact ⟨Std.HashMap.getElem?_eq_none unseen, by
          rw [Symbols.intern, Std.HashMap.getElem?_insertIfNew, ite_eq_left ⟨by simp, fresh⟩,
            h.count, h.size]⟩

private theorem stream {base full : Symbols} {v : SymbolView} (h : Agrees base v full)
    (names : List String) : Agrees base (names.foldl intern v) (names.foldl Symbols.intern full) := by
  induction names generalizing v full with
  | nil => exact h
  | cons name names ih => exact ih (h.intern name)

/-- At any prefix of any stream of parsed names, all ranks and the
    dynamic-key sentinel agree, and replay assigns exactly the same ID
    to every name. Inherited IDs may be supplied by arbitrary callers. -/
theorem staged_exact (base : Symbols) (names : List String) :
    let view := names.foldl intern {inherited := some base}
    let full := names.foldl Symbols.intern base
    view.size = full.size ∧ (∀ key, view.rank key = full.rank key) ∧
      (∀ key : String, (base.commit view.added)[key]? = full[key]?) := by
  have h := stream (start base) names
  refine ⟨?_, ?_, fun _ => h.commit.getElem?_eq⟩
  · rw [size, h.inherited]
    exact h.size
  · intro key
    simp only [rank, h.inherited, Symbols.rank, Std.HashMap.getD_eq_getD_getElem?, ← h.get, ← h.size, lookup]
    cases base[key]? with
    | some => rfl
    | none =>
      cases (names.foldl intern {inherited := some base}).ids[key]? <;> rfl

/-- Local position zero is the first free inherited ID. Every addition
    was absent from the inherited table, with no gaps or duplicate entries. -/
theorem staged_order (base : Symbols) (names : List String) :
    let view := names.foldl intern {inherited := some base}
    let full := names.foldl Symbols.intern base
    full.size = base.size + view.added.size ∧
      ∀ i (hi : i < view.added.size), base[view.added[i]]? = none ∧
        full[view.added[i]]? = some (base.size + i) := by
  have h := stream (start base) names
  exact ⟨h.size.symm.trans (congrArg (base.size + ·) h.count.symm), h.order⟩

/-- The non-staged entry retains the original direct insertion semantics. -/
theorem direct_exact (base : Symbols) (names : List String) :
    names.foldl intern {ids := base} = {ids := names.foldl Symbols.intern base} := by
  induction names generalizing base with
  | nil => rfl
  | cons name names ih => exact ih (base.intern name)

/-- Validity of the inherited ordering survives any replay, including
    repeated names. -/
theorem valid_commit {base : Symbols} (h : base.Valid) (added : Array String) :
    (base.commit added).Valid := by
  simpa [Symbols.commit] using Symbols.valid_fold base h added.toList

end NixLean.Parser.SymbolView
