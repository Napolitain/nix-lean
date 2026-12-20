import NixLean.Syntax.Parser

namespace NixLean

/-- Discarding the CLI's fresh symbol state gives the exact parser result
    that appears in the compiler preservation theorem, including errors. -/
theorem parse_project (input source : String) :
    (parseWithSymbols input source Parser.initialSymbols).map Prod.fst = parse input source := by
  unfold parseWithSymbols parse Parser.parseTokens
  cases Lexer.lex input source with
  | error => rfl
  | ok tokens =>
    change (Parser.parseTokensWith tokens Parser.initialSymbols).map Prod.fst =
      (Parser.parseTokensWith tokens Parser.initialSymbols >>= fun v => pure v.1)
    cases Parser.parseTokensWith tokens Parser.initialSymbols <;> rfl

namespace Parser.Symbols

/-- Each ID points to a different name and all allocated IDs lie below
    the next allocation. Unobserved map layout plays no role. -/
structure Valid (ids : Symbols) : Prop where
  bounded : ∀ {k : String} {v : Nat}, ids[k]? = some v → v < ids.size
  unique : ∀ {k l : String} {v : Nat}, ids[k]? = some v → ids[l]? = some v → k = l

theorem empty : Valid {} := by
  constructor <;> simp

theorem stable {ids : Symbols} {k : String} {v : Nat}
    (h : ids[k]? = some v) (name : String) : (ids.intern name)[k]? = some v := by
  simp only [intern, Std.HashMap.getElem?_insertIfNew]
  split
  · rename_i cond
    have e : name = k := eq_of_beq cond.1
    have present : k ∈ ids := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [h])
    exact (cond.2 (e.symm ▸ present)).elim
  · exact h

theorem valid_intern {ids : Symbols} (h : Valid ids) (name : String) :
    Valid (ids.intern name) := by
  unfold intern
  constructor
  · intro k v lookup
    rw [Std.HashMap.getElem?_insertIfNew] at lookup
    split at lookup
    · rename_i c
      simp only [Std.HashMap.size_insertIfNew, ite_eq_right c.2]
      cases lookup
      exact Nat.lt_succ_self _
    · exact Nat.lt_of_lt_of_le (h.bounded lookup) Std.HashMap.size_le_size_insertIfNew
  · intro k l v hk hl
    rw [Std.HashMap.getElem?_insertIfNew] at hk hl
    split at hk <;> split at hl
    · rename_i a b
      exact (eq_of_beq a.1).symm.trans (eq_of_beq b.1)
    · cases hk
      exact (Nat.lt_irrefl _ (h.bounded hl)).elim
    · cases hl
      exact (Nat.lt_irrefl _ (h.bounded hk)).elim
    · exact h.unique hk hl

theorem valid_fold (ids : Symbols) (h : Valid ids) (names : List String) :
    Valid (names.foldl intern ids) := by
  induction names generalizing ids with
  | nil => exact h
  | cons name names ih => exact ih _ (valid_intern h name)

theorem initial_valid : Valid initialSymbols :=
  valid_fold {} empty initialNames

theorem impure_valid : Valid impureSymbols :=
  valid_fold {} empty (profileNames true)

theorem fresh_after {ids : Symbols} (h : Valid ids) (name : String) (fresh : name ∉ ids)
    {k : String} {v : Nat} (old : ids[k]? = some v) :
    (ids.intern name)[k]? = some v ∧ v < (ids.intern name).rank name := by
  refine ⟨stable old name, ?_⟩
  simp [intern, rank, Std.HashMap.getD_insertIfNew, fresh, h.bounded old]

end Parser.Symbols
end NixLean
