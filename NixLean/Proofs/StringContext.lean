import NixLean.Runtime.StringContext

/-! Contexts denote sets. Each operation is characterized by membership,
    and none introduces a repeated entry. -/
namespace NixLean.Context

theorem mem_distinct (xs : Context) (d : Dependency) : d ∈ distinct xs ↔ d ∈ xs := by
  unfold distinct
  split
  · exact List.mem_eraseDups
  · rw [Std.HashSet.mem_toList, Std.HashSet.mem_ofList, List.contains_iff_mem]

theorem mem_without (small large : Context) (d : Dependency) :
    d ∈ without small large ↔ d ∈ small ∧ d ∉ large := by
  unfold without
  split <;> simp

theorem mem_merge (a b : Context) (d : Dependency) :
    d ∈ merge a b ↔ d ∈ a ∨ d ∈ b := by
  unfold merge
  split
  · rename_i h
    simp [List.isEmpty_iff.mp h]
  split
  · rename_i h
    simp [List.isEmpty_iff.mp h]
  split <;> rw [List.mem_append, mem_without] <;> by_cases ha : d ∈ a <;> by_cases hb : d ∈ b <;>
    simp [ha, hb]

private theorem mem_foldl (xs : List Context) (acc : Context) (d : Dependency) :
    d ∈ xs.foldl merge acc ↔ d ∈ acc ∨ ∃ x ∈ xs, d ∈ x := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih => simp [ih, mem_merge, or_assoc]

theorem mem_gather (xs : List Context) (d : Dependency) :
    d ∈ gather xs ↔ ∃ x ∈ xs, d ∈ x := by
  have nonempty : (∃ x ∈ xs.filter (!·.isEmpty), d ∈ x) ↔ ∃ x ∈ xs, d ∈ x := by
    constructor
    · rintro ⟨x, hx, hd⟩
      exact ⟨x, (List.mem_filter.mp hx).1, hd⟩
    · rintro ⟨x, hx, hd⟩
      refine ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, hd⟩
      cases x with
      | nil => cases hd
      | cons => rfl
  unfold gather
  dsimp only
  split
  · rw [mem_foldl, ← nonempty]
    simp
  · rw [mem_distinct, List.mem_flatten, ← nonempty]

private theorem nodup_eraseDups (n : Nat) (xs : Context) (h : xs.length ≤ n) :
    xs.eraseDups.Nodup := by
  induction n generalizing xs with
  | zero => simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp h)]
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.eraseDups_cons, List.nodup_cons]
      constructor
      · simp [List.mem_eraseDups]
      · apply ih
        have := List.length_filter_le (fun b => !b == x) xs
        simp only [List.length_cons] at h
        omega

theorem nodup_distinct (xs : Context) : (distinct xs).Nodup := by
  unfold distinct
  split
  · exact nodup_eraseDups _ xs (Nat.le_refl _)
  · exact Std.HashSet.distinct_toList.imp fun h => ne_of_beq_false h

theorem nodup_merge (a b : Context) (ha : a.Nodup) (hb : b.Nodup) : (merge a b).Nodup := by
  have add (x y : Context) (hx : x.Nodup) (hy : y.Nodup) : (without x y ++ y).Nodup := by
    refine List.nodup_append.mpr ⟨?_, hy, ?_⟩
    · unfold without
      split <;> exact hx.filter _
    · intro d hd e he same
      exact ((mem_without x y d).mp hd).2 (same ▸ he)
  unfold merge
  split
  · exact hb
  split
  · exact ha
  split
  · exact add a b ha hb
  · exact add b a hb ha

private theorem nodup_foldl (xs : List Context) (acc : Context) (ha : acc.Nodup)
    (h : ∀ x ∈ xs, x.Nodup) : (xs.foldl merge acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact ha
  | cons x xs ih =>
    exact ih _ (nodup_merge acc x ha (h x (List.mem_cons_self ..)))
      fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem nodup_gather (xs : List Context) (h : ∀ x ∈ xs, x.Nodup) : (gather xs).Nodup := by
  unfold gather
  dsimp only
  split
  · exact nodup_foldl _ [] List.nodup_nil fun x hx => h x (List.mem_filter.mp hx).1
  · exact nodup_distinct _

end NixLean.Context
