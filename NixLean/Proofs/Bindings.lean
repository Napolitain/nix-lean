import NixLean.Compiler.Bindings
import NixLean.Proofs.Scalar

namespace NixLean.Core

private theorem unique_name {ds : List Defn} {a b : Defn}
    (hu : (ds.map Prod.fst).Nodup) (ha : a ∈ ds) (hb : b ∈ ds) (he : a.1 = b.1) :
    a = b := by
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    simp only [List.map_cons, List.nodup_cons] at hu
    rcases List.mem_cons.mp ha with rfl | ha'
    · rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact False.elim (hu.1 (List.mem_map.mpr ⟨_, hb, he.symm⟩))
    · rcases List.mem_cons.mp hb with rfl | hb
      · exact False.elim (hu.1 (List.mem_map.mpr ⟨_, ha', he⟩))
      · exact ih hu.2 ha' hb

private theorem outside_ready {ds : List Defn} {d : Defn} (hr : ready ds d)
    {x : String} (hx : d.2.free x) : ∀ t, (x,t) ∉ ds := by
  intro t ht
  have := List.all_eq_true.mp hr (x,t) ht
  simp [hx] at this

private theorem lookup_other (ρ : Env) (d : Defn) (p : Pos) (x : String) (h : x ≠ d.1) :
    lookup p x ((d.1, fun _ => eval d.2 ρ) :: ρ) = lookup p x ρ := by
  simp [lookup, List.lookup_cons, beq_eq_false_iff_ne.mpr h]

/-- Pulling a ready definition out of the group preserves its entire system
    of simultaneous equations, including equations with error outcomes. -/
theorem solution_step {ds : List Defn} {d : Defn} (hd : d ∈ ds)
    (hu : (ds.map Prod.fst).Nodup) (hr : ready ds d) (outer ρ : Env) :
    Solution outer ds ρ ↔
      Solution ((d.1, fun _ => eval d.2 outer) :: outer) (remaining d.1 ds) ρ := by
  constructor
  · intro s
    constructor
    · intro p z hz
      exact s.bound p z (List.mem_filter.mp hz).1
    · intro p x hout
      by_cases h : x = d.1
      · subst x
        rw [s.bound p d hd]
        have he : eval d.2 ρ = eval d.2 outer :=
          eval_congr _ fun q y hy => s.inherited q y (outside_ready hr hy)
        simp [lookup, he]
      · rw [lookup_other outer d p x h]
        apply s.inherited
        intro t ht
        exact hout t (List.mem_filter.mpr ⟨ht, bne_iff_ne.mpr h⟩)
  · intro s
    have inh : ∀ p x, (∀ t, (x,t) ∉ ds) → lookup p x ρ = lookup p x outer := by
      intro p x hx
      have h : x ≠ d.1 := by
        intro he
        subst x
        exact hx d.2 hd
      rw [s.inherited p x (fun t ht => hx t (List.mem_filter.mp ht).1),
        lookup_other outer d p x h]
    refine ⟨?_, inh⟩
    intro p z hz
    by_cases h : z.1 = d.1
    · have he := unique_name hu hz hd h
      subst z
      have heval : eval d.2 ρ = eval d.2 outer :=
        eval_congr _ fun q y hy => inh q y (outside_ready hr hy)
      rw [s.inherited p d.1 (by simp [remaining]), heval]
      simp [lookup]
    · exact s.bound p z (List.mem_filter.mpr ⟨hz, bne_iff_ne.mpr h⟩)

/-- The environment assembled by a successful schedule. -/
def materialize (ρ : Env) : List Defn → Env
  | [] => ρ
  | d :: ds => materialize ((d.1, fun _ => eval d.2 ρ) :: ρ) ds

/-- Hash-based dependency checking agrees with the free-variable test,
    including lexical shadowing inside a nested let. -/
theorem independent_iff (blocked : Std.HashSet String) (t : Term) :
    independent blocked t ↔ ∀ x ∈ blocked, t.free x = false := by
  induction t generalizing blocked with
  | literal | fail => simp [independent, Term.free]
  | var p x =>
    simp only [independent, Term.free, Bool.not_eq_true', beq_iff_eq,
      ← Bool.not_eq_true, Std.HashSet.contains_iff_mem]
    constructor
    · exact fun h y hy he => h (he ▸ hy)
    · exact fun h hx => h x hx rfl
  | unary p op arg ih => exact ih blocked
  | binary p op l r ihl ihr =>
    simp [independent, Term.free, ihl, ihr, forall_and]
  | branch p c y n ihc ihy ihn =>
    simp [independent, Term.free, ihc, ihy, ihn, forall_and]
  | let1 x r b ihr ihb =>
    simp only [independent, Term.free, Bool.and_eq_true, Bool.or_eq_false_iff, ihr, ihb,
      Bool.and_eq_false_imp, bne_iff_ne, Std.HashSet.mem_erase, beq_eq_false_iff_ne]
    constructor
    · intro h y hy
      exact ⟨h.1 y hy, fun hne => h.2 y ⟨Ne.symm hne, hy⟩⟩
    · intro h
      exact ⟨fun y hy => (h y hy).1, fun y hy => (h y hy.2).2 (Ne.symm hy.1)⟩

private theorem schedulePending_correct {blocked : Std.HashSet String} {ds order : List Defn}
    (hu : (ds.map Prod.fst).Nodup) (hb : ∀ d ∈ ds, d.1 ∈ blocked)
    (hs : schedulePending blocked ds = some order) (outer : Env) :
    Solution outer ds (materialize outer order) ∧
    ∀ ρ, Solution outer ds ρ → ∀ body, eval (nest order body) outer = eval body ρ := by
  induction blocked, ds using schedulePending.induct generalizing order outer with
  | case1 blocked ds h =>
    rw [schedulePending, ite_eq_left h] at hs
    cases hs
    rw [List.isEmpty_iff.mp h]
    constructor
    · exact ⟨by simp, by simp [materialize]⟩
    · intro ρ s body
      apply eval_congr body
      exact fun q y _ => (s.inherited q y (by simp)).symm
  | case2 blocked ds h hnone =>
    rw [schedulePending, ite_eq_right h] at hs
    split at hs
    · contradiction
    · grind
  | case3 blocked ds h d hsome ih =>
    rw [schedulePending, ite_eq_right h] at hs
    split at hs
    · contradiction
    · rename_i d' hsome'
      have : d' = d := Option.some.inj (hsome'.symm.trans hsome)
      subst d'
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨tail, ht, rfl⟩ := hs
      have hr : ready ds d := by
        apply List.all_eq_true.mpr
        intro z hz
        have found := List.find?_some hsome
        exact (Bool.not_eq_true' _).mpr
          ((independent_iff blocked d.2).mp found z.1 (hb z hz))
      have step := solution_step (List.mem_of_find?_eq_some hsome) hu hr outer
      have hu' : ((remaining d.1 ds).map Prod.fst).Nodup :=
        hu.sublist (.map _ List.filter_sublist)
      have hb' : ∀ z ∈ remaining d.1 ds, z.1 ∈ blocked.erase d.1 := by
        intro z hz
        have ⟨hmem, hne⟩ := List.mem_filter.mp hz
        exact Std.HashSet.mem_erase.mpr
          ⟨beq_eq_false_iff_ne.mpr (Ne.symm (bne_iff_ne.mp hne)), hb z hmem⟩
      have ⟨existence, transfer⟩ := ih hu' hb' ht ((d.1, fun _ => eval d.2 outer) :: outer)
      constructor
      · exact (step _).mpr existence
      · intro ρ s body
        exact transfer ρ ((step _).mp s) body

theorem schedule_correct {ds order : List Defn} (hs : schedule ds = some order)
    (outer : Env) :
    Solution outer ds (materialize outer order) ∧
    ∀ ρ, Solution outer ds ρ → ∀ body, eval (nest order body) outer = eval body ρ := by
  simp only [schedule] at hs
  split at hs
  · rename_i hu
    apply schedulePending_correct hu _ hs outer
    intro d hd
    exact Std.HashSet.mem_ofList.mpr (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨d,hd,rfl⟩))
  · contradiction

end NixLean.Core
