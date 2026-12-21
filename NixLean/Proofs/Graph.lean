import NixLean.Store.Graph

/-! Exact reachable plans and missing targets of the production graph traversal. -/
namespace NixLean.Store.GraphProof
open Std

/-- Edges point to derivation references. An edge may lead to a plan
    absent from the table. Ordinary source paths do not extend a path. -/
def Edge (plans : Graph) (parent child : String) : Prop :=
  ∃ node, plans[parent]? = some node ∧ child ∈ node.references ∧ child.endsWith ".drv"

/-- Finite paths of any length. Even a missing root is reachable. -/
inductive Reaches (plans : Graph) (root : String) : String → Prop where
  | start : Reaches plans root root
  | next {src dst} : Reaches plans root src → Edge plans src dst → Reaches plans root dst

def Missing (plans : Graph) (root : String) : Prop :=
  ∃ path, Reaches plans root path ∧ path ∉ plans

/-- No reachable entry is omitted, no unreachable entry is included,
    and every reachable entry is returned verbatim. -/
structure Exact (plans : Graph) (root : String) (result : Graph) : Prop where
  members : ∀ path, path ∈ result ↔ Reaches plans root path
  entry : ∀ path, path ∈ result → result[path]? = plans[path]?

inductive Outcome (plans : Graph) (root : String) : Except String Graph → Prop where
  | found {result} : Exact plans root result → Outcome plans root (.ok result)
  | missing : Missing plans root →
      Outcome plans root (.error "no read-only plan for a referenced derivation")

variable {plans result : Graph} {root path : String} {seen : Names} {todo : List String}

private structure Partition (result : Graph) (seen : Names) (todo : List String) : Prop where
  split : ∀ x, x ∈ seen ↔ x ∈ result ∨ x ∈ todo
  fresh : ∀ x, x ∈ todo → x ∉ result
  unique : todo.Nodup

private structure Valid (plans : Graph) (root : String) (result : Graph)
    (seen : Names) (todo : List String) : Prop extends Partition result seen todo where
  origin : root ∈ seen
  sound : ∀ x, x ∈ seen → Reaches plans root x
  closed : ∀ x, x ∈ result → ∀ y, Edge plans x y → y ∈ seen
  entry : ∀ x, x ∈ result → result[x]? = plans[x]?

private theorem initial (plans : Graph) (root : String) :
    Valid plans root ∅ ((∅ : Names).insert root) [root] := by
  constructor
  · constructor
    · intro x
      simp [TreeSet.mem_insert]
      exact eq_comm
    · simp
    · simp
  · simp
  · intro x h
    have := (show root = x by simpa [TreeSet.mem_insert] using h)
    subst x
    exact .start
  · simp
  · simp

private theorem subset (plans result : Graph)
    (entry : ∀ x, x ∈ result → result[x]? = plans[x]?) (x : String)
    (present : x ∈ result) : x ∈ plans := by
  rwa [TreeMap.mem_iff_isSome_getElem?, ← entry x present, ← TreeMap.mem_iff_isSome_getElem?]

private theorem size_bound (v : Valid plans root result seen todo) :
    result.size ≤ plans.size := by
  rw [← TreeMap.length_keys, ← TreeMap.length_keys]
  apply result.nodup_keys.length_le_of_subset
  intro x member
  rw [TreeMap.mem_keys] at member ⊢
  exact subset plans result v.entry x member

private theorem Partition.pop (h : Partition result seen (path :: todo)) (node : GraphNode) :
    Partition (result.insert path node) seen todo := by
  obtain ⟨avoid, unique⟩ := List.nodup_cons.mp h.unique
  constructor
  · intro x
    simp only [h.split, TreeMap.mem_insert, compare_eq_iff_eq, List.mem_cons]
    grind
  · intro x member yes
    rw [TreeMap.mem_insert, compare_eq_iff_eq] at yes
    rcases yes with rfl | inOld
    · exact avoid member
    · exact h.fresh x (List.mem_cons_of_mem _ member) inOld
  · exact unique

private def add (pending : Names × List String) (dep : String) : Names × List String :=
  if dep.endsWith ".drv" && !pending.1.contains dep then
    (pending.1.insert dep, dep :: pending.2)
  else pending

private theorem enqueue (h : Partition result seen todo) (d : String) :
    let added := add (seen, todo) d
    Partition result added.1 added.2 ∧
      ∀ x, x ∈ added.1 ↔ x ∈ seen ∨ x = d ∧ d.endsWith ".drv" := by
  dsimp only [add]
  split
  next cond =>
    have proper : d.endsWith ".drv" := (Bool.and_eq_true _ _ |>.mp cond).1
    have unseen : d ∉ seen := by
      intro hd
      simp [TreeSet.contains_iff_mem.mpr hd] at cond
    have free : d ∉ result := fun hmem => unseen ((h.split d).mpr (.inl hmem))
    have absent : d ∉ todo := fun hmem => unseen ((h.split d).mpr (.inr hmem))
    refine ⟨⟨?_, ?_, List.nodup_cons.mpr ⟨absent, h.unique⟩⟩, ?_⟩
    · intro x
      simp only [TreeSet.mem_insert, compare_eq_iff_eq, h.split, List.mem_cons]
      grind
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | mem
      · exact free
      · exact h.fresh _ mem
    · intro x
      simp only [TreeSet.mem_insert, compare_eq_iff_eq, proper, and_true]
      grind
  next cond =>
    refine ⟨h, fun x => ⟨Or.inl, ?_⟩⟩
    rintro (member | ⟨rfl, proper⟩)
    · exact member
    · simpa [proper, TreeSet.contains_iff_mem] using cond

private theorem addAll (h : Partition result seen todo) (refs : List String) :
    let next := refs.foldl add (seen, todo)
    Partition result next.1 next.2 ∧
      ∀ x, x ∈ next.1 ↔ x ∈ seen ∨ x ∈ refs ∧ x.endsWith ".drv" := by
  induction refs generalizing seen todo with
  | nil => exact ⟨h, by simp⟩
  | cons d refs ih =>
    obtain ⟨updated, single⟩ := enqueue h d
    obtain ⟨after, all⟩ := ih updated
    refine ⟨after, ?_⟩
    intro x
    simp only [List.foldl_cons, all, single, List.mem_cons]
    grind

private theorem visit (v : Valid plans root result seen (path :: todo)) {node : GraphNode}
    (found : plans[path]? = some node) :
    let next := node.references.toList.foldl add (seen, todo)
    Valid plans root (result.insert path node) next.1 next.2 ∧
      (result.insert path node).size = result.size + 1 := by
  have reached : Reaches plans root path := v.sound path ((v.split path).mpr (.inr (by simp)))
  obtain ⟨after, frontier⟩ := addAll (v.toPartition.pop node) node.references.toList
  refine ⟨⟨after, (frontier root).mpr (.inl v.origin), ?_, ?_, ?_⟩, ?_⟩
  · intro x member
    rcases (frontier x).mp member with old | ⟨ref, proper⟩
    · exact v.sound x old
    · exact .next reached ⟨node, found, TreeSet.mem_toList.mp ref, proper⟩
  · intro x member y edge
    rw [TreeMap.mem_insert, compare_eq_iff_eq] at member
    apply (frontier y).mpr
    rcases member with rfl | old
    · obtain ⟨other, read, ref, proper⟩ := edge
      rw [found] at read
      cases read
      exact .inr ⟨TreeSet.mem_toList.mpr ref, proper⟩
    · exact .inl (v.closed x old y edge)
  · intro x member
    rw [TreeMap.mem_insert, compare_eq_iff_eq] at member
    simp only [TreeMap.getElem?_insert, compare_eq_iff_eq]
    split
    next same =>
      rw [← same]
      exact found.symm
    next ne => exact v.entry x (member.resolve_left ne)
  · rw [TreeMap.size_insert, ite_eq_right]
    exact fun yes => v.fresh path (by simp) (TreeMap.mem_iff_contains.mpr yes)

private theorem finished (v : Valid plans root result seen []) : Exact plans root result := by
  have done : ∀ x, x ∈ seen ↔ x ∈ result := by simpa using v.split
  refine ⟨fun x => ⟨fun hx => v.sound x ((done x).mpr hx), ?_⟩, v.entry⟩
  intro reaches
  induction reaches with
  | start => exact (done root).mp v.origin
  | next _ edge ih => exact (done _).mp (v.closed _ ih _ edge)

private abbrev Cursor := Option Graph × Graph × Names × List String

/-- Sufficient rules for the two loops generated by Lean's do notation.
    At most one iteration per plan, plus a final empty or missing visit. -/
private theorem loop (plans : Graph) (root : String)
    (step : Nat → Cursor → Except String (ForInStep Cursor))
    (finish : Cursor → Except String Graph)
    (idle : ∀ i r s, step i (none, r, s, []) = .ok (.done (some r, r, s, [])))
    (accept : ∀ r s, finish (some r, r, s, []) = .ok r)
    (absent : ∀ i r s path rest, plans[path]? = none →
      step i (none, r, s, path :: rest) = .error "no read-only plan for a referenced derivation")
    (advance : ∀ i r s path rest node, plans[path]? = some node →
      let q := node.references.toList.foldl add (s, rest)
      step i (none, r, s, path :: rest) = .ok (.yield (none, r.insert path node, q.1, q.2)))
    (ticks : List Nat) (r : Graph) (s : Names) (pending : List String)
    (v : Valid plans root r s pending) (budget : plans.size < ticks.length + r.size) :
    Outcome plans root (forIn ticks (none, r, s, pending) step >>= finish) := by
  induction ticks generalizing r s pending with
  | nil =>
    have := size_bound v
    simp only [List.length_nil, Nat.zero_add] at budget
    omega
  | cons i ticks ih =>
    rw [List.forIn_cons]
    cases pending with
    | nil =>
      rw [idle]
      change Outcome plans root (finish (some r, r, s, []))
      rw [accept]
      exact .found (finished v)
    | cons path rest =>
      cases found : plans[path]? with
      | none =>
        rw [absent _ _ _ _ _ found]
        have seenPath := (v.split path).mpr (.inr (by simp))
        exact Outcome.missing ⟨path, v.sound _ seenPath, by
          simp [TreeMap.mem_iff_isSome_getElem?, found]⟩
      | some node =>
        obtain ⟨next, incr⟩ := visit v found
        rw [advance _ _ _ _ _ _ found]
        exact ih _ _ _ next (by
          rw [incr]
          simp only [List.length_cons] at budget
          omega)

private theorem inner_eq (refs : Names) (s : Names) (pending : List String)
    (f : String → Names × List String → Except String (ForInStep (Names × List String)))
    (one : ∀ dep q, f dep q = .ok (.yield (add q dep))) :
    forIn refs (s, pending) f = .ok (refs.toList.foldl add (s, pending)) := by
  have eq : f = (fun dep q => pure (.yield (add q dep))) := funext fun dep => funext (one dep)
  rw [TreeSet.forIn_eq_forIn_toList, eq, List.forIn_pure_yield_eq_foldl]
  rfl

/-- The production traversal either returns all and only the reachable plans
    unchanged, or rejects a missing root or transitive derivation reference. -/
theorem reachable_correct (plans : Graph) (root : String) :
    Outcome plans root (reachable plans root) := by
  unfold reachable
  dsimp only
  rw [Legacy.Range.forIn_eq_forIn_range']
  refine loop plans root _ _ ?_ ?_ ?_ ?_ _ _ _ _ (initial plans root) ?_
  · intros
    rfl
  · intros
    rfl
  · intro i r s path rest found
    simp only [TreeMap.get?_eq_getElem?, found]
    rfl
  · intro i r s path rest node found
    simp only [TreeMap.get?_eq_getElem?, found]
    rw [inner_eq node.references s rest]
    · rfl
    · intro dep q
      unfold add
      split <;> rfl
  · simp [Legacy.Range.size]

theorem exact_result (ok : reachable plans root = .ok result) :
    Exact plans root result := by
  have outcome := reachable_correct plans root
  rw [ok] at outcome
  cases outcome with
  | found exactPlans => exact exactPlans

theorem Exact.present (e : Exact plans root result) (reaches : Reaches plans root path) :
    path ∈ plans :=
  subset plans result e.entry path ((e.members path).mpr reaches)

theorem success_iff (plans : Graph) (root : String) :
    (∃ result, reachable plans root = .ok result) ↔
      ∀ path, Reaches plans root path → path ∈ plans := by
  constructor
  · rintro ⟨result, ok⟩ path reaches
    exact (exact_result ok).present reaches
  · intro complete
    have outcome := reachable_correct plans root
    generalize reachable plans root = r at outcome ⊢
    cases outcome with
    | found => exact ⟨_, rfl⟩
    | missing miss =>
      obtain ⟨path, reaches, absent⟩ := miss
      exact False.elim (absent (complete path reaches))

theorem failure_iff (plans : Graph) (root msg : String) :
    reachable plans root = .error msg ↔
      msg = "no read-only plan for a referenced derivation" ∧ Missing plans root := by
  have outcome := reachable_correct plans root
  generalize reachable plans root = r at outcome ⊢
  cases outcome with
  | found e =>
    constructor
    · intro err
      contradiction
    · rintro ⟨_, path, reaches, absent⟩
      exact False.elim (absent (e.present reaches))
  | missing miss =>
    refine ⟨fun err => ⟨(Except.error.inj err).symm, miss⟩, ?_⟩
    rintro ⟨rfl, _⟩
    rfl

theorem never_incomplete (plans : Graph) (root : String) :
    reachable plans root ≠ .error "incomplete derivation graph" := by
  intro err
  have := ((failure_iff plans root _).mp err).1
  contradiction

/-- A plan lookup observes its complete payload, including inert source
    references. No key outside the root's transitive dependencies survives. -/
theorem lookup_iff {node : GraphNode} (ok : reachable plans root = .ok result) :
    result[path]? = some node ↔ Reaches plans root path ∧ plans[path]? = some node := by
  have e := exact_result ok
  constructor
  · intro read
    have mem : path ∈ result := by simp [TreeMap.mem_iff_isSome_getElem?, read]
    exact ⟨(e.members path).mp mem, (e.entry path mem).symm.trans read⟩
  · rintro ⟨reaches, found⟩
    exact (e.entry path ((e.members path).mpr reaches)).trans found

/-- Trimming the plan table preserves the transitive dependency relation
    from the chosen root, even when some paths revisit ancestors. -/
theorem Exact.paths (e : Exact plans root result) :
    Reaches result root path ↔ Reaches plans root path := by
  constructor
  · intro reaches
    induction reaches with
    | start => exact .start
    | @next src dst _ edge ih =>
      obtain ⟨node, read, ref, proper⟩ := edge
      rw [e.entry src ((e.members src).mpr ih)] at read
      exact .next ih ⟨node, read, ref, proper⟩
  · intro reaches
    induction reaches with
    | start => exact .start
    | @next src dst prev edge ih =>
      obtain ⟨node, read, ref, proper⟩ := edge
      rw [← e.entry src ((e.members src).mpr prev)] at read
      exact .next ih ⟨node, read, ref, proper⟩

/-- Repeating extraction from a successfully trimmed table always succeeds
    and gives the same ordered entries, independently of tree shape. -/
theorem idempotent (ok : reachable plans root = .ok result) :
    ∃ again, reachable result root = .ok again ∧ again.Equiv result := by
  have e := exact_result ok
  obtain ⟨again, ok'⟩ := (success_iff result root).mpr fun x path =>
    (e.members x).mpr (e.paths.mp path)
  refine ⟨again, ok', TreeMap.Equiv.of_forall_constGet?_eq fun key => ?_⟩
  have second := exact_result ok'
  by_cases mem : key ∈ result
  · exact second.entry key ((second.members key).mpr (e.paths.mpr ((e.members key).mp mem)))
  · have absent : key ∉ again := fun found =>
      mem (second.present ((second.members key).mp found))
    rw [TreeMap.getElem?_eq_none absent, TreeMap.getElem?_eq_none mem]

end NixLean.Store.GraphProof
