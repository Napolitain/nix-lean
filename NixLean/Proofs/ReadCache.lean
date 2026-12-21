import NixLean.Runtime.ReadCache
import NixLean.Proofs.Cache

namespace NixLean.ReadCache

/-- An immutable world gives a common object observation for every alias. -/
theorem alias_consistency (w : World) (x y target : String)
    (hx : w.resolve x = .target target) (hy : w.resolve y = .target target) :
    observe w x = observe w y := by
  simp [observe, hx, hy]

/-- Every saved path, positive or negative, agrees with a single world. -/
def Consistent (facts : Facts) (w : World) : Prop :=
  ∀ fact ∈ facts, fact.2 = observe w fact.1

theorem trace_consistent (w : World) (paths : List String) : Consistent (trace w paths) w := by
  induction paths with
  | nil => simp [Consistent, trace]
  | cons path paths ih =>
    rw [trace]
    split <;> simp_all [Consistent]
    exact ih

theorem snapshot_consistent (q : Query) (w : World) : Consistent (snapshot q w).facts w := by
  intro fact hm
  obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hm
  exact trace_consistent _ _ _ h

/-- Agreement on old requests determines the new winner, the full sequence
    of requests and the first failure. No condition on the suffix follows
    or is needed once a non-missing candidate terminates the search. -/
theorem trace_transfer (old new : World) (paths : List String)
    (h : Consistent (trace old paths) new) :
    trace old paths = trace new paths ∧ resolveFirst old paths = resolveFirst new paths := by
  induction paths with
  | nil => exact ⟨rfl, rfl⟩
  | cons path paths ih =>
    have he : observe old path = observe new path :=
      h (path, observe old path) (by simp [trace])
    rw [trace, trace, resolveFirst, resolveFirst, ← he]
    by_cases missing : observe old path = .missing
    · have tail : Consistent (trace old paths) new := by
        intro fact hm
        exact h fact (by simp [trace, missing, hm])
      simp [missing, (ih tail).1, (ih tail).2]
    · simp [missing]

theorem probes_exact (q : Query) (p : Probe) :
    p ∈ probes q ↔ ∃ name, q.term.free name ∧ q.bindings.lookup name = some p := by
  simp [probes, List.mem_filterMap, Cache.dependencies_exact]

/-- This predicate compares only policy and observations reachable from the
    old snapshot. It places no requirement on any new evaluation. -/
def Agree (q : Query) (old new : World) : Prop :=
  old.policy = new.policy ∧ Consistent (snapshot q old).facts new

private theorem trace_agree {q : Query} {old new : World} (h : Agree q old new)
    (p : Probe) (hp : p ∈ probes q) :
    let paths := candidates old.policy p.location
    trace old paths = trace new paths ∧ resolveFirst old paths = resolveFirst new paths := by
  apply trace_transfer
  intro fact hm
  exact h.2 fact (List.mem_flatMap_of_mem hp hm)

theorem snapshot_exact (q : Query) (old new : World) :
    snapshot q old = snapshot q new ↔ Agree q old new := by
  constructor
  · intro eq
    refine ⟨congrArg Snapshot.policy eq, ?_⟩
    rw [eq]
    exact snapshot_consistent _ _
  · intro h
    have facts : ∀ ps : List Probe, (∀ p ∈ ps, p ∈ probes q) →
        ps.flatMap (fun p => trace old (candidates old.policy p.location)) =
        ps.flatMap (fun p => trace new (candidates old.policy p.location)) := by
      intro ps
      induction ps with
      | nil => intro; rfl
      | cons p tail ih =>
        intro sub
        rw [List.flatMap_cons, List.flatMap_cons, (trace_agree h p (sub p (by simp))).1,
          ih (fun x hx => sub x (by simp [hx]))]
    simp only [snapshot, ← h.1, facts _ (fun _ hx => hx)]

private theorem lookup_probe (w : World) (bindings : Bindings) (pos : Pos) (name : String) :
    Core.lookup pos name (environment w bindings) =
    match bindings.lookup name with
    | none => .error ⟨"undefined", s!"undefined variable '{name}'", pos⟩
    | some p => probe w p := by
  induction bindings with
  | nil => rfl
  | cons pair tail ih =>
    obtain ⟨other, p⟩ := pair
    cases h : name == other <;> simp only [Core.lookup, environment, List.map_cons, List.lookup_cons, h]
    exact ih

/-- Core congruence transfers probe agreement under all lexical binders.
    This includes unchosen arms, undefined inputs and complete diagnostics. -/
theorem fresh_eq_of_agree {q : Query} {old new : World} (h : Agree q old new) :
    fresh q old = fresh q new := by
  apply Core.eval_congr
  intro pos name free
  rw [lookup_probe, lookup_probe]
  cases he : q.bindings.lookup name with
  | none => rfl
  | some p =>
    have hp := (probes_exact q p).mpr ⟨name, free, he⟩
    simp only [probe, ← h.1, (trace_agree h p hp).2]

theorem matches_exact (saved : Snapshot) (w : World) :
    matchesWorld saved w ↔ saved.known ∧ saved.policy = w.policy ∧ Consistent saved.facts w := by
  simp [matchesWorld, Consistent, List.all_eq_true, and_assoc]

/-- Provenance ties the observations and the answer to one earlier world.
    This is essential even when all paths are unchanged. -/
theorem guard_exact {q : Query} (entry : Entry q) (w : World) :
    matchesWorld entry.data.saved w ↔ entry.data.saved.known ∧ ValidAt q entry.data w := by
  obtain ⟨old, hs, ha⟩ := entry.origin
  rw [matches_exact, ValidAt, hs, ha, snapshot_exact]
  constructor
  · rintro ⟨known, policy, consistent⟩
    have h : Agree q old w := ⟨policy, consistent⟩
    exact ⟨known, h, fresh_eq_of_agree h⟩
  · rintro ⟨known, agree, _⟩
    exact ⟨known, agree.1, agree.2⟩

theorem refresh_valid (q : Query) (prior : Option (Entry q)) (w : World) :
    ValidAt q (refresh q prior w).entry.data w := by
  cases prior with
  | none => exact ⟨rfl, rfl⟩
  | some e =>
    rw [refresh]
    split
    · rename_i h
      exact ((guard_exact e w).mp h).2
    · exact ⟨rfl, rfl⟩

/-- Arbitrary world changes, errors, incomplete snapshots and cold starts
    are included. There is no successful-evaluation hypothesis. -/
theorem refresh_correct (q : Query) (prior : Option (Entry q)) (w : World) :
    (refresh q prior w).entry.data.answer = fresh q w :=
  (refresh_valid q prior w).2

theorem hit_exact {q : Query} (e : Entry q) (old new : World) (h : ValidAt q e.data old) :
    (refresh q (some e) new).hit ↔ (snapshot q old).known ∧ Agree q old new := by
  have he : (refresh q (some e) new).hit = matchesWorld e.data.saved new := by
    rw [refresh]
    split <;> simp_all
  rw [he, h.1, matches_exact]
  rfl

theorem policy_change_miss {q : Query} (e : Entry q) (old new : World)
    (h : ValidAt q e.data old) (change : old.policy ≠ new.policy) :
    (refresh q (some e) new).hit = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  exact change ((hit_exact e old new h).mp hit).2.1

theorem changed_path_miss {q : Query} (e : Entry q) (old new : World)
    (h : ValidAt q e.data old) (path : String) (value : Observation)
    (recorded : (path, value) ∈ (snapshot q old).facts) (change : value ≠ observe new path) :
    (refresh q (some e) new).hit = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  exact change (((hit_exact e old new h).mp hit).2.2 (path, value) recorded)

theorem unknown_miss (q : Query) (prior : Option (Entry q)) (w : World)
    (unknown : (snapshot q w).known = false) : (refresh q prior w).hit = false := by
  cases prior with
  | none => rfl
  | some e =>
    rw [refresh]
    split
    · rename_i h
      obtain ⟨known, hs, _⟩ := (guard_exact e w).mp h
      rw [hs, unknown] at known
      contradiction
    · rfl

/-- A known snapshot becomes reusable even when its outcome is an error. -/
theorem repeat_hit (q : Query) (prior : Option (Entry q)) (w : World)
    (known : (snapshot q w).known) :
    (refresh q (some (refresh q prior w).entry) w).hit := by
  apply (hit_exact _ w w (refresh_valid q prior w)).mpr
  exact ⟨known, rfl, snapshot_consistent q w⟩

theorem validate_exact {q : Query} (trusted : Option (Entry q)) (raw : Payload) (e : Entry q) :
    validate trusted raw = some e ↔ trusted = some e ∧ raw = e.data := by
  cases trusted with
  | none => simp [validate]
  | some x =>
    have exactData (a b : Payload) :
        (decide (a.saved = b.saved) && Cache.same (some a.answer) (some b.answer)) = true ↔
          a = b := by
      cases a
      cases b
      simp [Cache.same_exact]
    rw [validate]
    split
    · rename_i h
      rw [exactData] at h
      simp only [Option.some.injEq]
      exact ⟨fun hxe => ⟨hxe, hxe ▸ h⟩, And.left⟩
    · rename_i h
      rw [exactData] at h
      simp only [reduceCtorEq, false_iff, Option.some.injEq]
      rintro ⟨rfl, rfl⟩
      exact h rfl

/-- Reuse from a proposed payload requires all three checks. There must
    be a trusted witness, exact payload agreement and fresh dependencies. -/
theorem candidate_hit_exact (q : Query) (trusted : Option (Entry q)) (raw : Payload) (w : World) :
    (refreshCandidate q trusted raw w).hit ↔
      (∃ e, trusted = some e ∧ raw = e.data) ∧ raw.saved.known ∧ ValidAt q raw w := by
  unfold refreshCandidate
  cases h : validate trusted raw with
  | none =>
    have absent : ¬ ∃ e, trusted = some e ∧ raw = e.data := by
      rintro ⟨e, proof⟩
      have someEntry := (validate_exact _ _ _).mpr proof
      rw [h] at someEntry
      contradiction
    simp [absent, refresh]
  | some e =>
    obtain ⟨rfl, rfl⟩ := (validate_exact _ _ _).mp h
    rw [← guard_exact]
    have witness : ∃ x, some e = some x ∧ e.data = x.data := ⟨e, rfl, rfl⟩
    rw [and_iff_right witness, refresh]
    split <;> simp_all

theorem candidate_correct (q : Query) (trusted : Option (Entry q)) (raw : Payload) (w : World) :
    (refreshCandidate q trusted raw w).entry.data.answer = fresh q w :=
  refresh_correct _ _ _

theorem batch_correct (items : List Item) (w : World) :
    (refreshBatch items w).map Item.query = items.map Item.query ∧
    answers (refreshBatch items w) = items.map (fun i => fresh i.query w) ∧
    ∀ i ∈ refreshBatch items w, ValidAt i.query i.update.entry.data w := by
  constructor
  · simp [refreshBatch, Function.comp_def]
  constructor
  · simp [answers, refreshBatch, Function.comp_def, refresh_correct]
  · intro i hi
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp hi
    exact refresh_valid old.query (some old.update.entry) w

end NixLean.ReadCache
