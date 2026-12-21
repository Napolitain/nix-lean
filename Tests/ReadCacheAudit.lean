import NixLean.Proofs.ReadCache

open NixLean.ReadCache

#print axioms alias_consistency
#print axioms trace_consistent
#print axioms snapshot_consistent
#print axioms trace_transfer
#print axioms probes_exact
#print axioms snapshot_exact
#print axioms fresh_eq_of_agree
#print axioms matches_exact
#print axioms guard_exact
#print axioms refresh_valid
#print axioms refresh_correct
#print axioms hit_exact
#print axioms policy_change_miss
#print axioms changed_path_miss
#print axioms unknown_miss
#print axioms repeat_hit
#print axioms validate_exact
#print axioms candidate_hit_exact
#print axioms candidate_correct
#print axioms batch_correct

namespace NixLean.ReadCache.Examples

private def policy : Policy :=
  ⟨.pureEval, "/", ["/first", "/second"], some "fixtures", some "v1", 1⟩

private def world (shadow : Bool) : World :=
  { policy
    resolve := fun path =>
      if !shadow && path == "/first/key" then .missing else .target path
    read := fun _ => .file "same" }

private def search : Query :=
  ⟨.var {} "x", [("x", ⟨.search "key", .readFile, {}⟩)]⟩

private def direct : Query :=
  ⟨.var {} "x", [("x", ⟨.direct "/second/key", .readFile, {}⟩)]⟩

/-- Adding an earlier file invalidates the search even with identical
    text. The direct read of the old winning path remains valid. -/
theorem shadow_appears :
    hits (refreshBatch (start [search, direct] (world false)) (world true)) = [false, true] := by
  decide +kernel

private theorem other_text (path text : String) (h : text ≠ "changed") :
    Except.ok (.str "changed") ≠
      project ⟨.direct "/second/key", .readFile, {}⟩ (.found path (.file text)) := by
  change Except.ok (.str "changed") ≠
    (if text.contains '\x00' then
      (.error ⟨"serialization", "Nix strings cannot contain NUL bytes", {}⟩ : Core.Outcome)
     else .ok (.str text))
  split
  · intro wrong
    contradiction
  · intro wrong
    exact h (Core.Scalar.str.inj (Except.ok.inj wrong)).symm

/-- A changed result with exactly the original dependencies cannot hit. -/
theorem fabricated_answer :
    let entry := create direct (world false)
    (refreshCandidate direct (some entry) {entry.data with answer := .ok (.str "changed")}
      (world false)).hit = false := by
  dsimp only
  apply Bool.eq_false_iff.mpr
  intro hit
  have eq := ((candidate_hit_exact _ _ _ _).mp hit).2.2.2
  change Except.ok (.str "changed") =
    probe (world false) ⟨.direct "/second/key", .readFile, {}⟩ at eq
  rw [probe, candidates] at eq
  generalize hp : (if "/second/key".startsWith "/" then "/second/key" else _) = path at eq
  have general (p : String) :
      Except.ok (.str "changed") ≠ project ⟨.direct "/second/key", .readFile, {}⟩
        (resolveFirst (world false) [p]) := by
    rw [resolveFirst, resolveFirst, observe]
    simp only [world, Bool.not_false, Bool.true_and]
    by_cases h : p == "/first/key"
    · rw [ite_eq_left h]
      intro wrong
      contradiction
    · rw [ite_eq_right h]
      exact other_text p "same" (by decide)
  exact general path eq

#print axioms shadow_appears
#print axioms fabricated_answer

end NixLean.ReadCache.Examples
