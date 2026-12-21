import NixLean.Proofs.Graph

namespace NixLean.Store.GraphProof

#print axioms reachable_correct
#print axioms exact_result
#print axioms Exact.present
#print axioms success_iff
#print axioms failure_iff
#print axioms never_incomplete
#print axioms lookup_iff
#print axioms Exact.paths
#print axioms idempotent

namespace Examples

private def node (id : String) (refs : List String) : GraphNode :=
  ⟨id, .ofList refs, .ofList [("out", "output-" ++ id)]⟩

private def shared : Graph := .ofList [
  ("root.drv", node "root" ["b.drv", "a.drv", "src"]),
  ("a.drv", node "a" ["c.drv"]),
  ("b.drv", node "b" ["c.drv"]),
  ("c.drv", node "c" ["root.drv", "c.drv"]),
  ("unused.drv", node "unused" ["missing.drv"])]

/-- A diamond, back edge, self-loop and ordinary source. The unused
    derivation references a missing target. -/
theorem shared_cycle :
    (reachable shared "root.drv").map Std.TreeMap.keys =
      .ok ["a.drv", "b.drv", "c.drv", "root.drv"] := by
  rfl'

theorem root_payload :
    (reachable shared "root.drv").map (fun g => g["root.drv"]?) =
      .ok (some (node "root" ["b.drv", "a.drv", "src"])) := by
  rfl'

theorem missing_root :
    reachable ∅ "missing.drv" = .error "no read-only plan for a referenced derivation" := by
  rfl'

theorem missing_target :
    reachable shared "unused.drv" = .error "no read-only plan for a referenced derivation" := by
  rfl'

private def chain : Graph := .ofList [
  ("a.drv", node "a" ["b.drv"]),
  ("b.drv", node "b" ["c.drv"])]

/-- The extra outer iteration can be needed to reject a missing target
    after every node in the input has been visited. -/
theorem last_iteration :
    reachable chain "a.drv" = .error "no read-only plan for a referenced derivation" := by
  rfl'

theorem explicit_path : Missing chain "a.drv" := by
  refine ⟨"c.drv", .next (src := "b.drv") (.next .start ?_) ?_, ?_⟩
  · exact ⟨node "a" ["b.drv"], rfl, by decide, by rfl'⟩
  · exact ⟨node "b" ["c.drv"], rfl, by decide, by rfl'⟩
  · decide

/-- Only references get the suffix test. Even a recorded source named
    with ".drv" in the middle stays out of the result. -/
theorem source_is_inert :
    let plans : Graph := .ofList [
      ("entry", node "root" ["a.drv.tmp"]),
      ("a.drv.tmp", node "unused" ["missing.drv"])]
    (reachable plans "entry").map Std.TreeMap.keys = .ok ["entry"] := by
  rfl'

#print axioms source_is_inert
#print axioms shared_cycle
#print axioms root_payload
#print axioms missing_root
#print axioms missing_target
#print axioms last_iteration
#print axioms explicit_path

end Examples
end NixLean.Store.GraphProof
