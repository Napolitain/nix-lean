import NixLean.Proofs.Dependencies
import NixLean.Proofs.Intersection
import NixLean.Proofs.ForceExamples
import NixLean.Eval.Catalogue
import NixLean.Proofs.Context
import NixLean.Proofs.LazyExamples

open NixLean

#print axioms NixString.append_dependencies
#print axioms NixString.join_dependencies
#print axioms Runtime.globalsFor_eq
#print axioms Runtime.profileGlobals_eq
#print axioms Runtime.update_lookup
#print axioms Runtime.lookup_extended
#print axioms Runtime.lookup_shadowed
#print axioms Runtime.lookup_unshadowed
#print axioms Heap.History.trans
#print axioms Heap.History.size
#print axioms Heap.History.stable
#print axioms Heap.start_marks_reentry
#print axioms Heap.complete_legal
#print axioms Heap.completion_persists
#print axioms Heap.retry_restores
#print axioms Lazy.Step.deterministic
#print axioms Lazy.progress
#print axioms Lazy.tick_iff
#print axioms Lazy.run_iff
#print axioms Lazy.diverges_iff
#print axioms Lazy.Evaluates.history
#print axioms Lazy.Steps.stable
#print axioms Lazy.prefix_shares
#print axioms Lazy.Evaluates.finishes
#print axioms Lazy.run_shares
#print axioms Lazy.ignores_argument
#print axioms Lazy.self_reference
#print axioms Lazy.failed_thunk_shared
#print axioms Lazy.successful_thunk_shared
#print axioms Lazy.recursive_call_diverges
#print axioms Runtime.force_eq_reference
#print axioms Runtime.operations_forceReference
#print axioms Runtime.runWith_forceReference
#print axioms Runtime.force_cached
#print axioms Runtime.force_reentry
#print axioms Runtime.force_suspended
#print axioms Runtime.force_once
#print axioms Runtime.force_retry
#print axioms Runtime.force_self
#print axioms Runtime.conditional_lazy
#print axioms Runtime.captured_thunk
#print axioms Runtime.intersect_fields
#print axioms Runtime.intersect_sites
#print axioms Runtime.intersection_preserves
#print axioms Runtime.update_site
#print axioms NixString.discardOutputs_exact
#print axioms NixString.addOutputs_iff
#print axioms NixString.addOutputs_idempotent
