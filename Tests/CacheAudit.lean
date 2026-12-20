import NixLean.Proofs.Cache

open NixLean.Cache

#print axioms dependencies_exact
#print axioms same_exact
#print axioms matches_snapshot
#print axioms snapshot_exact
#print axioms eval_eq_of_agree
#print axioms guard_exact
#print axioms refresh_valid
#print axioms refresh_correct
#print axioms hit_exact
#print axioms repeat_hit
#print axioms batch_correct

namespace NixLean.CacheExamples
open Core

private def x : Term := .var {} "x"
private def y : Term := .var {} "y"
private def old : Inputs := [("x", .ok (.int 20)), ("y", .ok (.int 22))]
private def edit : Inputs := [("x", .ok (.int 21)), ("y", .ok (.int 22))]

/-- Changing x invalidates its sum but preserves the independent y query
    and the query in which a local binder hides x. -/
theorem selective_edit :
    hits (refreshBatch (start [.binary {} .add x y, y, .let1 "x" (.literal .null) x] old) edit) =
      [false, true, true] := by
  decide +kernel

/-- Absence becoming an explicit failure invalidates even if a particular
    use site would produce the very same diagnostic for an absent name. -/
theorem absence_edit :
    (refresh x (some (create x []))
      [("x", .error ⟨"undefined", "undefined variable 'x'", {}⟩)]).hit = false := by
  decide +kernel

#print axioms selective_edit
#print axioms absence_edit

end NixLean.CacheExamples
