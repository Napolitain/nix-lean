import NixLean.Proofs.InterpreterControl

open NixLean.Runtime

-- Failed actions retain their state. The continuation must not run.
private def failing : EvalState String Nat Nat := do
  modify (· + 3)
  throw "failed"

example : (failing >>= fun n => set n).run.run 5 = pure (.error "failed", 8) := rfl
example : (tryCatch failing (fun _ => get)).run.run 5 = pure (.ok 8, 8) := rfl

#print axioms EvalState.run_world
#print axioms EvalState.bind_world
#print axioms EvalState.catch_world
#print axioms EvalState.lift_world
#print axioms EvalState.lift_bind
#print axioms EvalState.run_ofRun
#print axioms EvalState.prior_ofPrior
#print axioms EvalState.ofPrior_prior
#print axioms EvalState.ext
#print axioms EvalState.run_pure
#print axioms EvalState.run_throw
#print axioms EvalState.run_bind
#print axioms EvalState.run_tryCatch
#print axioms EvalState.prior_pure
#print axioms EvalState.prior_throw
#print axioms EvalState.prior_bind
#print axioms EvalState.prior_map
#print axioms EvalState.prior_tryCatch
#print axioms EvalState.prior_get
#print axioms EvalState.prior_set
#print axioms EvalState.prior_modifyGet
#print axioms EvalState.prior_modify
#print axioms EvalState.prior_lift
#print axioms EvalState.lift_error
#print axioms EvalState.laws
#print axioms NixLean.Interpreter.runWith_prior
