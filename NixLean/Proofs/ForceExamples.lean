import NixLean.Eval.Interpreter
import NixLean.Proofs.Force
import Lean.PrivateName

namespace NixLean.Runtime

-- Name the private application function in the production dispatcher.
-- This expands to an identifier and leaves the function untouched.
local macro "actualApply!" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `NixLean.Eval.Interpreter `NixLean.Runtime.apply))

/-- At every successor depth all dispatch functions receive the reference
    operations for the remaining depth. Only force itself differs. -/
def forceReferenceOps (prim : Primitives) : Nat → Ops
  | 0 => operations prim 0
  | n+1 =>
    let next := forceReferenceOps prim n
    { eval := eval next
      force := forceReference next
      apply := actualApply! prim next
      equal := equal next
      less := less next
      coerce := coerce next
      render := render next
      deep := deep next }

theorem operations_forceReference (prim : Primitives) (depth : Nat) :
    operations prim depth = forceReferenceOps prim depth := by
  induction depth with
  | zero => rfl
  | succ n ih =>
    have step : force (forceReferenceOps prim n) = forceReference (forceReferenceOps prim n) :=
      funext fun p => funext (force_eq_reference _ p)
    rw [operations, forceReferenceOps, ih, step]

/-- Every observer sees exactly the same IO action under the shared
    production dispatcher and the recursive pre-fusion dispatcher. -/
theorem runWith_forceReference (prim : Primitives) (depth : Nat) (cfg : Config)
    (dir : String) (e : Expr) (observe : Ops → Pos → Value → EvalM String) :
    runWith (sharedOperations prim depth) cfg dir e observe =
    runWith (forceReferenceOps prim depth) cfg dir e observe := by
  rw [sharedOperations_eq, operations_forceReference]

-- These witnesses reduce the concrete evaluator and its initial symbol table.
set_option maxRecDepth 8192

private def selfJob : Work :=
  .expr { frames := .table (.ofList [("x", 0)]) .empty } (.var "x")

private def selfMachine (files : Files) : Machine :=
  { config := { files }, heap := #[.suspended selfJob] }

private def loopError : Diagnostic := ⟨"recursion", "infinite recursion encountered", {}⟩

theorem force_self (files : Files) (prim : Primitives) :
    (force (operations prim 4) {} 0).run.run (selfMachine files) =
      pure (.error loopError, { selfMachine files with
        heap := #[.evaluated (.error loopError)]
        stats := { forced := 1, expressions := 1 } }) := by
  rfl

/-- A witness using the very closure environment installed by the interpreter.
    The unused branch is arbitrary. No validation of that branch is claimed. -/
theorem conditional_lazy (files : Files) (prim : Primitives) (unused : Expr) :
    let env : Env := { frames := .table (.ofList [("b", 0)]) .empty }
    let s : Machine := { config := { files }, heap := #[.evaluated (.ok (.bool true))] }
    let test := Expr.ifThenElse (.var "b") (.int 42) unused
    ((operations prim 5).eval env test).run.run s =
      pure (.ok (.int 42), { s with stats := { expressions := 3, hits := 1 } }) := by
  rfl

/-- Two occurrences of the same delayed application share its one result.
    The captured variable x comes from the outer closure. -/
theorem captured_thunk (files : Files) (prim : Primitives) :
    let add := Expr.lambda (.simple "x") (.lambda (.simple "y") (.binary .add (.var "x") (.var "y")))
    let call := Expr.app (.app add (.int 20)) (.int 1)
    let twice := Expr.lambda (.simple "z") (.binary .add (.var "z") (.var "z"))
    let program := Expr.app twice call
    let s : Machine := { config := { files } }
    ((operations prim 20).eval {} program).run.run s =
      pure (.ok (.int 42), { s with
        heap := #[.evaluated (.ok (.int 21)), .evaluated (.ok (.int 20)), .evaluated (.ok (.int 1))]
        stats := { expressions := 12, forced := 1, hits := 3, applications := 3 } }) := by
  rfl

end NixLean.Runtime
