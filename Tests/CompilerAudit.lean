import NixLean.Proofs.Surface

open NixLean.Core NixLean.Compiler

#print axioms checked_exact
#print axioms checked_overflow
#print axioms div_exact
#print axioms append_exact
#print axioms eval_congr
#print axioms unused_let
#print axioms solution_step
#print axioms independent_iff
#print axioms schedule_correct
#print axioms foldUnary_correct
#print axioms foldBinary_correct
#print axioms defer_large_string
#print axioms fold_small_append
#print axioms optimize_literalBytes
#print axioms optimize_correct
#print axioms optimize_disabled
#print axioms encode_size
#print axioms resolve_correct
#print axioms emit_correct
#print axioms compile_correct
#print axioms compile_group_correct
#print axioms NixLean.VM.check_exact
#print axioms checked_compile_correct
#print axioms NixLean.Pipeline.lowerBinary_correct
#print axioms NixLean.Pipeline.lowerGroup_correct
#print axioms NixLean.Pipeline.lowerExpr_correct
#print axioms NixLean.Pipeline.surface_correct
#print axioms NixLean.Pipeline.parsed_correct

namespace NixLean.Examples

private def returnsInt (e : Expr) (n : Int64) : Bool :=
  match Pipeline.lower e with
  | .error _ => false
  | .ok t =>
    match Core.eval t [] with
    | .ok (.int x) => decide (x = n)
    | _ => false

private theorem returnsInt_sound {e : Expr} {n : Int64} (h : returnsInt e n) :
    ∃ t, Pipeline.lower e = .ok t ∧ Surface.Observes e [] {} [] (.ok (.int n)) ∧
      ∀ opts, VM.execute (Pipeline.compileWith t opts) = .ok (.int n) := by
  unfold returnsInt at h
  split at h
  · contradiction
  · rename_i t ht
    split at h
    · rename_i x hx
      have he := of_decide_eq_true h
      subst x
      have obs := (Pipeline.lowerExpr_correct ht [] _).mpr hx
      exact ⟨t, ht, obs, fun opts => (Pipeline.surface_correct ht opts _).mp obs⟩
    · contradiction

/-- Kernel reduction of the parser and lowerer witnesses the executable
    premise of the general theorem on actual input, including a lazy error. -/
theorem conditional_text :
    ∃ e t, parse "if true then 42 else throw \"bad\"" = .ok e ∧
      Pipeline.lower e = .ok t ∧ Surface.Observes e [] {} [] (.ok (.int 42)) ∧
      ∀ opts, VM.execute (Pipeline.compileWith t opts) = .ok (.int 42) := by
  have h : (match parse "if true then 42 else throw \"bad\"" with
      | .error _ => false
      | .ok e => returnsInt e 42) = true := by decide +kernel
  split at h
  · contradiction
  · rename_i e he
    obtain ⟨t, ht, more⟩ := returnsInt_sound h
    exact ⟨e, t, he, ht, more⟩

/-- Surface tree for `let x = 20; in (y: x + y) 22`. -/
def lexical : Expr :=
  .letIn [.assign (.named "x") (.int 20)]
    (.app (.lambda (.simple "y") (.binary .add (.var "x") (.var "y"))) (.int 22))

theorem lexical_application :
    ∃ t, Pipeline.lower lexical = .ok t ∧
      Surface.Observes lexical [] {} [] (.ok (.int 42)) ∧
      ∀ opts, VM.execute (Pipeline.compileWith t opts) = .ok (.int 42) :=
  returnsInt_sound (by decide +kernel)

private def compileText (text : String) : Except Diagnostic VM.Code := do
  let t ← Pipeline.lower (← parse text)
  return Pipeline.compileWith t {}

set_option maxRecDepth 8192 in
/-- The actual parser, lowering and compiler reduce this closed guard to
    a single result. Its alternative would fail if evaluated. -/
theorem literal_text :
    compileText "if (\"k\" + \"42\" == \"k42\") == true then 42 else throw \"bad\"" =
      .ok (.push (.int 42) .halt) := by
  rfl'

/-- The runtime byte limit remains observable exactly on demand, even for
    inputs much larger than the compiler's folding cap. -/
theorem append_demand (p : Pos) (x y : String) (opts : Optimizations) :
    let t := Term.binary p .add (.literal (.str x)) (.literal (.str y))
    VM.execute (compile t opts) =
      (if x.utf8ByteSize + y.utf8ByteSize ≤ 16 * 1024 * 1024 then .ok (.str (x ++ y))
       else .error ⟨"resource", "scalar string exceeds 16 MiB", p⟩) ∧
    VM.execute (compile (.branch p (.literal (.bool false)) t (.literal (.int 42))) opts) =
      .ok (.int 42) := by
  intro t
  rw [compile_correct, compile_correct]
  exact ⟨rfl, rfl⟩

#print axioms literal_text
#print axioms append_demand
#print axioms conditional_text
#print axioms lexical_application

end NixLean.Examples
