import NixLean.Proofs.InterpreterRun
import NixLean.Proofs.InterpreterCertificate

namespace NixLean.Interpreter

#print axioms range_iff
#print axioms checkedInt_correct
#print axioms arithmetic_correct
#print axioms division_exact
#print axioms division_overflow
#print axioms binary_int
#print axioms binary_error_left
#print axioms binary_error_right
#print axioms eval_if
#print axioms eval_if_error
#print axioms eval_assert
#print axioms eval_assert_error
#print axioms assert_once
#print axioms assert_recheck
#print axioms eval_exhausted
#print axioms globals_frame
#print axioms fragment_correct
#print axioms interpreter_vm
#print axioms init_globals
#print axioms run_json
#print axioms run_checked
#print axioms default_capacity
#print axioms depth_exhausted
#print axioms globals_exhausted
#print axioms punctuation_eq
#print axioms certify_complete

namespace Examples
open NixLean.Runtime

private def same : Except Diagnostic String → Except Diagnostic String → Bool
  | .ok x, .ok y => x == y
  | .error ⟨a, b, ⟨c, d, e⟩⟩, .error ⟨u, v, ⟨w, x, y⟩⟩ =>
    a == u && b == v && c == w && d == x && e == y
  | _, _ => false

private theorem same_sound {x y : Except Diagnostic String} (h : same x y) : x = y := by
  rcases x with (⟨a, b, ⟨c, d, e⟩⟩ | x) <;> rcases y with (⟨u, v, ⟨w, m, n⟩⟩ | y) <;>
    simp_all [same, and_assoc]

private def fits (t : Core.Term) (opts : Core.Optimizations) : Bool :=
  let code := Pipeline.compileWith t opts
  code.count ≤ 2000000 && code.depth ≤ 1024

/-- Closed checks reduce only the syntax witness, scalar answer and
    static limits. The general theorems below supply both engine results. -/
private def check (text : String) (n : Nat) (out : Except Diagnostic String) : Bool :=
  match parse text with
  | .ok e =>
    match certify e, Pipeline.lower e with
    | some c, .ok t =>
      c.budget == n && n ≤ 1024 &&
        fits t ⟨false, false⟩ && fits t ⟨false, true⟩ && fits t ⟨true, false⟩ && fits t ⟨true, true⟩ &&
        same ((Core.eval t []).map Pipeline.scalarJSON) out
    | _, _ => false
  | _ => false

/-- The actual text parses, lowering succeeds, all optimization settings
    agree, and the interpreter agrees for arbitrary host services. -/
def Witness (text : String) (n : Nat) (out : Except Diagnostic String) : Prop :=
  ∃ e t, parse text = .ok e ∧ Pipeline.lower e = .ok t ∧
    (∀ opts, Pipeline.execute (Pipeline.compileWith t opts) = out) ∧
    ∀ (prim : Primitives) (files : Files) (cache : Bool) (dir : String),
      ∃ spent, 0 < spent ∧ spent ≤ n ∧
        Runtime.run prim {files, cacheGlobals := cache} dir e .json =
          pure (out, {expressions := spent}, (initial {files, cacheGlobals := cache}).heap.size)

private theorem checked {text : String} {n : Nat} {out : Except Diagnostic String}
    (h : check text n out) : Witness text n out := by
  unfold check at h
  split at h
  · rename_i e parsed
    split at h
    · rename_i c t _ lower
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨rfl, bound⟩, ff⟩, ft⟩, tf⟩, tt⟩, obs⟩ := h
      have expected := same_sound obs
      refine ⟨e, t, parsed, lower, ?_, ?_⟩
      · intro opts
        have ok : fits t opts := by
          rcases opts with ⟨_ | _, _ | _⟩ <;> assumption
        simp only [fits, Bool.and_eq_true, decide_eq_true_eq] at ok
        rw [Pipeline.compileWith, Compiler.checked_compile_correct _ _ ok.1 ok.2, expected]
      · intro prim files cache dir
        obtain ⟨t', h', run⟩ := run_json c.proof prim {files, cacheGlobals := cache} dir 1024
          (default_capacity files cache) bound (Nat.le_trans bound (by decide : 1024 ≤ 2000000))
        rw [lower] at h'
        cases h'
        rw [expected] at run
        exact run
    · contradiction
  · contradiction

theorem lazy_negative :
    Witness "if 1 < 2 then -7 / 3 else 1 / 0" 9 (.ok "-2") :=
  checked (by decide +kernel)

theorem overflow :
    Witness "9223372036854775807 + 1" 3
      (.error ⟨"overflow", "integer overflow", {column := 21}⟩) :=
  checked (by decide +kernel)

theorem failing_assertion :
    Witness "assert 2 == 3; 1 / 0" 7
      (.error ⟨"assertion", "assertion failed", {}⟩) :=
  checked (by decide +kernel)

theorem failing_condition :
    Witness "if 1 / 0 < 2 then 7 else 0" 7
      (.error ⟨"division", "division by zero", {column := 6}⟩) :=
  checked (by decide +kernel)

theorem precedence :
    Witness "3 * 14 - 1 == 41" 7 (.ok "true") :=
  checked (by decide +kernel)

theorem skipped_overflow :
    Witness "assert 1 < 2; if 1 == 2 then 9223372036854775807 + 1 else -5" 11 (.ok "-5") :=
  checked (by decide +kernel)

theorem first_error :
    Witness "(9223372036854775807 + 1) / (1 / 0)" 7
      (.error ⟨"overflow", "integer overflow", {column := 22}⟩) :=
  checked (by decide +kernel)

/-- Valid parser output can be outside the typed fragment. -/
theorem invalid_condition :
    ∃ e, parse "if 1 then 2 else 3" = .ok e ∧ ∀ k n, ¬ Fragment e k n := by
  have h : (match parse "if 1 then 2 else 3" with
    | .ok e => (certify e).isNone
    | _ => false) = true := by decide +kernel
  split at h
  · rename_i e parsed
    refine ⟨_, parsed, ?_⟩
    intro k n valid
    rw [certify_complete valid] at h
    contradiction
  · contradiction

#print axioms lazy_negative
#print axioms overflow
#print axioms failing_assertion
#print axioms failing_condition
#print axioms precedence
#print axioms skipped_overflow
#print axioms first_error
#print axioms invalid_condition

end Examples
end NixLean.Interpreter
