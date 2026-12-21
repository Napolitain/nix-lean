import NixLean.Proofs.LexicalSharing

namespace NixLean.Lexical

#print axioms nearest
#print axioms apply_simple
#print axioms apply_labeled
#print axioms delay_alias
#print axioms lexical_read
#print axioms projection
#print axioms projection_cached
#print axioms resolve_nearest
#print axioms resolve_absent
#print axioms projection_vm
#print axioms lower_twice
#print axioms shared_argument

namespace Examples
open NixLean.Runtime
open NixLean.Interpreter

private def pos (column : Nat) : Pos := {column}
private def sites : Site := ⟨pos 1, pos 2, pos 8, pos 6, pos 10⟩
private def arg (op : BinOp) (n : Int) : Expr :=
  .loc (pos 17) (.binary op (.loc (pos 14) (.int 20)) (.loc (pos 19) (.int n)))

theorem parsed_sum : parse "(x : x + x) (20 + 1)" = .ok (twice sites "x" (arg .add 1)) := by rfl'
theorem parsed_div : parse "(x : x + x) (20 / 0)" = .ok (twice sites "x" (arg .div 0)) := by rfl'

private def observed (i : Int64) (bad : Diagnostic) (a : Addr) : Core.Outcome :=
  if a = 0 then .ok (.int i) else .error bad

private def pair (files : Files) (i : Int64) (bad : Diagnostic) : Machine :=
  {config := {files}, heap := #[.evaluated (.ok (.int i.toInt)), .evaluated (.error bad)]}

theorem parameter_wins (prim : Primitives) (files : Files) (base : Env) (i : Int64)
    (bad : Diagnostic) :
    let s := pair files i bad
    ((operations prim 3).apply {} (.closure (.simple "x") (.loc {} (.var "x"))
      (frames base [("x", 1)])) 0).run.run s =
      pure (.ok (.int i.toInt), (advance (call s) 1).hit) := by
  exact projection_vm prim 0 {} {} "x" "x" base [("x", 1)] 0 (observed i bad)
    (s := pair files i bad) (a := 0) (by decide) rfl rfl (Nat.zero_lt_succ _)

theorem free_name_captured (prim : Primitives) (files : Files) (base : Env) (i : Int64)
    (bad : Diagnostic) :
    let s := pair files i bad
    ((operations prim 3).apply {} (.closure (.simple "x") (.loc {} (.var "y"))
      (frames base [("y", 1), ("y", 0)])) 0).run.run s =
      pure (.error bad, (advance (call s) 1).hit) := by
  exact projection_vm prim 0 {} {} "x" "y" base [("y", 1), ("y", 0)] 0 (observed i bad)
    (s := pair files i bad) (a := 1) (by decide) rfl rfl (Nat.zero_lt_succ _)

private def empty (files : Files) : Machine := {config := {files}}

private theorem global_names (files : Files) : Globals {} (empty files) := by
  intro name
  simp [Env.lookup, Frames.lookup, empty]

private def twenty := Core.Term.literal (.int 20)

set_option maxRecDepth 8192 in
theorem shared_sum (prim : Primitives) (files : Files) (opts : Core.Optimizations) :
    ∃ t, Pipeline.lower (twice sites "x" (arg .add 1)) = .ok t ∧
      VM.execute (Pipeline.compileWith t opts) = .ok (.int 42) ∧
      ∃ spent, 0 < spent ∧ spent ≤ 3 ∧
        ((operations prim 8).eval {} (twice sites "x" (arg .add 1))).run.run (empty files) =
          pure (.ok (.int 42), {empty files with
            heap := #[.evaluated (.ok (.int 21))]
            stats := {expressions := 4 + spent + 1, forced := 1, hits := 1, applications := 1}}) := by
  have valid : Fragment (arg .add 1) .int 3 :=
    .binary (pos 17) .add (.int (pos 14) 20) (.int (pos 19) 1)
  have lower : Pipeline.lower (arg .add 1) = .ok (.binary (pos 17) .add
      (.unary (pos 17) .requireAddend twenty) (.literal (.int 1))) := by
    simp only [Pipeline.lower, arg, Pipeline.lowerExpr]
    rfl
  obtain ⟨t, h, whole, spent, positive, bound, run⟩ :=
    shared_argument sites "x" valid (by trivial) (by decide)
      prim 3 {} (empty files) opts (global_names files) rfl (Nat.zero_lt_succ _) (by decide)
      (show 8 ≤ 2000000 by decide)
  rw [lower] at h
  cases h
  refine ⟨_, whole, ?_, spent, positive, bound, ?_⟩
  · rw [Pipeline.compileWith, Compiler.compile_correct]
    rfl
  · rw [Pipeline.compileWith, Compiler.compile_correct] at run
    exact run

private def divZero : Diagnostic := ⟨"division", "division by zero", pos 17⟩

set_option maxRecDepth 8192 in
theorem shared_error (prim : Primitives) (files : Files) (opts : Core.Optimizations) :
    ∃ t, Pipeline.lower (twice sites "x" (arg .div 0)) = .ok t ∧
      VM.execute (Pipeline.compileWith t opts) = .error divZero ∧
      ∃ spent, 0 < spent ∧ spent ≤ 3 ∧
        ((operations prim 8).eval {} (twice sites "x" (arg .div 0))).run.run (empty files) =
          pure (.error divZero, {empty files with
            heap := #[.evaluated (.error divZero)]
            stats := {expressions := 4 + spent, forced := 1, applications := 1}}) := by
  have valid : Fragment (arg .div 0) .int 3 :=
    .binary (pos 17) .div (.int (pos 14) 20) (.int (pos 19) 0)
  have lower : Pipeline.lower (arg .div 0) = .ok
      (.binary (pos 17) .div twenty (.literal (.int 0))) := by
    simp only [Pipeline.lower, arg, Pipeline.lowerExpr]
    rfl
  obtain ⟨t, h, whole, spent, positive, bound, run⟩ :=
    shared_argument sites "x" valid (by trivial) (by decide)
      prim 3 {} (empty files) opts (global_names files) rfl (Nat.zero_lt_succ _) (by decide)
      (show 8 ≤ 2000000 by decide)
  rw [lower] at h
  cases h
  refine ⟨_, whole, ?_, spent, positive, bound, ?_⟩
  · rw [Pipeline.compileWith, Compiler.compile_correct]
    rfl
  · rw [Pipeline.compileWith, Compiler.compile_correct] at run
    exact run

#print axioms parsed_sum
#print axioms parsed_div
#print axioms parameter_wins
#print axioms free_name_captured
#print axioms shared_sum
#print axioms shared_error

end Examples
end NixLean.Lexical
