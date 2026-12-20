import NixLean.Proofs.Bytecode
import NixLean.Proofs.Compiler

/-! Every emitted term passes the checker, including after optimization. -/
namespace NixLean.VM.Safety
open NixLean.Core

private theorem resolve_bound {x : String} {scope : List String} {i : Nat}
    (found : Compiler.resolve x scope = some i) : i < scope.length := by
  induction scope with
  | nil => contradiction
  | cons y ys ih =>
    rw [Compiler.resolve] at found
    split at found
    · cases found
      exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (ih found)

private theorem halt (n h : Nat) : shape .halt n h h := by simp [shape]

/-- Emission before an arbitrary well-shaped continuation is well-shaped.
    The input may be open. A missing name emits a failing instruction. -/
theorem emit_shape (term : Term) (scope : List String) (h out : Nat) (k : Code)
    (tail : shape k scope.length (h + 1) out) :
    shape (Compiler.emit term scope k) scope.length h out := by
  induction term generalizing scope h out k with
  | literal => exact tail
  | fail => rfl
  | var p x =>
    rw [Compiler.emit]
    cases found : Compiler.resolve x scope with
    | none => rfl
    | some i =>
      simp only [shape, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨resolve_bound found, tail⟩
  | unary p op arg ih =>
    rw [Compiler.emit]
    exact ih scope h out _ tail
  | binary p op lhs rhs il ir =>
    rw [Compiler.emit]
    exact il scope h out _ (ir scope (h + 1) out _ tail)
  | branch p cond yes no ic iy iz =>
    rw [Compiler.emit]
    apply ic
    simp only [shape, Bool.and_eq_true]
    exact ⟨⟨iy scope h _ .halt (halt _ _), iz scope h _ .halt (halt _ _)⟩, tail⟩
  | let1 x rhs body ir ib =>
    rw [Compiler.emit]
    simp only [shape, Bool.and_eq_true]
    exact ⟨⟨ir scope 0 _ .halt (halt _ _), ib (x :: scope) h _ .halt (halt _ _)⟩, tail⟩

theorem compile_shape (term : Term) (opts : Optimizations) :
    shape (Compiler.compile term opts) 0 0 1 := by
  unfold Compiler.compile
  exact emit_shape _ [] 0 1 .halt rfl

theorem compile_safe (term : Term) (opts : Optimizations) :
    Derives (Compiler.compile term opts) #[] [] (single (Core.eval term [])) := by
  rw [← Compiler.compile_correct term opts]
  exact execute_safe _ (compile_shape term opts)

/-- The compiler's encoding premise excludes no slot array of the right
    length, even when names repeat or a slot holds an error. -/
theorem slots_image (scope : List String) (slots : Slots) :
    (∃ ρ : Env, ρ.map Prod.fst = scope ∧ Compiler.encode ρ = slots) ↔
      slots.size = scope.length := by
  constructor
  · rintro ⟨ρ, rfl, rfl⟩
    rw [Compiler.encode_size, List.length_map]
  intro aligned
  induction scope generalizing slots with
  | nil => exact ⟨[], rfl, (Array.eq_empty_of_size_eq_zero aligned).symm⟩
  | cons x xs ih =>
    obtain ⟨prefixSlots, cell, rfl⟩ :=
      Array.exists_push_of_size_pos (show slots.size > 0 by rw [aligned]; simp)
    rw [Array.size_push, List.length_cons, Nat.succ.injEq] at aligned
    obtain ⟨ρ, names, encoded⟩ := ih prefixSlots aligned
    refine ⟨(x, cell.fn) :: ρ, ?_, ?_⟩
    · simp [names]
    · rw [Compiler.encode, encoded]

/-- Every length-matched input has a scalar interpretation that works for
    every emitted term, caller stack and continuation. -/
theorem emit_any_slots (scope : List String) (slots : Slots)
    (aligned : slots.size = scope.length) :
    ∃ ρ : Env, ρ.map Prod.fst = scope ∧ Compiler.encode ρ = slots ∧
      ∀ (term : Term) (stack : Stack) (k : Code),
        run (Compiler.emit term scope k) slots stack =
          Compiler.resume (Core.eval term ρ) slots stack k := by
  obtain ⟨ρ, rfl, rfl⟩ := (slots_image scope slots).mpr aligned
  exact ⟨ρ, rfl, rfl, fun term stack k => Compiler.emit_correct term ρ stack k⟩

/-- Even unrelated slot contents are safe for access when the count agrees
    with the emission scope. A successful expression preserves the entire
    caller stack. An open term can fail with an undefined name. -/
theorem emitted_safe (term : Term) (scope : List String) (slots : Slots) (stack : Stack)
    (aligned : slots.size = scope.length) :
    let block := Compiler.emit term scope .halt
    ¬ Fault block slots stack ∧
      ∀ values, run block slots stack = .ok values → ∃ v, values = v :: stack := by
  have valid := emit_shape term scope stack.length _ .halt (halt _ _)
  rw [← aligned] at valid
  refine ⟨(shape_safe _ slots stack valid).1, ?_⟩
  obtain ⟨ρ, _, _, semantics⟩ := emit_any_slots scope slots aligned
  intro values returned
  rw [semantics] at returned
  cases h : Core.eval term ρ with
  | error => rw [h, Compiler.resume] at returned; contradiction
  | ok v =>
    rw [h, Compiler.resume] at returned
    exact ⟨v, (Except.ok.inj returned).symm⟩

/-- Generated code has no path to a structural fault. On success the actual
    pre-finish stack contains exactly the denoted scalar. On failure it
    propagates the denoted diagnostic, regardless of its contents. -/
theorem bytecode_safe (term : Term) (opts : Optimizations) :
    let code := Compiler.compile term opts
    ¬ Fault code #[] [] ∧ run code #[] [] = single (Core.eval term []) := by
  have legal := compile_safe term opts
  exact ⟨legal.no_fault, legal.agrees⟩

end NixLean.VM.Safety
