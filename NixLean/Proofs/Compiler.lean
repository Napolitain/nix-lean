import NixLean.Compiler.Pipeline
import NixLean.Proofs.Optimization
import NixLean.Proofs.Limits
import NixLean.Proofs.Bindings

namespace NixLean.Compiler
open Core VM

/-- The runtime representation corresponding to a mathematical environment.
    Names disappear and the innermost binder occupies the last slot. -/
def encode : Env → Slots
  | [] => #[]
  | (_, k) :: ρ => (encode ρ).push (Thunk.mk k)

theorem encode_size (ρ : Env) : (encode ρ).size = ρ.length := by
  induction ρ with
  | nil => rfl
  | cons pair ρ ih => simp [encode, ih]

/-- Lexical resolution agrees with name lookup including repeated binders,
    open terms, and variables whose forcing will return an error. -/
theorem resolve_correct (x : String) (ρ : Env) :
    match resolve x (ρ.map Prod.fst), ρ.lookup x with
    | none, none => True
    | some i, some k => i < (encode ρ).size ∧ (encode ρ)[i]? = some (Thunk.mk k)
    | _, _ => False := by
  induction ρ with
  | nil => trivial
  | cons pair ρ ih =>
    obtain ⟨y, k⟩ := pair
    simp only [List.map_cons, resolve, List.lookup_cons, encode]
    by_cases h : (x == y) = true
    · simp only [h, ↓reduceIte, List.length_map]
      rw [← encode_size, Array.getElem?_push_size, Array.size_push]
      exact ⟨Nat.lt_succ_self _, rfl⟩
    · have h' := Bool.eq_false_iff.mpr h
      simp only [h', Bool.false_eq_true, ↓reduceIte]
      cases hi : resolve x (ρ.map Prod.fst) <;> cases hk : ρ.lookup x <;>
        simp only [hi, hk] at ih <;> try contradiction
      · trivial
      · exact ⟨by rw [Array.size_push]; exact Nat.lt_succ_of_lt ih.1,
          by rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt ih.1), ih.2]⟩

/-- Feed the semantic outcome to an arbitrary continuation. Errors stop
    before any instruction of the continuation is evaluated. -/
def resume (out : Outcome) (slots : Slots) (s : Stack) (next : Code) : Result :=
  match out with
  | .error err => .error err
  | .ok v => run next slots (v :: s)

theorem emit_correct (t : Term) (ρ : Env) (s : Stack) (next : Code) :
    run (emit t (ρ.map Prod.fst) next) (encode ρ) s =
      resume (eval t ρ) (encode ρ) s next := by
  induction t generalizing ρ s next with
  | literal | fail => rfl
  | var p x =>
    have h := resolve_correct x ρ
    rw [emit, eval, lookup]
    cases hi : resolve x (ρ.map Prod.fst) <;> cases hk : ρ.lookup x <;>
      simp only [hi, hk] at h <;> try contradiction
    · rfl
    · rename_i i k
      simp only [run, h.2, resume, Thunk.get]
      cases k () <;> rfl
  | unary p op arg ih =>
    rw [emit, ih, eval]
    cases h : eval arg ρ <;> rfl
  | binary p op lhs rhs ihl ihr =>
    rw [emit, ihl, eval]
    cases h : eval lhs ρ with
    | error _ => rfl
    | ok x =>
      rw [resume, ihr]
      cases h' : eval rhs ρ <;> rfl
  | branch p cond yes no ihc ihy ihn =>
    rw [emit, ihc, eval]
    cases h : eval cond ρ with
    | error _ => rfl
    | ok v =>
      cases v with
      | bool b =>
        cases b
        · simp only [resume, run, Bool.false_eq_true, ↓reduceIte, ihn]
          cases eval no ρ <;> rfl
        · simp only [resume, run, ↓reduceIte, ihy]
          cases eval yes ρ <;> rfl
      | _ => rfl
  | let1 x rhs body ihr ihb =>
    have producer : finish (run (emit rhs (ρ.map Prod.fst) .halt) (encode ρ) []) =
        eval rhs ρ := by
      rw [ihr]
      cases eval rhs ρ <;> rfl
    let extended : Env := (x, fun _ => eval rhs ρ) :: ρ
    rw [emit, run, producer, eval]
    have hbody := ihb extended s .halt
    simp only [extended, encode, List.map_cons] at hbody
    rw [hbody]
    cases eval body ((x, fun _ => eval rhs ρ) :: ρ) <;> rfl

/-- The complete optimizer and compiler preserve every core observation.
    This theorem has no source typing, evaluation success or fuel premise. -/
theorem compile_correct (t : Term) (opts : Optimizations) :
    VM.execute (compile t opts) = eval t [] := by
  have final (e : Term) : VM.execute (emit e [] .halt) = eval e [] := by
    have h := emit_correct e [] [] .halt
    simp only [List.map_nil, encode] at h
    rw [VM.execute, h]
    cases eval e [] <;> rfl
  rw [compile, final]
  split
  · exact optimize_correct opts t []
  · rfl

/-- Acyclic simultaneous equations have a solution. Compiling the chosen
    schedule agrees with every solution, including on failure. -/
theorem compile_group_correct {ds order : List Defn} (hs : schedule ds = some order)
    (body : Term) (opts : Optimizations) :
    Solution [] ds (materialize [] order) ∧
    ∀ ρ, Solution [] ds ρ →
      VM.execute (compile (nest order body) opts) = eval body ρ := by
  obtain ⟨existsSolution, agree⟩ := schedule_correct hs []
  exact ⟨existsSolution, fun ρ hρ => (compile_correct _ _).trans (agree ρ hρ body)⟩

/-- The guarded API returns exactly the serialized denotation when the
    mathematical instruction and nesting counts fit its default limits. -/
theorem checked_compile_correct (t : Term) (opts : Optimizations)
    (hc : (compile t opts).count ≤ 2000000) (hd : (compile t opts).depth ≤ 1024) :
    Pipeline.execute (compile t opts) = (eval t []).map Pipeline.scalarJSON := by
  have guard := (VM.check_exact _ _ _).mpr ⟨hc, hd⟩
  rw [Pipeline.execute, guard, compile_correct]
  cases eval t [] <;> rfl

end NixLean.Compiler
