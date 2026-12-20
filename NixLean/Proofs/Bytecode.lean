import NixLean.VM.Execute

/-!
Structural verification of the existing VM. The executable checker uses
only instruction structure, scope width and operand heights. Its proof
does not depend on the compiler or on source terms.
-/
namespace NixLean.VM.Safety
open NixLean.Core

/-- Check lexical slot count, input height and required successful output
    height. A failing instruction cannot resume and accepts any output. -/
def shape : Code → Nat → Nat → Nat → Bool
  | .halt, _, h, out => h == out
  | .fail _, _, _, _ => true
  | .push _ k, n, h, out => shape k n (h + 1) out
  | .load i k, n, h, out => i < n && shape k n (h + 1) out
  | .unary _ _ k, n, h + 1, out => shape k n (h + 1) out
  | .binary _ _ k, n, h + 2, out => shape k n (h + 1) out
  | .branch _ yes no k, n, h + 1, out =>
    shape yes n h (h + 1) && shape no n h (h + 1) && shape k n (h + 1) out
  | .bind rhs body k, n, h, out =>
    shape rhs n 0 1 && shape body (n + 1) h (h + 1) && shape k n (h + 1) out
  | _, _, _, _ => false

/-- Only a singleton success or a legitimate failure can leave a producer. -/
def single : Outcome → Result
  | .ok v => .ok [v]
  | .error d => .error d

def height (n : Nat) : Result → Prop
  | .ok stack => stack.length = n
  | .error _ => True

/-- Execution evidence with no rule for a malformed access. The producer
    premise certifies a suspended block independently of whether it is ever
    demanded. Its outcome is passed to the body through a thunk. -/
inductive Derives : Code → Slots → Stack → Result → Prop where
  | halt : Derives .halt slots stack (.ok stack)
  | fail : Derives (.fail d) slots stack (.error d)
  | push : Derives k slots (v :: stack) r → Derives (.push v k) slots stack r
  | load {slots : Slots} {i : Nat} {cell : Thunk Outcome} :
      slots[i]? = some cell → cell.get = .ok v → Derives k slots (v :: stack) r →
      Derives (.load i k) slots stack r
  | loadError {slots : Slots} {i : Nat} {cell : Thunk Outcome} :
      slots[i]? = some cell → cell.get = .error d → Derives (.load i k) slots stack (.error d)
  | unary :
      Core.unary p op a = .ok v → Derives k slots (v :: rest) r →
      Derives (.unary p op k) slots (a :: rest) r
  | unaryError :
      Core.unary p op a = .error d → Derives (.unary p op k) slots (a :: rest) (.error d)
  | binary :
      Core.binary p op a b = .ok v → Derives k slots (v :: rest) r →
      Derives (.binary p op k) slots (b :: a :: rest) r
  | binaryError :
      Core.binary p op a b = .error d →
      Derives (.binary p op k) slots (b :: a :: rest) (.error d)
  | typeError {v : Scalar} :
      (∀ b, v ≠ .bool b) → Derives (.branch p yes no k) slots (v :: rest)
        (.error (Core.typeError p "expected a Boolean condition"))
  | branch {b : Bool} :
      Derives (if b then yes else no) slots rest (.ok values) → Derives k slots values r →
      Derives (.branch p yes no k) slots (.bool b :: rest) r
  | branchError {b : Bool} :
      Derives (if b then yes else no) slots rest (.error d) →
      Derives (.branch p yes no k) slots (.bool b :: rest) (.error d)
  | bind {out : Outcome} :
      Derives rhs slots [] (single out) →
      Derives body (slots.push (Thunk.mk fun _ => out)) stack (.ok values) →
      Derives k slots values r → Derives (.bind rhs body k) slots stack r
  | bindError {out : Outcome} :
      Derives rhs slots [] (single out) →
      Derives body (slots.push (Thunk.mk fun _ => out)) stack (.error d) →
      Derives (.bind rhs body k) slots stack (.error d)

private theorem finish_single (out : Outcome) : finish (single out) = out := by
  cases out <;> rfl

theorem single_finish (r : Result) (ok : height 1 r) : single (finish r) = r := by
  cases r with
  | error => rfl
  | ok stack =>
    change stack.length = 1 at ok
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp ok
    rfl

private theorem selected (b : Bool) (yes no : Code) (slots : Slots) (rest : Stack) :
    (if b then run yes slots rest else run no slots rest) =
      run (if b then yes else no) slots rest := by
  cases b <;> rfl

/-- Each derivation describes the actual VM result, even if a propagated
    language diagnostic happens to equal a VM diagnostic. -/
theorem Derives.agrees {c : Code} {s : Slots} {stack : Stack} {r : Result}
    (h : Derives c s stack r) : run c s stack = r := by
  induction h with
  | halt | fail => rfl
  | push _ ih => exact ih
  | load found demand _ ih => simp only [run, found, demand, ih]
  | loadError found demand => simp only [run, found, demand]
  | unary result _ ih => rw [run, result]; exact ih
  | unaryError result => rw [run, result]
  | binary result _ ih => rw [run, result]; exact ih
  | binaryError result => rw [run, result]
  | typeError bad =>
    rename_i v
    cases v with
    | bool b => exact False.elim (bad b rfl)
    | _ => rfl
  | branch _ _ branch next =>
    rw [run, selected, branch]
    exact next
  | branchError _ branch => rw [run, selected, branch]
  | bind _ _ _ rhs body next =>
    rw [run, rhs, finish_single, body]
    exact next
  | bindError _ _ rhs body => rw [run, rhs, finish_single, body]

private theorem certified (c : Code) (slots : Slots) (stack : Stack) (n : Nat)
    (valid : shape c slots.size stack.length n) :
    ∃ r, Derives c slots stack r ∧ height n r := by
  induction c generalizing slots stack n with
  | halt =>
    exact ⟨_, .halt, by simpa [shape, height] using valid⟩
  | fail => exact ⟨_, .fail, trivial⟩
  | push v k ih =>
    obtain ⟨_, h, size⟩ := ih slots (v :: stack) n valid
    exact ⟨_, .push h, size⟩
  | load i k ih =>
    simp only [shape, Bool.and_eq_true, decide_eq_true_eq] at valid
    have found : slots[i]? = some slots[i] := Array.getElem?_eq_getElem valid.1
    cases he : slots[i].get with
    | error => exact ⟨_, .loadError found he, trivial⟩
    | ok v =>
      obtain ⟨_, h, size⟩ := ih slots (v :: stack) n valid.2
      exact ⟨_, .load found he h, size⟩
  | unary p op k ih =>
    cases stack with
    | nil => contradiction
    | cons a rest =>
      cases he : Core.unary p op a with
      | error => exact ⟨_, .unaryError he, trivial⟩
      | ok v =>
        obtain ⟨_, h, size⟩ := ih slots (v :: rest) n valid
        exact ⟨_, .unary he h, size⟩
  | binary p op k ih =>
    rcases stack with _ | ⟨b, _ | ⟨a, rest⟩⟩
    · contradiction
    · contradiction
    cases he : Core.binary p op a b with
    | error => exact ⟨_, .binaryError he, trivial⟩
    | ok v =>
      obtain ⟨_, h, size⟩ := ih slots (v :: rest) n valid
      exact ⟨_, .binary he h, size⟩
  | branch p yes no k iy iz ik =>
    cases stack with
    | nil => contradiction
    | cons test rest =>
      simp only [List.length_cons, shape, Bool.and_eq_true] at valid
      obtain ⟨⟨cy, cz⟩, ck⟩ := valid
      cases test with
      | bool b =>
        have chosen : ∃ r, Derives (if b then yes else no) slots rest r ∧
            height (rest.length + 1) r := by
          cases b
          · exact iz slots rest _ cz
          · exact iy slots rest _ cy
        obtain ⟨r, arm, len⟩ := chosen
        cases r with
        | error => exact ⟨_, .branchError arm, trivial⟩
        | ok values =>
          change values.length = rest.length + 1 at len
          obtain ⟨_, h, size⟩ := ik slots values n (by rw [len]; exact ck)
          exact ⟨_, .branch arm h, size⟩
      | _ => exact ⟨_, .typeError (by simp), trivial⟩
  | bind rhs body k ir ib ik =>
    simp only [shape, Bool.and_eq_true] at valid
    obtain ⟨⟨cr, cb⟩, ck⟩ := valid
    obtain ⟨r, producer, size⟩ := ir slots [] 1 cr
    have checked : Derives rhs slots [] (single (finish r)) := by
      rw [single_finish r size]
      exact producer
    let extended := slots.push (Thunk.mk fun _ => finish r)
    obtain ⟨r', h, len⟩ := ib extended stack (stack.length + 1)
      (by simpa only [extended, Array.size_push] using cb)
    cases r' with
    | error => exact ⟨_, .bindError checked h, trivial⟩
    | ok values =>
      change values.length = stack.length + 1 at len
      obtain ⟨_, tail, size⟩ := ik slots values n (by rw [len]; exact ck)
      exact ⟨_, .bind checked h tail, size⟩

/-- The checker constrains sizes. Contents of the operand stack and slots
    are arbitrary. Every successful return has the advertised height. -/
theorem run_safe (c : Code) (slots : Slots) (stack : Stack) {n : Nat}
    (valid : shape c slots.size stack.length n) :
    Derives c slots stack (run c slots stack) ∧ height n (run c slots stack) := by
  obtain ⟨r, evidence, size⟩ := certified c slots stack n valid
  rw [evidence.agrees]
  exact ⟨evidence, size⟩

/-- Both the final result check and all nested stack operations are safe. -/
theorem execute_safe (c : Code) (valid : shape c 0 0 1) :
    Derives c #[] [] (single (execute c)) := by
  obtain ⟨run_ok, size⟩ := run_safe c #[] [] valid
  rw [execute, single_finish _ size]
  exact run_ok

theorem singleton_on_success {c : Code} {values : Stack} (valid : shape c 0 0 1)
    (ok : run c #[] [] = .ok values) :
    ∃ v, values = [v] ∧ execute c = .ok v := by
  have size := (run_safe c #[] [] valid).2
  rw [ok, height] at size
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp size
  exact ⟨v, rfl, by rw [execute, ok]; rfl⟩

/-- A path to an invalid stack or slot access. Successful returns from
    nested blocks are the actual VM results. Delayed producers are included
    conservatively, even if execution never demands their slots. -/
def Fault : Code → Slots → Stack → Prop
  | .halt, _, _ | .fail _, _, _ => False
  | .push v k, slots, stack => Fault k slots (v :: stack)
  | .load i k, slots, stack =>
    match slots[i]? with
    | none => True
    | some cell => ∃ v, cell.get = .ok v ∧ Fault k slots (v :: stack)
  | .unary p op k, slots, a :: rest =>
    ∃ v, Core.unary p op a = .ok v ∧ Fault k slots (v :: rest)
  | .binary p op k, slots, b :: a :: rest =>
    ∃ v, Core.binary p op a b = .ok v ∧ Fault k slots (v :: rest)
  | .branch _ yes no k, slots, .bool b :: rest =>
    (if b then Fault yes slots rest else Fault no slots rest) ∨
    ∃ values, run (if b then yes else no) slots rest = .ok values ∧ Fault k slots values
  | .branch _ _ _ _, _, _ :: _ => False
  | .bind rhs body k, slots, stack =>
    let produced := run rhs slots []
    let extended := slots.push (Thunk.mk fun _ => finish produced)
    Fault rhs slots [] ∨ (∃ vs, produced = .ok vs ∧ vs.length ≠ 1) ∨
    Fault body extended stack ∨
    ∃ vs, run body extended stack = .ok vs ∧ Fault k slots vs
  -- The remaining cases are unary, binary and branch underflow.
  | _, _, _ => True

private theorem chosen (b : Bool) (yes no : Code) (slots : Slots) (rest : Stack) :
    (if b then Fault yes slots rest else Fault no slots rest) =
      Fault (if b then yes else no) slots rest := by
  cases b <;> rfl

private theorem single_size (out : Outcome) (values : Stack) (h : single out = .ok values) :
    values.length = 1 := by
  cases out <;> cases h
  rfl

theorem Derives.no_fault {c : Code} {s : Slots} {stack : Stack} {r : Result}
    (h : Derives c s stack r) : ¬ Fault c s stack := by
  induction h with
  | halt | fail => simp [Fault]
  | push _ ih => exact ih
  | load found demand _ ih => simp [Fault, found, demand, ih]
  | loadError found demand => simp [Fault, found, demand]
  | unary result _ ih | binary result _ ih => simp [Fault, result, ih]
  | unaryError result | binaryError result => simp [Fault, result]
  | typeError bad =>
    rename_i v
    cases v with
    | bool b => exact False.elim (bad b rfl)
    | _ => simp [Fault]
  | branch selected _ safe next => simp [Fault, chosen, selected.agrees, safe, next]
  | branchError selected safe => simp [Fault, chosen, selected.agrees, safe]
  | bind producer body _ safeProducer safeBody next =>
    rw [Fault, producer.agrees]
    simp only [finish_single, body.agrees]
    rintro (fault | ⟨_, ok, bad⟩ | fault | ⟨_, ok, bad⟩)
    · exact safeProducer fault
    · exact bad (single_size _ _ ok)
    · exact safeBody fault
    · cases ok
      exact next bad
  | bindError producer body safeProducer safeBody =>
    rw [Fault, producer.agrees]
    simp only [finish_single, body.agrees]
    rintro (fault | ⟨_, ok, bad⟩ | fault | ⟨_, ok, _⟩)
    · exact safeProducer fault
    · exact bad (single_size _ _ ok)
    · exact safeBody fault
    · contradiction

/-- Soundness of the shape checker for all inputs with the specified sizes. -/
theorem shape_safe (c : Code) (slots : Slots) (stack : Stack) {n : Nat}
    (valid : shape c slots.size stack.length n) :
    ¬ Fault c slots stack ∧
      ∀ values, run c slots stack = .ok values → values.length = n := by
  obtain ⟨legal, size⟩ := run_safe c slots stack valid
  refine ⟨legal.no_fault, ?_⟩
  intro values returned
  rw [returned] at size
  exact size

end NixLean.VM.Safety
