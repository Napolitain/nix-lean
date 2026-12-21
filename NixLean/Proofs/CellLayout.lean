import NixLean.Proofs.Heap

/-!
The nested representation has its own constructors and transition rules.
Conversion is used only in the proof. Runtime heaps store outcomes directly.
-/
namespace NixLean.Heap.Nested

variable {τ ν ε : Type}

/-- The earlier cell representation kept the complete result in a single field. -/
inductive Cell (Task Value Error : Type) where
  | reserved
  | suspended (work : Task)
  | evaluating
  | evaluated (result : Except Error Value)

def inspect : Cell τ ν ε → Demand τ ν ε
  | .reserved => .invalid
  | .suspended t => .run t
  | .evaluating => .reentry
  | .evaluated result => .cached result

def complete (retry : ε → Bool) (t : τ) (out : Except ε ν) : Cell τ ν ε :=
  match out with
  | .error e => if retry e then .suspended t else .evaluated out
  | .ok _ => .evaluated out

def pack : Cell τ ν ε → Heap.Cell τ ν ε
  | .reserved => .reserved
  | .suspended t => .suspended t
  | .evaluating => .evaluating
  | .evaluated r => .evaluated r

def unpack : Heap.Cell τ ν ε → Cell τ ν ε
  | .reserved => .reserved
  | .suspended t => .suspended t
  | .evaluating => .evaluating
  | .succeeded v => .evaluated (.ok v)
  | .failed e => .evaluated (.error e)

theorem unpack_evaluated (r : Except ε ν) :
    unpack (Heap.Cell.evaluated r : Heap.Cell τ ν ε) = .evaluated r := by
  cases r <;> rfl

theorem pack_unpack (c : Heap.Cell τ ν ε) : pack (unpack c) = c := by
  cases c <;> rfl

theorem unpack_pack (c : Cell τ ν ε) : unpack (pack c) = c := by
  cases c with
  | evaluated r => exact unpack_evaluated r
  | _ => rfl

theorem inspect_pack (c : Cell τ ν ε) : Heap.inspect (pack c) = inspect c := by
  cases c with
  | evaluated r => exact inspect_evaluated r
  | _ => rfl

theorem pack_complete (retry : ε → Bool) (t : τ) (r : Except ε ν) :
    pack (complete retry t r) = Heap.complete retry t r := by
  cases r with
  | ok => rfl
  | error e => cases h : retry e <;> simp [complete, Heap.complete, h, pack, Heap.Cell.evaluated]

abbrev Store (τ ν ε : Type) := Array (Cell τ ν ε)

theorem inspect_at (h : Store τ ν ε) (a : Addr) :
    (h.map pack)[a]?.map Heap.inspect = h[a]?.map inspect := by
  simp [Function.comp_def, inspect_pack]

theorem pack_write (h : Store τ ν ε) (a : Addr) (c : Cell τ ν ε) :
    (h.setIfInBounds a c).map pack = Heap.write (h.map pack) a (pack c) :=
  Array.map_setIfInBounds

inductive Change : Cell τ ν ε → Cell τ ν ε → Prop
  | install (t) : Change .reserved (.suspended t)
  | constant (r) : Change .reserved (.evaluated r)
  | start (t) : Change (.suspended t) .evaluating
  | finish (r) : Change .evaluating (.evaluated r)
  | retry (t) : Change .evaluating (.suspended t)

inductive History : Store τ ν ε → Store τ ν ε → Prop
  | refl (h) : History h h
  | alloc {h h'} (pre : History h h') (c) : History h (h'.push c)
  | update {h h' a c c'} (pre : History h h') (atAddr : h'[a]? = some c)
      (step : Change c c') : History h (h'.setIfInBounds a c')

theorem Change.pack_step {c d : Cell τ ν ε} (step : Change c d) :
    Heap.Change (pack c) (pack d) := by
  cases step <;> constructor

theorem Change.unpack_step {c d : Heap.Cell τ ν ε} (step : Heap.Change c d) :
    Change (unpack c) (unpack d) := by
  cases step with
  | constant r => rw [unpack_evaluated]; exact .constant r
  | finish r => rw [unpack_evaluated]; exact .finish r
  | _ => constructor

theorem History.pack_steps {h k : Store τ ν ε} (steps : History h k) :
    Heap.History (h.map pack) (k.map pack) := by
  induction steps with
  | refl => exact .refl _
  | alloc _ _ ih => rw [Array.map_push]; exact .alloc ih _
  | update _ here step ih =>
    rw [pack_write]
    exact .update ih (by simp [here]) step.pack_step

theorem History.unpack_steps {h k : Heap.Store τ ν ε} (steps : Heap.History h k) :
    History (h.map unpack) (k.map unpack) := by
  induction steps with
  | refl => exact .refl _
  | alloc _ _ ih => rw [Array.map_push]; exact .alloc ih _
  | update _ here step ih =>
    rw [Heap.write, Array.map_setIfInBounds]
    exact .update ih (by simp [here]) (Change.unpack_step step)

/-- Flattening preserves and reflects all legal allocation and update histories. -/
theorem history_iff (h k : Store τ ν ε) :
    Heap.History (h.map pack) (k.map pack) ↔ History h k := by
  refine ⟨fun steps => ?_, History.pack_steps⟩
  simpa [Function.comp_def, unpack_pack] using History.unpack_steps steps

end NixLean.Heap.Nested
