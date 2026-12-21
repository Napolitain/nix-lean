import NixLean.Runtime.Types

namespace NixLean.Runtime.Calls

/-- Only one argument is deferred here. The function itself is still forced
    by runWork before applying it to the original argument address. -/
@[inline] def unary (compact : Bool) (f x : Addr) : Work :=
  if compact then .call1 f x else .call f [x]

inductive Inputs where
  | mapped (xs : Array Addr)
  | generated (length : Nat)

@[inline] def Inputs.size : Inputs → Nat
  | .mapped xs => xs.size
  | .generated n => n

@[inline] def Inputs.fresh : Inputs → Bool
  | .mapped _ => false
  | .generated _ => true

@[inline] def Inputs.each {m : Type → Type} [Monad m] {β : Type}
    (src : Inputs) (init : β) (step : Nat → β → m (ForInStep β)) : m β :=
  match src with
  | .mapped xs => forIn xs init step
  | .generated n => forIn [:n] init step

/-- The checked loop retains every successful allocation before an error.
    A generated integer uses the default position of ready. The suspended
    call uses the original builtin position. -/
def checked (src : Inputs) (compact : Bool) (p : Pos) (f : Addr) : EvalM (Array Addr) :=
  src.each (Array.emptyWithCapacity src.size) fun i out => do
    let x ← if src.fresh then ready (.int i) else pure i
    let a ← alloc (.suspended (unary compact f x)) p
    pure (.yield (out.push a))

structure Batch where
  heap : Array Cell
  out : Array Addr

@[inline] def append (fresh compact : Bool) (f : Addr) (i : Nat) (b : Batch) : Batch :=
  -- Read both fields before pushing either heap cell. Keeping b live at
  -- the first push can cause a copy of the complete heap for each index.
  let ⟨heap, out⟩ := b
  let x := if fresh then heap.size else i
  let a := if fresh then heap.size + 1 else heap.size
  let out := out.push a
  let heap := if fresh then heap.push (.succeeded (.int i)) else heap
  ⟨heap.push (.suspended (unary compact f x)), out⟩

/-- A fixed-width batch is safe only when every cell fits. A declined
    attempt leaves the entire state untouched for the checked loop. -/
@[inline] def batch (src : Inputs) (compact : Bool) (f : Addr) (s : Machine) :
    Option (Array Addr) × Machine :=
  let width := if src.fresh then 2 else 1
  if s.config.batchCalls && s.heap.size + width * src.size ≤ s.config.maxCells then
    let init : Batch := ⟨s.heap, Array.emptyWithCapacity src.size⟩
    let b := Id.run (src.each init fun i st => pure (.yield (append src.fresh compact f i st)))
    (some b.out, { s with heap := b.heap })
  else (none, s)

@[inline] def defer (p : Pos) (f : Addr) (src : Inputs) : EvalM Value := do
  let compact := (← get).config.compactCalls
  if let some xs ← modifyGet (batch src compact f) then return .list xs
  return .list (← checked src compact p f)

end NixLean.Runtime.Calls
