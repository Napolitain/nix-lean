import NixLean.Runtime.Calls
import NixLean.Proofs.FieldIndexLoops
import NixLean.Proofs.Force

/-! Compact unary work and prechecked allocation of lazy list elements. -/
namespace NixLean.Runtime.Calls

attribute [local instance] FieldIndex.ioLaws EvalState.laws

/-- Applying the argument directly has the full EvalM behavior of the
    one-element argument list, including any effects of forcing the function. -/
theorem runWork_unary (ops : Ops) (p : Pos) (compact : Bool) (f x : Addr) :
    runWork ops p (unary compact f x) = runWork ops p (.call f [x]) := by
  cases compact
  · rfl
  · simp [unary, runWork, appMany]

def install (s : Machine) (a f x : Addr) (compact : Bool) : Machine :=
  { s with heap := Heap.write s.heap a (.suspended (unary compact f x)) }

/-- Once the target is marked running, neither representation is visible
    to the nested application, even if it inspects the heap. -/
theorem begin_install (s : Machine) (a f x : Addr) (compact : Bool) :
    (install s a f x compact).beginDemand a = s.beginDemand a := by
  simp [install, Machine.beginDemand, Heap.write, Array.setIfInBounds_setIfInBounds]

def needsRetry : Except Diagnostic Value → Bool
  | .error d => d.category == "resource"
  | .ok _ => false

/-- Every returning application has the same result and final state for
    either encoding, except that a resource retry reinstalls the chosen
    encoding. The application may allocate or force other cells. -/
theorem force_unary (ops : Ops) (p : Pos) (s : Machine) (a f x : Addr)
    (existsSlot : a < s.heap.size)
    (w w' : Void IO.RealWorld) (r : Except Diagnostic Value) (after : Machine)
    (work : (runWork ops p (.call f [x])).run.run (s.beginDemand a) w = .ok (r, after) w')
    (compact : Bool) :
    (force ops p a).run.run (install s a f x compact) w =
      .ok (r, if needsRetry r then
          install after a f x compact
        else {after with heap := Heap.write after.heap a (.evaluated r)}) w' := by
  have found : (install s a f x compact).heap[a]? = some (.suspended (unary compact f x)) := by
    simp [install, Heap.write, existsSlot]
  rw [force_suspended ops p a _ _ found w w' r after (by
    rw [runWork_unary, begin_install]; exact work)]
  cases r with
  | ok => simp [needsRetry, Heap.complete, Heap.Cell.evaluated]
  | error d =>
    by_cases retry : d.category = "resource" <;>
      simp [needsRetry, Heap.complete, Heap.Cell.evaluated, retry, install]

/-- With the running slot still live, the next legal demands observe a
    memoized result or the original suspension ready to retry. -/
theorem later_demand (ops : Ops) (p : Pos) (s : Machine) (a f x : Addr)
    (existsSlot : a < s.heap.size)
    (w w' : Void IO.RealWorld) (r : Except Diagnostic Value) (after : Machine)
    (work : (runWork ops p (.call f [x])).run.run (s.beginDemand a) w = .ok (r, after) w')
    (live : after.heap[a]? = some .evaluating) (compact : Bool) :
    ∃ next, (force ops p a).run.run (install s a f x compact) w = .ok (r, next) w' ∧
      if needsRetry r then next.heap[a]? = some (.suspended (unary compact f x))
      else ∀ (other : Machine), Heap.History next.heap other.heap →
        ∀ (ops' : Ops) (q : Pos), (force ops' q a).run.run other = pure (r, other.hit) := by
  refine ⟨_, force_unary ops p s a f x existsSlot w w' r after work compact, ?_⟩
  have lt := (Array.getElem?_eq_some_iff.mp live).choose
  cases h : needsRetry r
  · simp only [Bool.false_eq_true, ↓reduceIte]
    intro other legal ops' q
    apply force_cached ops' q a other r
    apply legal.stable
    simp [Heap.write, lt]
  · simp [install, Heap.write, lt]

private def items : Inputs → List Nat
  | .mapped xs => xs.toList
  | .generated n => List.range' 0 n

private theorem items_size (src : Inputs) : (items src).length = src.size := by
  cases src <;> simp [items, Inputs.size]

private theorem each_eq {m : Type → Type} [Monad m] {β : Type}
    (src : Inputs) (b : β) (step : Nat → β → m (ForInStep β)) :
    src.each b step = forIn (items src) b step := by
  cases src with
  | mapped => exact Array.forIn_toList.symm
  | generated => simp [Inputs.each, items, Std.Legacy.Range.size]

private def width (fresh : Bool) := if fresh then 2 else 1

private theorem append_size (fresh compact : Bool) (f i : Nat) (b : Batch) :
    (append fresh compact f i b).heap.size = b.heap.size + width fresh := by
  cases fresh <;> simp [append, width, Nat.add_assoc]

private theorem get_run (s : Machine) : (get : EvalM Machine).run.run s = pure (.ok s, s) := rfl

private theorem modifyGet_run {α : Type} (s : Machine) (f : Machine → α × Machine) :
    (modifyGet f : EvalM α).run.run s = pure (.ok (f s).1, (f s).2) := rfl

private theorem bind_ok {α β : Type} {x : EvalM α} {s t : Machine} {a : α}
    (got : x.run.run s = pure (.ok a, t)) (f : α → EvalM β) :
    (x >>= f).run.run s = (f a).run.run t := by
  simp only [EvalState.run_bind, StateT.run_bind, got, pure_bind]

private theorem alloc_ok (s : Machine) (c : Cell) (p : Pos)
    (room : s.heap.size < s.config.maxCells) :
    (alloc c p).run.run s = pure (.ok s.heap.size, {s with heap := s.heap.push c}) := by
  rw [alloc, bind_ok (get_run s), pure_bind, bind_ok (get_run s), ite_eq_right (Nat.not_le.mpr room)]
  rfl

private def step (fresh compact : Bool) (p : Pos) (f : Addr) (i : Nat) (out : Array Addr) :
    EvalM (ForInStep (Array Addr)) := do
  let x ← if fresh then ready (.int i) else pure i
  let a ← alloc (.suspended (unary compact f x)) p
  pure (.yield (out.push a))

private theorem step_ok (fresh compact : Bool) (p : Pos) (f i : Nat)
    (s : Machine) (out : Array Addr) (room : s.heap.size + width fresh ≤ s.config.maxCells) :
    let b := append fresh compact f i ⟨s.heap, out⟩
    (step fresh compact p f i out).run.run s =
      pure (.ok (.yield b.out), { s with heap := b.heap }) := by
  cases fresh
  · simp only [step, Bool.false_eq_true, ↓reduceIte, pure_bind]
    simp [width] at room
    rw [bind_ok (alloc_ok s _ _ (by omega))]
    rfl
  · simp only [step, ↓reduceIte, ready]
    simp [width] at room
    rw [bind_ok (alloc_ok s _ _ (by omega)), bind_ok (alloc_ok _ _ _ _)]
    · simp only [Array.size_push]
      rfl
    · simp only [Array.size_push]; omega

private theorem loop_ok (fresh compact : Bool) (p : Pos) (f : Addr)
    (xs : List Nat) (s : Machine) (out : Array Addr)
    (room : s.heap.size + width fresh * xs.length ≤ s.config.maxCells) :
    let b := xs.foldl (fun b i => append fresh compact f i b) ⟨s.heap, out⟩
    (forIn xs out (step fresh compact p f)).run.run s =
      pure (.ok b.out, { s with heap := b.heap }) := by
  induction xs generalizing s out with
  | nil => rfl
  | cons i xs ih =>
    rw [List.length_cons, Nat.mul_succ] at room
    rw [List.forIn_cons, bind_ok (step_ok fresh compact p f i s out (by omega))]
    let b := append fresh compact f i ⟨s.heap, out⟩
    exact ih {s with heap := b.heap} b.out (by simp only [b, append_size]; omega)

/-- A declined batch leaves the exact original machine for the checked
    loop, including when a failure would occur on the very last push. -/
theorem batch_fallback (src : Inputs) (compact : Bool) (f : Addr) (s : Machine) :
    batch src compact f s = (none, s) ↔
      s.config.batchCalls = false ∨
      s.config.maxCells < s.heap.size + (if src.fresh then 2 else 1) * src.size := by
  cases h : s.config.batchCalls <;> simp [batch, h]

/-- Equality of the actual allocation action with checked allocation. It
    covers every capacity, including zero and partial failure. -/
theorem defer_checked (p : Pos) (f : Addr) (src : Inputs) :
    defer p f src = (do
      let compact := (← get).config.compactCalls
      return Value.list (← checked src compact p f)) := by
  apply EvalState.ext
  apply StateT.ext
  intro s
  rw [defer, bind_ok (get_run s), bind_ok (modifyGet_run s _), bind_ok (get_run s)]
  by_cases allowed : s.config.batchCalls ∧
      s.heap.size + width src.fresh * src.size ≤ s.config.maxCells
  · have eq := loop_ok src.fresh s.config.compactCalls p f (items src) s
      (Array.emptyWithCapacity src.size) (by rw [items_size]; exact allowed.2)
    change _ = (src.each (Array.emptyWithCapacity src.size)
      (step src.fresh s.config.compactCalls p f) >>= fun xs => pure (Value.list xs)).run.run s
    rw [each_eq, bind_ok eq]
    unfold width at allowed
    simp only [batch, allowed.1, allowed.2, decide_true, Bool.and_self, ↓reduceIte,
      each_eq, List.forIn_pure_yield_eq_foldl]
    rfl
  · have declined := (batch_fallback src s.config.compactCalls f s).mpr (by
      cases h : s.config.batchCalls
      · exact .inl rfl
      · exact .inr (Nat.lt_of_not_ge (fun fit => allowed ⟨h, fit⟩)))
    rw [declined]

private def callable (ops : Ops) (p : Pos) (f : Addr) : EvalM Value := do
  let v ← ops.force p f
  unless v.callable do typeError p "function" v
  return v

/-- The non-filtering builtin preserves the checked loop, including
    skipping the function check when the input list is empty. -/
theorem map_checked (ops : Ops) (p : Pos) (f b : Addr) :
    mapOrFilter ops p false f b = (do
      let xs ← listArg ops p b
      if xs.isEmpty then return .list #[]
      let _ ← callable ops p f
      let compact := (← get).config.compactCalls
      let mut out := Array.emptyWithCapacity xs.size
      for x in xs do
        out := out.push (← alloc (.suspended (unary compact f x)) p)
      return .list out) := by
  simp only [mapOrFilter, Bool.not_false, ↓reduceIte, defer_checked, checked, Inputs.each,
    Inputs.size, Inputs.fresh, Bool.false_eq_true, pure_bind]
  rfl

/-- genList checks the length and function before the allocator. Every
    index cell is allocated before the corresponding application. -/
theorem genList_checked (ops : Ops) (p : Pos) (f b : Addr) :
    genList ops p f b = (do
      let n ← asInt p (← ops.force p b)
      if n < 0 then failAt p "index" "negative list length"
      discard <| callable ops p f
      if n.toNat > (← get).config.maxListLength then failAt p "resource" "list length limit exceeded"
      let compact := (← get).config.compactCalls
      let mut out := Array.emptyWithCapacity n.toNat
      for i in [:n.toNat] do
        let x ← ready (.int i)
        out := out.push (← alloc (.suspended (unary compact f x)) p)
      return .list out) := by
  simp only [genList, defer_checked, checked, Inputs.each, Inputs.size, Inputs.fresh, ↓reduceIte]
  rfl

end NixLean.Runtime.Calls
