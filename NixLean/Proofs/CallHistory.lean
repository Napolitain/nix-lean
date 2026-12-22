import NixLean.Proofs.Calls

/-! Compare repeated demands for one slot with different encodings of the
    same work. Language failures are observed, including recoverable limits.
    A host IO failure stops the observation. -/
namespace NixLean.Runtime.Calls

private theorem get_step (s : Machine) (w : Void IO.RealWorld) :
    (get : EvalM Machine) s w = .ok s s w := rfl
private theorem modify_step (f : Machine → Machine) (s : Machine) (w : Void IO.RealWorld) :
    (modify f : EvalM Unit) s w = .ok () (f s) w := rfl
private theorem pure_step {α} (v : α) (s : Machine) (w : Void IO.RealWorld) :
    (pure v : EvalM α) s w = .ok v s w := rfl

/-- Host failure while demanding a job must leave the outer IO channel
    failed, without converting the failure into a language diagnostic. -/
theorem force_io_error (ops : Ops) (p : Pos) (a : Addr) (s : Machine) (job : Work)
    (found : s.heap[a]? = some (.suspended job))
    (w w' : Void IO.RealWorld) (e : IO.Error)
    (work : (runWork ops p job).run.run (s.beginDemand a) w = .error e w') :
    (force ops p a).run.run s w = .error e w' := by
  have raw : runWork ops p job (s.beginDemand a) w = .ioError e w' := by
    rw [EvalState.run_world] at work
    cases h : runWork ops p job (s.beginDemand a) w <;> rw [h] at work <;> cases work
    rfl
  unfold Machine.beginDemand at raw
  rw [force_eq_reference]
  simp only [EvalState.run_world, forceReference, getCell, putCell, bump, EvalState.bind_world,
    EvalState.catch_world, get_step, modify_step, pure_step, found, Cell.inspect_suspended,
    runPacked_suspended, raw]

def replace (s : Machine) (a : Addr) (job : Work) : Machine :=
  {s with heap := Heap.write s.heap a (.suspended job)}

private theorem found (s : Machine) (a : Addr) (job : Work) (live : a < s.heap.size) :
    (replace s a job).heap[a]? = some (.suspended job) := by
  simp [replace, Heap.write, live]

private theorem begin_replace (s : Machine) (a : Addr) (job : Work) :
    (replace s a job).beginDemand a = s.beginDemand a := by
  simp [replace, Machine.beginDemand, Heap.write, Array.setIfInBounds_setIfInBounds]

/-- Force the actual address using each supplied set of recursive operations
    and source position. Keep the entire sequence and a final observation. -/
def history {β : Type} (a : Addr) (post : Machine → β) :
    List (Ops × Pos) → Machine → IO (List (Except Diagnostic Value) × β)
  | [], s => pure ([], post s)
  | (ops, p) :: rest, s => do
    let (r, t) ← (force ops p a).run.run s
    let (tail, z) ← history a post rest t
    return (r :: tail, z)

private theorem io_step {α β} (x : IO α) (f : α → IO β) (w : Void IO.RealWorld) :
    (x >>= f) w = match x w with
      | .ok a w' => f a w'
      | .error e w' => .error e w' := by
  change EST.bind x f w = _
  unfold EST.bind
  cases x w <;> rfl

/-- Work that agrees for every recursive operation and position gives
    identical observations on any finite sequence of demands. The postcondition
    may inspect the entire machine but must identify the two pending forms. -/
theorem history_eq {β : Type} (a : Addr) (j k : Work)
    (same : ∀ ops p, runWork ops p j = runWork ops p k)
    (post : Machine → β) (observe : ∀ s, post (replace s a j) = post (replace s a k))
    (requests : List (Ops × Pos)) (s : Machine) :
    history a post requests (replace s a j) = history a post requests (replace s a k) := by
  induction requests generalizing s with
  | nil => simp only [history, observe]
  | cons request requests ih =>
    obtain ⟨ops, p⟩ := request
    by_cases live : a < s.heap.size
    · have l := found s a j live
      have r := found s a k live
      funext w
      cases h : (runWork ops p k).run.run (s.beginDemand a) w with
      | error err w' =>
        have left := force_io_error ops p a _ j l w w' err (by rw [same, begin_replace]; exact h)
        have right := force_io_error ops p a _ k r w w' err (by rw [begin_replace]; exact h)
        simp only [history, io_step, left, right]
      | ok pair w' =>
        obtain ⟨result, t⟩ := pair
        have left := force_suspended ops p a _ j l w w' result t (by rw [same, begin_replace]; exact h)
        have right := force_suspended ops p a _ k r w w' result t (by rw [begin_replace]; exact h)
        simp only [history, io_step, left, right]
        cases result with
        | ok => rfl
        | error d =>
          by_cases retry : d.category == "resource"
          · simp only [Cell.complete, retry, ↓reduceIte]
            unfold replace at ih
            rw [ih t]
          · simp only [Cell.complete, retry, Bool.false_eq_true, ↓reduceIte]
    · simp [replace, Heap.write, Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_gt live)]

/-- Normalize the encoding of an unforced call at just one address. Leave
    completed cells, all other addresses, counters and configuration intact. -/
def normalizeAt (a : Addr) (s : Machine) : Machine :=
  match s.heap[a]? with
  | some (.call1 f x) => replace s a (.call f [x])
  | some (.call2 f x y) => replace s a (.call f [x, y])
  | _ => s

theorem unary_history (a f x : Addr) (requests : List (Ops × Pos)) (s : Machine) :
    history a (normalizeAt a) requests (install s a f x true) =
      history a (normalizeAt a) requests (install s a f x false) := by
  apply history_eq a (.call1 f x) (.call f [x])
    (fun ops p => runWork_unary ops p true f x)
  intro t
  by_cases live : a < t.heap.size
  · simp [normalizeAt, replace, Heap.write, live, Cell.suspended, Array.setIfInBounds_setIfInBounds]
  · simp [replace, Heap.write, Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_gt live)]

theorem binary_history (a f x y : Addr) (requests : List (Ops × Pos)) (s : Machine) :
    history a (normalizeAt a) requests (replace s a (mappedCall true f x y)) =
      history a (normalizeAt a) requests (replace s a (mappedCall false f x y)) := by
  apply history_eq a (.call2 f x y) (.call f [x, y])
    (fun ops p => runWork_mappedCall ops p true f x y)
  intro t
  by_cases live : a < t.heap.size
  · simp [normalizeAt, replace, Heap.write, live, Cell.suspended, Array.setIfInBounds_setIfInBounds]
  · simp [replace, Heap.write, Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_gt live)]

end NixLean.Runtime.Calls
