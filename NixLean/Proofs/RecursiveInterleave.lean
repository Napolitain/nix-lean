import NixLean.Semantics.RecursiveInterleave
import NixLean.Proofs.RecursiveHistory

/-! Interleaving demands across independent recursive groups. -/
namespace NixLean.Recursive.Interleave
open NixLean.Runtime

structure Slot where
  code : Code
  outer : Env
  addr : Addr
  name : code.name ≠ "__curPos"

structure Table (n : Nat) where
  atSlot : Fin n → Slot
  distinct : ∀ i j, i ≠ j → (atSlot i).addr ≠ (atSlot j).addr

variable {n : Nat}

def Slot.cell (x : Slot) (cached : Bool) : Cell :=
  x.code.cell x.outer x.addr cached

def Slot.answer (x : Slot) (p : Pos) (reply : Reply) : Result :=
  x.code.readback x.outer x.addr p reply

def Table.address (table : Table n) (i : Fin n) : Addr := (table.atSlot i).addr

def Table.kind (table : Table n) (i : Fin n) : Producer := (table.atSlot i).code.kind

def Table.answer (table : Table n) (p : Pos) (response : Response n) : Result :=
  (table.atSlot response.1).answer p response.2

def shift (base : Machine) (l : Log n) (heap : Array Cell) : Machine :=
  {base with heap
             stats := {base.stats with forced := base.stats.forced + l.starts
                                       hits := base.stats.hits + l.reads
                                       expressions := base.stats.expressions + l.visits}}

/-- This fixes all heap lookups, including unrelated live work and
    addresses past the end. Every non-heap field has a specified value. -/
structure Matches (table : Table n) (base : Machine) (l : Log n) (s : Machine) : Prop where
  control : s = shift base l s.heap
  slots : ∀ i, s.heap[(table.atSlot i).addr]? = some ((table.atSlot i).cell (l.cached i))
  rest : ∀ a : Addr, (∀ i, (table.atSlot i).addr ≠ a) → s.heap[a]? = base.heap[a]?

variable {table : Table n} {base s : Machine} {l : Log n}

private theorem budget (h : Matches table base l s) :
    room s = decide (l.visits < remaining base) := by
  rw [h.control]
  simp only [room, shift, remaining]
  exact decide_eq_decide.mpr (by omega)

private theorem counts (h : Matches table base l s) (i : Fin n) (event : Event) :
    let x := table.atSlot i
    let t := x.code.next x.outer x.addr s event
    t = shift base (l.update i event) t.heap := by
  rw [h.control]
  cases event <;>
    simp only [Code.next, visit, shift, Log.update, Log.entry, Ledger.record, Machine.hit,
      Machine.beginDemand, Interpreter.advance, Nat.add_assoc]

private theorem retained (x : Slot) (s : Machine) (cached : Bool)
    (ready : s.heap[x.addr]? = some (x.cell cached)) (depth : Nat) :
    let event := (request x.code.kind cached (room s) depth).2
    let t := x.code.next x.outer x.addr s event
    t.heap[x.addr]? = some (x.cell (({cached} : Ledger).record event).cached) := by
  have lt := (Array.getElem?_eq_some_iff.mp ready).choose
  cases depth with
  | zero => exact ready
  | succ depth =>
    cases cached
    · simp only [request, Bool.false_eq_true, ↓reduceIte]
      repeat' split
      all_goals
        simp [Code.next, Machine.beginDemand, visit, Interpreter.advance,
          Heap.write, lt, Slot.cell, Ledger.record] <;> rfl
    · exact ready

private theorem updated (l : Log n) (i : Fin n) (event : Event) :
    (l.update i event).cached i =
      (({cached := l.cached i} : Ledger).record event).cached := by
  cases event <;> simp [Log.update, Log.entry, Ledger.record]

/-- Every transition changes at most the selected slot. In particular
    another slot that is pending after a retry remains available. -/
theorem step (prim : Primitives) (p : Pos) (h : Matches table base l s)
    (direct : base.redirects.isEmpty) (i : Fin n) (depth : Nat) :
    let x := table.atSlot i
    let decision := request (table.kind i) (l.cached i) (decide (l.visits < remaining base)) depth
    let t := x.code.next x.outer x.addr s decision.2
    ((operations prim depth).force p x.addr).run.run s = pure (x.answer p decision.1, t) ∧
      Matches table base (l.update i decision.2) t ∧ Protects s t := by
  have straight : s.redirects.isEmpty := by rw [h.control]; exact direct
  let x := table.atSlot i
  have ready := h.slots i
  have ran := demand prim depth p x.outer x.code x.addr s (l.cached i) x.name straight ready
  have legal := demand_protects x.code x.outer s depth x.addr (l.cached i) ready
  dsimp only
  rw [← budget h]
  refine ⟨ran, ⟨counts h i _, ?_, ?_⟩, legal⟩
  · intro j
    by_cases same : i = j
    · subst j
      rw [updated]
      exact retained x s _ ready depth
    · rw [other _ _ _ _ (table.distinct i j same), h.slots j]
      simp only [Log.update, ite_eq_right same]
  · intro a outside
    rw [other _ _ _ _ (outside i)]
    exact h.rest a outside

/-- Each action is a call to the actual interpreter. The client catches
    language and resource diagnostics and keeps the returned machine. -/
def execute (prim : Primitives) (p : Pos) (addresses : Fin n → Addr) :
    List (Request n) → StateT Machine IO (List Result)
  | [] => pure []
  | (i, depth) :: tail => do
    let x ← ((operations prim depth).force p (addresses i)).run
    let xs ← execute prim p addresses tail
    return x :: xs

private theorem ioPure {α β} (x : α) (f : α → IO β) : (pure x >>= f) = f x := rfl

theorem schedule (prim : Primitives) (p : Pos) (h : Matches table base l s)
    (direct : base.redirects.isEmpty) (requests : List (Request n)) :
    let result := predict table.kind (remaining base) l requests
    ∃ t, (execute prim p table.address requests).run s = pure (result.1.map (table.answer p), t) ∧
      Matches table base result.2 t ∧ Protects s t := by
  induction requests generalizing l s with
  | nil => exact ⟨s, rfl, h, .mk (.refl _) (fun _ a => a)⟩
  | cons item rest ih =>
    obtain ⟨i, depth⟩ := item
    obtain ⟨ran, valid, safe⟩ := step prim p h direct i depth
    obtain ⟨t, later, matchesFinal, safeFinal⟩ := ih valid
    refine ⟨t, ?_, matchesFinal, safe.trans safeFinal⟩
    rw [execute, StateT.run_bind, Table.address, ran, ioPure]
    simp only [StateT.run_bind, later, ioPure]
    rfl

/-- Independent groups may use different outer environments and may
    reuse the same names. Only their newly allocated addresses differ. -/
structure Group where
  code : Code
  outer : Env
  name : code.name ≠ "__curPos"

def layout (groups : Fin n → Group) (base : Nat) : Table n where
  atSlot i := ⟨(groups i).code, (groups i).outer, base + i.val, (groups i).name⟩
  distinct _ _ different eq := different (Fin.ext (Nat.add_left_cancel eq))

def loaded (groups : Fin n → Group) (s : Machine) : Machine :=
  let slots := layout groups s.heap.size
  {s with heap := s.heap ++ Array.ofFn fun i => (slots.atSlot i).cell false}

theorem loaded_matches (groups : Fin n → Group) (s : Machine) :
    Matches (layout groups s.heap.size) (loaded groups s) {} (loaded groups s) := by
  refine ⟨rfl, ?_, fun _ _ => rfl⟩
  intro i
  simp only [loaded, layout, Array.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, Array.getElem?_ofFn, dite_eq_left i.isLt]

private theorem loaded_succ (groups : Fin (n+1) → Group) (s : Machine) :
    loaded groups s =
      loaded (fun i : Fin n => groups i.succ)
        ((groups 0).code.install (groups 0).outer s) := by
  simp only [loaded, Array.ofFn_succ', layout, Slot.cell, Code.install, Fin.val_zero,
    Fin.val_succ, Nat.add_zero, Array.size_push, ← Array.append_assoc, Array.append_singleton]
  simp only [Nat.add_assoc, Nat.add_comm 1]
  rfl

/-- The address function is assembled from the frames returned by the
    binder. The observation client receives these addresses directly. -/
def installAll (ops : Ops) (p : Pos) :
    (n : Nat) → (Fin n → Group) → EvalM (Fin n → Addr)
  | 0, _ => pure Fin.elim0
  | n+1, groups => do
    let x := groups 0
    let (frame, _) ← bindings ops p x.outer true x.code.group none
    let a ← requireField p frame x.code.selected
    let rest ← installAll ops p n (fun i => groups i.succ)
    pure (Fin.cases a rest)

private theorem install_cons (ops : Ops) (p : Pos) (groups : Fin (n+1) → Group) (s : Machine)
    (room : s.heap.size < s.config.maxCells) (direct : s.redirects.isEmpty) :
    let x := groups 0
    let tail := installAll ops p n (fun i => groups i.succ)
    (installAll ops p (n+1) groups).run.run s =
      ((tail >>= fun rest => pure (Fin.cases s.heap.size rest)) :
        EvalM (Fin (n+1) → Addr)).run.run (x.code.install x.outer s) := by
  let x := groups 0
  have found : requireField p (x.code.frame s.heap.size) x.code.selected = pure s.heap.size := by
    rw [requireField, selected_addr]
  rw [installAll, Interpreter.bind_ok (install ops p x.outer x.code s room x.name direct)]
  dsimp only
  rw [found]
  rfl

theorem installAll_correct (ops : Ops) (p : Pos) (groups : Fin n → Group) (s : Machine)
    (room : n ≤ s.config.maxCells - s.heap.size) (direct : s.redirects.isEmpty) :
    (installAll ops p n groups).run.run s =
      pure (.ok (layout groups s.heap.size).address, loaded groups s) ∧ Protects s (loaded groups s) := by
  induction n generalizing s with
  | zero =>
    have empty : loaded groups s = s := by simp [loaded]
    have none : (layout groups s.heap.size).address = Fin.elim0 := by
      funext i
      exact Fin.elim0 i
    rw [empty, none]
    exact ⟨rfl, .mk (.refl _) (fun _ x => x)⟩
  | succ n ih =>
    let x := groups 0
    let t := x.code.install x.outer s
    let rest := fun i : Fin n => groups i.succ
    have remaining : n ≤ t.config.maxCells - t.heap.size := by
      simp only [t, Code.install, Array.size_push]
      omega
    obtain ⟨later, safe⟩ := ih rest t remaining direct
    rw [loaded_succ]
    refine ⟨?_, (install_protects x.outer x.code s).trans safe⟩
    have coords : (layout groups s.heap.size).address =
        Fin.cases s.heap.size (layout rest t.heap.size).address := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        simp only [Fin.cases_succ, Table.address, layout, t, Code.install, Array.size_push,
          Fin.val_succ, Nat.add_assoc, Nat.add_comm 1]
    rw [install_cons ops p groups s (by omega) direct, coords, Interpreter.bind_ok later]
    rfl

def run (prim : Primitives) (p : Pos) (groups : Fin n → Group) (requests : List (Request n)) :
    EvalM (List Result) := do
  let addr ← installAll (operations prim 1) p n groups
  EvalState.ofRun (do return .ok (← execute prim p addr requests))

theorem run_schedule (prim : Primitives) (p : Pos) (groups : Fin n → Group) (s : Machine)
    (room : n ≤ s.config.maxCells - s.heap.size) (direct : s.redirects.isEmpty)
    (requests : List (Request n)) :
    let slots := layout groups s.heap.size
    let result := predict slots.kind (remaining s) {} requests
    ∃ t, (run prim p groups requests).run.run s =
        pure (.ok (result.1.map (slots.answer p)), t) ∧
      Matches slots (loaded groups s) result.2 t ∧ Protects s t := by
  obtain ⟨installed, protectedBefore⟩ :=
    installAll_correct (operations prim 1) p groups s room direct
  obtain ⟨t, seen, consistent, protectedAfter⟩ :=
    schedule prim p (loaded_matches groups s) direct requests
  refine ⟨t, ?_, consistent, protectedBefore.trans protectedAfter⟩
  rw [run, Interpreter.bind_ok installed, EvalState.run_ofRun]
  change ((execute prim p _ requests >>= fun rs => pure (Except.ok rs)) :
    StateT Machine IO (Except Diagnostic (List Result))).run (loaded groups s) = _
  rw [StateT.run_bind, seen, ioPure]
  rfl

/-- Reconstruct the entire machine from the original input and the model
    log. No intermediate interpreter result is needed. -/
def image (groups : Fin n → Group) (s : Machine) (l : Log n) : Machine :=
  let slots := layout groups s.heap.size
  shift s l (s.heap ++ Array.ofFn fun i => (slots.atSlot i).cell (l.cached i))

theorem reconstruct {groups : Fin n → Group} {t : Machine}
    (h : Matches (layout groups s.heap.size) (loaded groups s) l t) :
    t = image groups s l := by
  let slots := layout groups s.heap.size
  have heap : t.heap =
      s.heap ++ Array.ofFn fun i => (slots.atSlot i).cell (l.cached i) := by
    apply Array.ext_getElem?
    intro a
    by_cases inside : s.heap.size ≤ a ∧ a - s.heap.size < n
    · let i : Fin n := ⟨a - s.heap.size, inside.2⟩
      have index : (layout groups s.heap.size |>.atSlot i).addr = a :=
        Nat.add_sub_of_le inside.1
      rw [Array.getElem?_append_right inside.1, Array.getElem?_ofFn, dite_eq_left inside.2]
      have read := h.slots i
      rw [index] at read
      exact read
    · have outside : ∀ i, (layout groups s.heap.size |>.atSlot i).addr ≠ a := by
        intro i eq
        change s.heap.size + i.val = a at eq
        omega
      rw [h.rest a outside]
      simp only [loaded, Array.getElem?_append]
      split
      · rfl
      · have ge : ¬ a - s.heap.size < n := by omega
        rw [Array.getElem?_ofFn, Array.getElem?_ofFn, dite_eq_right ge, dite_eq_right ge]
  rw [h.control, heap]
  rfl

theorem exact_run (prim : Primitives) (p : Pos) (groups : Fin n → Group) (s : Machine)
    (room : n ≤ s.config.maxCells - s.heap.size) (direct : s.redirects.isEmpty)
    (requests : List (Request n)) :
    let slots := layout groups s.heap.size
    let result := predict slots.kind (remaining s) {} requests
    let final := image groups s result.2
    (run prim p groups requests).run.run s =
      pure (.ok (result.1.map (slots.answer p)), final) ∧ Protects s final := by
  obtain ⟨t, seen, consistent, safe⟩ := run_schedule prim p groups s room direct requests
  rw [reconstruct consistent] at seen safe
  exact ⟨seen, safe⟩

/-- The part of an independent family that fits in the remaining heap. -/
def takeGroups {m : Nat} (groups : Fin n → Group) (short : m < n) (i : Fin m) : Group :=
  groups ⟨i.val, Nat.lt_trans i.isLt short⟩

private theorem install_short (ops : Ops) (p : Pos) {m : Nat} (groups : Fin n → Group)
    (s : Machine) (short : m < n) (free : s.config.maxCells - s.heap.size = m)
    (ordinary : s.config.recordCells = 0) (direct : s.redirects.isEmpty) :
    let t := loaded (takeGroups groups short) s
    (installAll ops p n groups).run.run s =
      pure (.error ⟨"resource", "heap cell limit exceeded", p⟩, t) ∧ Protects s t := by
  induction m generalizing n s with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      have empty : loaded (takeGroups groups short) s = s := by simp [loaded]
      rw [empty]
      refine ⟨?_, .mk (.refl _) (fun _ x => x)⟩
      let g := groups 0
      rw [installAll, Interpreter.bind_error (install_full ops p g.outer g.code s (by omega) ordinary g.name)]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      let x := groups 0
      let t := x.code.install x.outer s
      let rest := fun i : Fin n => groups i.succ
      have remaining : t.config.maxCells - t.heap.size = m := by
        simp only [t, Code.install, Array.size_push]
        omega
      obtain ⟨later, safe⟩ := ih rest t (Nat.lt_of_succ_lt_succ short) remaining ordinary direct
      rw [loaded_succ]
      refine ⟨?_, (install_protects x.outer x.code s).trans safe⟩
      rw [install_cons ops p groups s (by omega) direct, Interpreter.bind_error later]
      rfl

/-- Failed setup retains the successfully installed prefix and starts no
    demands. This includes the case where the heap is already over budget.
    An evaluation that records its reads has a limit of its own instead. -/
theorem short_run (prim : Primitives) (p : Pos) (groups : Fin n → Group) (s : Machine)
    (short : s.config.maxCells - s.heap.size < n) (ordinary : s.config.recordCells = 0) (direct : s.redirects.isEmpty)
    (requests : List (Request n)) :
    let t := loaded (takeGroups groups short) s
    (run prim p groups requests).run.run s =
      pure (.error ⟨"resource", "heap cell limit exceeded", p⟩, t) ∧ Protects s t := by
  obtain ⟨failed, safe⟩ := install_short (operations prim 1) p groups s short rfl ordinary direct
  exact ⟨Interpreter.bind_error failed _, safe⟩

end NixLean.Recursive.Interleave
