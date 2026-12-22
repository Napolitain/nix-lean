import NixLean.Proofs.EvalState
import NixLean.Proofs.FieldIndexBatch
import NixLean.Eval.Builtins.Attrs

/-! Compare both production builtins with their checked allocation loops. -/
namespace NixLean.Runtime.FieldIndex

/-- Only use the state transition laws of the Lean definition of IO. No
    world token is manufactured, discarded, copied or run by this proof. -/
theorem ioLaws : LawfulMonad IO := by
  refine LawfulMonad.mk' IO ?_ ?_ ?_
  · intro α x
    funext w
    change EST.bind x (fun y => EST.pure (id y)) w = x w
    unfold EST.bind
    cases x w <;> rfl
  · intro α β x f
    rfl
  · intro α β γ x f g
    funext w
    change EST.bind (EST.bind x f) g w = EST.bind x (fun y => EST.bind (f y) g) w
    unfold EST.bind
    cases x w <;> rfl

attribute [local instance] ioLaws EvalState.laws

/-- Observe the entire result, replacing only the internal tree shape of
    the returned fields by its sorted entries. Failures stay in EvalM. -/
inductive View where
  | fields (entries : List (String × Addr)) (positions : Positions) (identity : Nat)
  | other (value : Value)

def view : Value → View
  | .attrs m ps id => .fields m.toList ps id
  | v => .other v

def observe (x : EvalM Value) : EvalM View := x >>= fun v => pure (view v)

private theorem observe_bind {α : Type} (x : EvalM α) (f : α → EvalM Value) :
    observe (x >>= f) = (x >>= fun a => observe (f a)) := bind_assoc _ _ _

private theorem continuation {α : Type} {x : EvalM α} {f g : α → EvalM Value}
    (h : ∀ a, observe (f a) = observe (g a)) :
    observe (x >>= f) = observe (x >>= g) := by
  rw [observe_bind, observe_bind]
  exact congrArg (Bind.bind x) (funext h)

private theorem observe_new {m m' : Attrs} (eq : m.Equiv m') :
    observe (newAttrs m) = observe (newAttrs m') := by
  simp only [observe, newAttrs, eq.isEmpty_eq]
  split <;> simp only [bind_assoc, pure_bind, view, eq.toList_eq]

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

private def pushName (compact : Bool) (k : String) (s : Machine) : Machine :=
  let (c, names) := nameCell compact k s.fieldNames
  {s with heap := s.heap.push c, fieldNames := names}

private theorem fieldName_ok (compact : Bool) (s : Machine) (k : String)
    (room : s.heap.size < s.config.maxCells) :
    (fieldName compact k).run.run s = pure (.ok s.heap.size, pushName compact k s) := by
  cases compact
  · exact alloc_ok s _ _ room
  · simp only [fieldName, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [bind_ok (modifyGet_run s _)]
    exact alloc_ok _ _ _ room

abbrev Checked (α : Type) := String × α → Attrs → EvalM (ForInStep Attrs)

def checkedPair (p : Pos) (compact : Bool) (f : Addr) : Checked Addr :=
  fun x m => match x with
  | (key, value) => do
    let name ← fieldName compact key
    let slot ← alloc (.suspended (mappedCall compact f name value)) p
    pure (.yield (m.insert key slot))

def checkedTriple (p : Pos) (compact : Bool) (f : Addr) : Checked (List Addr) :=
  fun x m => match x with
  | (key, xs) => do
    let name ← fieldName compact key
    let values ← ready (.list xs.reverse.toArray)
    let slot ← alloc (.suspended (mappedCall compact f name values)) p
    pure (.yield (m.insert key slot))

def before (s : Machine) : MappedBatch := ⟨s.heap, s.fieldNames⟩

def replace (s : Machine) (batch : MappedBatch) : Machine :=
  {s with heap := batch.heap, fieldNames := batch.names}

/-- A successful iteration of the checked loop has the same state and
    output map as appending cells and recording the last new address. -/
def Iteration {α : Type} (step : Step α) (stride : Nat) (checked : Checked α) : Prop :=
  ∀ (s : Machine) (k : String) (v : α) (m : Attrs),
    s.heap.size + stride ≤ s.config.maxCells →
    (checked (k, v) m).run.run s =
      pure (.ok (.yield (m.insert k (s.heap.size + (stride - 1)))), replace s (step (before s) k v))

theorem checkedPair_iteration (p : Pos) (compact : Bool) (f : Addr) :
    Iteration (appendMapped compact f) 2 (checkedPair p compact f) := by
  intro s k v m space
  have room : (pushName compact k s).heap.size < (pushName compact k s).config.maxCells := by
    simp only [pushName, Array.size_push]
    omega
  rw [checkedPair, bind_ok (fieldName_ok compact s k (by omega)), bind_ok (alloc_ok _ _ _ room)]
  simp only [replace, appendMapped, before, pushName, Array.size_push]
  rfl

theorem checkedTriple_iteration (p : Pos) (compact : Bool) (f : Addr) :
    Iteration (appendZipped compact f) 3 (checkedTriple p compact f) := by
  intro s k v m space
  have room : (pushName compact k s).heap.size < (pushName compact k s).config.maxCells := by
    simp only [pushName, Array.size_push]
    omega
  rw [checkedTriple, bind_ok (fieldName_ok compact s k (by omega)), ready,
    bind_ok (alloc_ok _ _ _ room), bind_ok (alloc_ok _ _ _ _)]
  · simp only [replace, appendZipped, before, pushName, Array.size_push]
    rfl
  · simp only [pushName, Array.size_push]
    omega

variable {α : Type} {step : Step α} {stride : Nat} {content : Content α} {checked : Checked α}

private theorem loop_ok (layout : Layout step stride content) (one : Iteration step stride checked)
    (xs : List (String × α)) (s : Machine) (m : Attrs)
    (space : s.heap.size + stride * xs.length ≤ s.config.maxCells) :
    let out := xs.foldl (fun acc e =>
      collect step (fun t => t.heap.size) (stride - 1) acc e.1 e.2) (before s, m)
    (forIn xs m checked).run.run s = pure (.ok out.2, replace s out.1) := by
  induction xs generalizing s m with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨k, v⟩ := e
    rw [List.length_cons, Nat.mul_succ] at space
    rw [List.forIn_cons, bind_ok (one s k v m (by omega))]
    let t := replace s (step (before s) k v)
    have room : t.heap.size + stride * xs.length ≤ t.config.maxCells := by
      simp only [t, replace, layout.fixed, before]
      omega
    exact ih t (m.insert k (s.heap.size + (stride - 1))) room

private def wrap (fields : Std.TreeMap String α) (step : Step α) (stride : Nat)
    (loop : EvalM Attrs) : EvalM Value := do
  match ← modifyGet (mappedBatch fields stride step) with
  | some idx => newAttrs idx
  | _ => newAttrs (← loop)

private theorem separate (layout : Layout step stride content) (one : Iteration step stride checked)
    (fields : Std.TreeMap String α) :
    let loop := forIn fields.toList ∅ checked
    observe (wrap fields step stride loop) = observe (loop >>= fun out => newAttrs out) := by
  apply EvalState.ext
  apply StateT.ext
  intro s
  rw [wrap, observe_bind, bind_ok (modifyGet_run s _)]
  by_cases allowed : s.config.linearFields ∧ s.heap.size + stride * fields.size ≤ s.config.maxCells
  · have cert := batch_correct layout fields s allowed.1 allowed.2
    unfold Correct at cert
    obtain ⟨success, same, _⟩ := cert
    have result := loop_ok layout one fields.toList s ∅ (by simpa using allowed.2)
    rw [← Std.TreeMap.foldl_eq_foldl_toList] at result
    rw [success, observe_bind, bind_ok result]
    exact congrArg (fun act : EvalM View => act.run.run _) (observe_new same)
  · have declined := (mappedBatch_fallback fields stride step s).mpr (by
      cases h : s.config.linearFields
      · exact .inl rfl
      · exact .inr (Nat.lt_of_not_ge (fun fit => allowed ⟨h, fit⟩)))
    rw [declined]

/-- Reference path with the same argument forcing and ordinary checked
    allocation per field, without attempting a fixed-width batch. -/
def checkedMapAttrs (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let compact := (← get).config.compactFields
  let fields ← attrsArg ops p b
  let out ← forIn fields.toList ∅ (checkedPair p compact a)
  newAttrs out

theorem mapAttrs_equiv_checked (ops : Ops) (p : Pos) (a b : Addr) :
    observe (mapAttrs ops p a b) = observe (checkedMapAttrs ops p a b) := by
  change observe (do
    let compact := (← get).config.compactFields
    let fields ← attrsArg ops p b
    wrap fields (appendMapped compact a) 2 (forIn fields.toList ∅ (checkedPair p compact a))) = _
  unfold checkedMapAttrs
  apply continuation
  intro s
  apply continuation
  intro fields
  exact separate (pair_layout s.config.compactFields a) (checkedPair_iteration p _ a) fields

/-- Grouping and strictness remain exactly those of the production
    builtin. Definitional equality is checked at the proof boundary. -/
private def zipProgram (ops : Ops) (p : Pos) (a b : Addr)
    (finish : Bool → Std.TreeMap String (List Addr) → EvalM Value) : EvalM Value := do
  let f ← ops.force p a
  unless f.callable do typeError p "function" f
  let mut groups : FieldUpdates.Groups := {}
  let reuse := (← get).config.seedZip
  let single := (← get).config.alterZip
  let mut fields := 0
  let limit := (← get).config.cellLimit
  for x in ← listArg ops p b do
    let m ← attrsArg ops p x
    fields := fields + m.size
    if fields > limit then failAt p "resource" "too many fields in zipAttrsWith"
    groups := FieldUpdates.collect reuse single groups m
  let compact := (← get).config.compactFields
  finish compact groups

def checkedZipAttrsWith (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value :=
  zipProgram ops p a b fun compact groups => do
    let out ← forIn groups ∅ (checkedTriple p compact a)
    newAttrs out

private theorem zip_continuation (ops : Ops) (p : Pos) (a b : Addr)
    (f g : Bool → Std.TreeMap String (List Addr) → EvalM Value)
    (eq : ∀ compact groups, observe (f compact groups) = observe (g compact groups)) :
    observe (zipProgram ops p a b f) = observe (zipProgram ops p a b g) := by
  unfold zipProgram
  apply continuation
  intro fn
  split
  · repeat first | apply eq | apply continuation; intro
  · repeat first | apply eq | apply continuation; intro

theorem zipAttrsWith_equiv_checked (ops : Ops) (p : Pos) (a b : Addr) :
    observe (zipAttrsWith ops p a b) = observe (checkedZipAttrsWith ops p a b) := by
  change observe (zipProgram ops p a b fun compact groups =>
    wrap groups (appendZipped compact a) 3 (forIn groups ∅ (checkedTriple p compact a))) = _
  apply zip_continuation
  intro compact groups
  rw [Std.TreeMap.forIn_eq_forIn_toList]
  exact separate (triple_layout compact a) (checkedTriple_iteration p _ a) groups

end NixLean.Runtime.FieldIndex
