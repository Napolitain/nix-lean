import NixLean.Proofs.FieldIndexLoops
import NixLean.Proofs.Selection

/-! Composition with consumers of the optimized attribute sets. -/
namespace NixLean.Runtime.FieldIndex

attribute [local instance] ioLaws EvalState.laws

/-- Only the concrete shape of the field tree can differ. The consumer
    may use the positions, identity, all entries, and any evaluator effects. -/
def Respects {α : Type} (use : Value → EvalM α) : Prop :=
  ∀ (m m' : Attrs) (sites : Positions) (stamp : Nat), m.Equiv m' →
    use (.attrs m sites stamp) = use (.attrs m' sites stamp)

private def restore : View → Value
  | .fields xs sites stamp =>
    .attrs (xs.foldl (fun (t : Attrs) e => t.insert e.1 e.2) ∅) sites stamp
  | .other v => v

private theorem factor {α : Type} {use : Value → EvalM α} (ok : Respects use)
    (action : EvalM Value) :
    (action >>= use) = (observe action >>= fun x => use (restore x)) := by
  rw [observe, bind_assoc]
  apply congrArg (Bind.bind action)
  funext v
  rw [pure_bind]
  cases v <;> try rfl
  exact ok _ _ _ _ (rebuild _)

/-- General elimination rule for the observation used by both builtin
    proofs. The entire result of the continuation agrees. -/
theorem bind_equiv {α : Type} {left right : EvalM Value} {use : Value → EvalM α}
    (same : observe left = observe right) (ok : Respects use) :
    (left >>= use) = (right >>= use) := by
  rw [factor ok left, factor ok right, same]

/-- Selection of at least one named component. The producer action may
    fail, mutate the heap, or evaluate an arbitrary expression. -/
def project (ops : Ops) (p : Pos) (env : Env) (key : String) (rest : List String)
    (alt : Option Expr) (test : Bool) (producer : EvalM Value) : EvalM Value :=
  producer >>= fun v => Selection.walk ops p env alt test (key :: rest) (pure v)

theorem project_select (ops : Ops) (p : Pos) (env : Env) (base : Expr) (key : String)
    (rest : List String) (alt : Option Expr) (test : Bool) :
    project ops p env key rest alt test (ops.eval env base) =
      select ops p env base ((key :: rest).map Key.named) alt test :=
  (Selection.named ops p env base (key :: rest) alt test).symm

theorem project_equiv (ops : Ops) (p : Pos) (env : Env) (key : String)
    (rest : List String) (alt : Option Expr) (test : Bool) {left right : EvalM Value}
    (same : observe left = observe right) :
    project ops p env key rest alt test left = project ops p env key rest alt test right := by
  apply bind_equiv same
  intro m m' sites stamp eq
  simp only [Selection.walk, pure_bind, Selection.field, eq.getElem?_eq]

theorem select_equiv (ops : Ops) (p : Pos) (env : Env) (key : String)
    (rest : List String) (alt : Option Expr) (test : Bool) (x y : Expr)
    (same : observe (ops.eval env x) = observe (ops.eval env y)) :
    select ops p env x ((key :: rest).map Key.named) alt test =
      select ops p env y ((key :: rest).map Key.named) alt test := by
  rw [← project_select, ← project_select]
  exact project_equiv ops p env key rest alt test same

theorem project_mapAttrs (ops : Ops) (p q : Pos) (env : Env) (key : String)
    (rest : List String) (alt : Option Expr) (test : Bool) (a b : Addr) :
    project ops p env key rest alt test (mapAttrs ops q a b) =
      project ops p env key rest alt test (checkedMapAttrs ops q a b) :=
  project_equiv ops p env key rest alt test (mapAttrs_equiv_checked ops q a b)

theorem project_zipAttrsWith (ops : Ops) (p q : Pos) (env : Env) (key : String)
    (rest : List String) (alt : Option Expr) (test : Bool) (a b : Addr) :
    project ops p env key rest alt test (zipAttrsWith ops q a b) =
      project ops p env key rest alt test (checkedZipAttrsWith ops q a b) :=
  project_equiv ops p env key rest alt test (zipAttrsWith_equiv_checked ops q a b)

end NixLean.Runtime.FieldIndex
