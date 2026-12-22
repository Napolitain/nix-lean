import NixLean.Proofs.Lexical
import NixLean.Proofs.Context

/-! Compare the runtime chain with the former list of ordered tables. -/
namespace NixLean.Runtime

/-- Only the proof model reconstructs a table for each direct parameter. -/
def Frames.tables : Frames → List Attrs
  | .empty => []
  | .table frame tail _ => frame :: tail.tables
  | .param x a tail => ({} : Attrs).insert x a :: tail.tables

def Frames.ofTables : List Attrs → Frames
  | [] => .empty
  | frame :: tail => .table frame (ofTables tail) .full

theorem Frames.tables_ofTables (xs : List Attrs) : (ofTables xs).tables = xs := by
  induction xs <;> simp [ofTables, tables, *]

/-- Every mixed chain has exactly the original lookup, including missing
    keys, duplicate names, empty tables and aliases of the same address. -/
theorem Frames.lookup_tables (fs : Frames) (key : String) :
    fs.lookup key = fs.tables.findSome? (·.get? key) := by
  induction fs with
  | empty => rfl
  | table m outer mask ih =>
    simp only [Frames.lookup, tables, List.findSome?_cons, ih]
    cases m.get? key <;> rfl
  | param x a outer ih =>
    by_cases h : key = x
    · subst x
      simp [Frames.lookup, tables]
    · simp [Frames.lookup, tables, h, Ne.symm h, ih]

def Env.tablesOnly (env : Env) : Env := {env with frames := .ofTables env.frames.tables}

theorem extendParam_tables (env : Env) (x : String) (slot : Addr) (direct : Bool) :
    (env.extendParam x slot direct).frames.tables =
      ({} : Attrs).insert x slot :: env.frames.tables := by
  cases direct <;> rfl

theorem bindArg_simple (ops : Ops) (p : Pos) (env : Env) (x : String) (slot : Addr) (s : Machine) :
    (bindArg ops p env (.simple x) slot).run.run s =
      pure (.ok (env.extendParam x slot s.config.directFrames), s) := by
  rfl

/-- Equal tables and fallback chains imply equal variable lookup actions,
    including redirects, dynamic scope demands and source-position handling. -/
theorem lookup_frames (ops : Ops) (p : Pos) (key : String) (left right : Env)
    (tables : left.frames.tables = right.frames.tables) (scopes : left.scopes = right.scopes) :
    lookup ops p left key = lookup ops p right key := by
  simp only [lookup, Env.lookup, Frames.lookup_tables, tables, scopes]

/-- Delaying a bound name retains its selected address after redirects.
    No allocation or forcing occurs for such an alias. -/
theorem delay_table_alias (env : Env) (p : Pos) (key : String) (s : Machine) {a : Addr}
    (ordinary : key ≠ "__curPos") (found : env.frames.tables.findSome? (·.get? key) = some a) :
    (delay env (.loc p (.var key))).run.run s = pure (.ok (Lexical.target s a), s) :=
  Lexical.delay_alias env p key s ordinary ((Frames.lookup_tables _ _).trans found)

/-- An actual variable-body application performs the same evaluation as
    entering the body with table frames throughout. There are no premises
    on the requested key, heap, redirects, dynamic scopes or step budget. -/
theorem apply_variable_tables (prim : Primitives) (depth : Nat) (p q : Pos) (x key : String)
    (env : Env) (arg : Addr) (s : Machine) (site : Pos) (label : Option String) :
    ((operations prim (depth+2)).apply p
      (.closure (.simple x) (.loc q (.var key)) env site label) arg).run.run s =
    ((operations prim (depth+1)).eval
      (env.tablesOnly.extend (({} : Attrs).insert x arg)) (.loc q (.var key))).run.run
        (Lexical.call s) := by
  rw [Lexical.apply_labeled]
  let direct := s.config.directFrames
  let left := Lexical.bind env x arg direct
  let right := env.tablesOnly.extend (({} : Attrs).insert x arg)
  have tables : left.frames.tables = right.frames.tables := by
    simp [left, Lexical.bind, extendParam_tables, right, Env.tablesOnly, Env.extend,
      Frames.tables, Frames.tables_ofTables]
  have scopes : left.scopes = right.scopes := by
    unfold left Lexical.bind
    cases direct <;> rfl
  let ops := operations prim depth
  have same : eval ops left (.loc q (.var key)) = eval ops right (.loc q (.var key)) := by
    simp only [eval, Expr.pos, Expr.unloc, lookup_frames ops q key left right tables scopes]
  cases label <;> exact congrArg (fun action : EvalM Value =>
    action.run.run (Lexical.call s)) same

end NixLean.Runtime
