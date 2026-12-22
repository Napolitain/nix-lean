import NixLean.Proofs.Frames

namespace NixLean.Runtime

#print axioms Frames.tables_ofTables
#print axioms Frames.lookup_tables
#print axioms NameMask.excludes_sound
#print axioms Frames.lookup_eq_fast
#print axioms extendParam_tables
#print axioms bindArg_simple
#print axioms lookup_frames
#print axioms delay_table_alias
#print axioms apply_variable_tables

namespace FrameExamples

theorem direct_shape (files : Files) (ops : Ops) (env : Env) (x : String) (slot : Addr) :
    let s : Machine := { config := { files, directFrames := true } }
    (bindArg ops {} env (.simple x) slot).run.run s =
      pure (.ok { env with frames := .param x slot env.frames }, s) := by
  rfl

theorem table_shape (files : Files) (ops : Ops) (env : Env) (x : String) (slot : Addr) :
    let s : Machine := { config := { files, directFrames := false } }
    (bindArg ops {} env (.simple x) slot).run.run s =
      pure (.ok (env.extend (({} : Attrs).insert x slot)), s) := by
  rfl

private def mixed : Env :=
  { frames := .param "z" 0 (.table (.ofList [("x", 1), ("a", 2)]) (.param "x" 2 .empty) .full)
    scopes := [1] }

theorem shared_alias (s : Machine) (p : Pos) :
    (delay mixed (.loc p (.var "x"))).run.run s = pure (.ok (Lexical.target s 1), s) := by
  apply delay_table_alias mixed p "x" s (by decide)
  rfl'

set_option maxRecDepth 8192

/-- A new parameter shadows the captured table and the active with-scope.
    Reading it reenters the running slot at the variable's own position. -/
theorem parameter_reentry (prim : Primitives) (files : Files) (direct : Bool) (q : Pos) :
    let s : Machine := {
      config := {files, directFrames := direct}
      heap := #[.evaluating, .evaluated (.ok (.attrs (.ofList [("x", 2)]))),
        .evaluated (.ok (.int 7))] }
    let fn := Value.closure (.simple "x") (.loc q (.var "x")) mixed
    ((operations prim 3).apply {} fn 0).run.run s =
      pure (.error ⟨"recursion", "infinite recursion encountered", q⟩,
        {s with stats := {applications := 1, expressions := 1}}) := by
  dsimp only
  rw [apply_variable_tables]
  rfl'

/-- A miss in all static frames reaches the dynamic scope. The busy
    argument is never demanded. Only the scope and its field are read. -/
theorem with_fallback (prim : Primitives) (files : Files) (direct : Bool) :
    let s : Machine := {
      config := {files, directFrames := direct}
      heap := #[.evaluating, .evaluated (.ok (.attrs (.ofList [("y", 2)]))),
        .evaluated (.ok (.int 42))] }
    let fn := Value.closure (.simple "x") (.loc {} (.var "y")) mixed {} (some "labeled")
    ((operations prim 3).apply {} fn 0).run.run s =
      pure (.ok (.int 42), {s with stats := {applications := 1, expressions := 1, hits := 2}}) := by
  dsimp only
  rw [apply_variable_tables]
  rfl'

#print axioms direct_shape
#print axioms table_shape
#print axioms shared_alias
#print axioms parameter_reentry
#print axioms with_fallback

end FrameExamples
end NixLean.Runtime
