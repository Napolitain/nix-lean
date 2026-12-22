import NixLean.Proofs.RecursiveRelation
import NixLean.Proofs.RecursiveInterleave

namespace NixLean.Recursive
open NixLean.Runtime

#print axioms Bound.contains_of
#print axioms replace_last
#print axioms single_binder
#print axioms pair_binder
#print axioms install
#print axioms install_full
#print axioms install_history
#print axioms enter
#print axioms unused
#print axioms first_addr
#print axioms bound
#print axioms alias
#print axioms selected_addr
#print axioms selected
#print axioms work
#print axioms visit_heap
#print axioms active
#print axioms demand
#print axioms history
#print axioms other
#print axioms Protects.trans
#print axioms install_protects
#print axioms demand_protects
#print axioms settle
#print axioms schedule
#print axioms run_schedule
#print axioms term
#print axioms heads
#print axioms calls
#print axioms no_observation
#print axioms apply_self
#print axioms head_self
#print axioms finite
#print axioms unused_refines
#print axioms function_evaluates
#print axioms cycle_evaluates
#print axioms model_result
#print axioms observed_view
#print axioms refines
#print axioms Interleave.step
#print axioms Interleave.schedule
#print axioms Interleave.loaded_matches
#print axioms Interleave.installAll_correct
#print axioms Interleave.run_schedule
#print axioms Interleave.reconstruct
#print axioms Interleave.exact_run
#print axioms Interleave.short_run

namespace Examples
set_option maxRecDepth 8192

private def col (n : Nat) : Pos := {column := n}
private def varAt (n : Nat) (x : String) : Expr := .loc (col n) (.var x)
private def loop : Code := {name := "x", formal := "a", kind := .self, use := col 9}
private def paired : Code := {loop with extra := some ("y", col 16)}
private def empty (files : Files) : Machine := {config := {files}}
private def recursion : Diagnostic := ⟨"recursion", "infinite recursion encountered", col 9⟩
private def depthError (atSite : Pos) : Diagnostic :=
  ⟨"resource", "evaluation depth exceeded", atSite⟩

/-- let x = x; in 42 -/
theorem ignored (prim : Primitives) (files : Files) :
    let e := Expr.loc {} (.letIn [.assign (.named "x") (varAt 9 "x")] (.loc (col 15) (.int 42)))
    ((operations prim 2).eval {} e).run.run (empty files) =
      pure (.ok (.int 42), {empty files with
        heap := #[.suspended (loop.job {} 0)], stats := {expressions := 2}}) := by
  exact (unused prim 0 {} (col 15) {} loop (empty files) 42 (Nat.zero_lt_succ _)
    (show 2 ≤ 2000000 by decide) (by decide) rfl).1

private def old : Env := {frames := .table (({} : Attrs).insert "x" 0) .empty .full}
private def shadow (files : Files) : Machine :=
  {config := {files}, heap := #[.evaluated (.ok (.int 7)), .evaluating]}

/-- let x = x; y = x; in y. Neither an old x nor an enclosing demand
    is touched by the new self-reference. -/
theorem shadowed_reentry (prim : Primitives) (files : Files) :
    let s := shadow files
    let e := Expr.loc {} (.letIn [.assign (.named "x") (varAt 9 "x"),
      .assign (.named "y") (varAt 16 "x")] (varAt 22 "y"))
    let final := {s with heap := s.heap.push (.evaluated (.error recursion))
                         stats := {expressions := 3, forced := 1}}
    ((operations prim 5).eval old e).run.run s = pure (.error recursion, final) ∧
      Protects s final := by
  exact term prim 3 {} (col 22) old paired (shadow files) (show 2 < 1000000 by decide)
    (show 2 ≤ 2000000 by decide) (by decide) (by decide) rfl

/-- A refused demand, two resource retries, a genuine cycle and a hit.
    Both attempts that ran out of depth leave the original job available. -/
theorem retried (prim : Primitives) (files : Files) :
    let s := empty files
    let final := {s with heap := #[.evaluated (.error recursion)]
                         stats := {expressions := 2, forced := 3, hits := 1}}
    (run prim {} {} paired [0, 1, 2, 3, 1]).run.run s =
      pure (.ok [.error (depthError {}), .error (depthError (col 9)),
        .error (depthError (col 9)), .error recursion, .error recursion], final) ∧
      Protects s final := by
  exact run_schedule prim {} {} paired (empty files) [0, 1, 2, 3, 1]
    (Nat.zero_lt_succ _) (by decide) rfl

theorem no_steps (prim : Primitives) (files : Files) :
    let s : Machine := {config := {files, maxSteps := 0}}
    let failed : Result := .error ⟨"resource", "expression step limit exceeded", col 9⟩
    let final := {s with heap := #[.suspended (loop.job {} 0)], stats := {forced := 2}}
    (run prim {} {} loop [3, 3]).run.run s = pure (.ok [failed, failed], final) ∧
      Protects s final := by
  exact run_schedule prim {} {} loop {config := {files, maxSteps := 0}} [3, 3]
    (Nat.zero_lt_succ _) (by decide) rfl

theorem no_space (ops : Ops) (files : Files) :
    let s : Machine := {config := {files, maxCells := 1}, heap := #[.evaluating]}
    (bindings ops {} {} true paired.group none).run.run s =
      pure (.error ⟨"resource", "heap cell limit exceeded", {}⟩, s) := by
  exact install_full ops {} {} paired _ (Nat.le_refl _) rfl (by decide)

private def stream : Code := {loop with
  kind := .singleton, site := col 9, use := col 11, extra := some ("y", col 20)}

/-- let x = [ x ]; y = x; in y, followed by any number of list projections. -/
theorem productive_list (prim : Primitives) (files : Files) (n : Nat) :
    let s := empty files
    let e := Expr.loc {} (.letIn [
      .assign (.named "x") (.loc (col 9) (.list [varAt 11 "x"])),
      .assign (.named "y") (varAt 20 "x")] (varAt 26 "y"))
    let final := {s with heap := #[.evaluated (.ok (.list #[0]))]
                         stats := {expressions := 3, forced := 1, hits := n}}
    (inspect (operations prim 3) (col 26) 0 n ((operations prim 5).eval {} e)).run.run s =
      pure (.ok (.list #[0]), final) ∧ Protects s final := by
  have observed := finite prim 0 {} (col 26) 0 {} stream (empty files) (heads n)
    (Nat.zero_lt_succ _) (show 3 ≤ 2000000 by decide) (by decide) (by decide) (by decide) rfl
  simp only [after, Code.settled, Code.image, Interpreter.advance, empty, Nat.zero_add] at observed
  exact observed

private def fn : Code := {
  name := "f", formal := "a", kind := .constant,
  site := col 9, use := col 12, extra := some ("g", col 19)}

private def poison (files : Files) (d : Diagnostic) (n : Nat) : Machine :=
  {config := {files, maxSteps := 3 + n}, heap := #[.evaluated (.error d)]}

/-- let f = a: f; g = f; in g. Every application receives a failing
    argument. The full machine shows that this argument is never demanded. -/
theorem productive_function (prim : Primitives) (files : Files) (d : Diagnostic) (n : Nat) :
    let s := poison files d n
    let e := Expr.loc {} (.letIn [
      .assign (.named "f") (.loc (col 9) (.lambda (.simple "a") (varAt 12 "f"))),
      .assign (.named "g") (varAt 19 "f")] (varAt 25 "g"))
    let closure := fn.closure {} 1
    let final := {s with heap := s.heap.push (.evaluated (.ok closure))
                         stats := {expressions := 3 + n, forced := 1, hits := n, applications := n}}
    (inspect (operations prim 3) (col 25) 0 n ((operations prim 5).eval {} e)).run.run s =
      pure (.ok closure, final) ∧ Protects s final := by
  obtain ⟨_, _, _, _, _, observed⟩ := refines prim 0 {} (col 25) 0 {} fn (poison files d n) (.function n)
    (show 1 < 1000000 by decide) (Nat.le_refl _) (by decide) (by decide) (by decide) rfl
  simp only [after, Code.settled, Code.image, Interpreter.advance, poison, Nat.zero_add,
    fn, meaning, visits] at observed
  exact observed

/-- A same-named formal shadows the recursive binding. Dropping the
    distinct-name assumption from the function theorem would be unsound. -/
theorem formal_shadows (prim : Primitives) (files : Files) :
    let id := {fn with formal := "f"}
    let closure := id.closure {} 1
    let s : Machine := {config := {files}, heap := #[
      .evaluated (.ok (.int 13)), .evaluated (.ok closure)]}
    ((operations prim 3).apply {} closure 0).run.run s =
      pure (.ok (.int 13), {s with stats := {expressions := 1, applications := 1, hits := 1}}) := by
  rfl'

/-- The special source-position identifier bypasses frame lookup. -/
theorem reserved_name (prim : Primitives) (files : Files) :
    let env : Env := {frames := .table (({} : Attrs).insert "__curPos" 0) .empty .full}
    let s : Machine := {config := {files}, heap := #[.evaluating]}
    ((operations prim 2).eval env (varAt 1 "__curPos")).run.run s =
      pure (.ok .null, {s with stats := {expressions := 1}}) := by
  rfl'

private def three (i : Fin 3) : Interleave.Group :=
  match i.val with
  | 0 => ⟨paired, {}, by decide⟩
  | 1 => ⟨stream, {}, by decide⟩
  | _ => ⟨fn, {}, by decide⟩

private def family (files : Files) (limit : Nat) : Machine :=
  {config := {files, maxCells := limit, maxSteps := 3}, heap := #[.evaluating]}

private def outOfSteps : Diagnostic :=
  ⟨"resource", "expression step limit exceeded", col 9⟩

private def firstOrder : List (Interleave.Request 3) :=
  [(0, 2), (1, 2), (0, 3), (2, 3), (0, 1), (1, 1)]

private def secondOrder : List (Interleave.Request 3) :=
  [(0, 2), (2, 3), (1, 2), (1, 1), (0, 3), (0, 1)]

theorem same_demands : firstOrder.Perm secondOrder := by decide

/-- A list demand between an unsuccessful read and its retry. After the
    final expression step, both cached errors and cached values remain readable. -/
theorem shared_limit (prim : Primitives) (files : Files) :
    let s := family files 4
    let requests := firstOrder
    let list : Result := .ok (.list #[2])
    let final := {s with
      heap := #[.evaluating, .evaluated (.error recursion), .evaluated list, .suspended (fn.job {} 3)]
      stats := {expressions := 3, forced := 4, hits := 2}}
    (Interleave.run prim {} three requests).run.run s =
      pure (.ok [.error (depthError (col 9)), list, .error recursion, .error outOfSteps,
        .error recursion, list], final) ∧ Protects s final := by
  exact Interleave.exact_run prim {} three (family files 4) (Nat.le_refl _) rfl
    firstOrder

/-- A different order lets the closure and list finish, but prevents the
    direct cycle from completing. The first job must still be retryable. -/
theorem different_order (prim : Primitives) (files : Files) :
    let s := family files 4
    let requests := secondOrder
    let list : Result := .ok (.list #[2])
    let closure : Result := .ok (fn.closure {} 3)
    let final := {s with
      heap := #[.evaluating, .suspended (paired.job {} 1), .evaluated list, .evaluated closure]
      stats := {expressions := 3, forced := 5, hits := 1}}
    (Interleave.run prim {} three requests).run.run s =
      pure (.ok [.error (depthError (col 9)), closure, list, list, .error outOfSteps,
        .error (depthError (col 9))], final) ∧
        Protects s final := by
  exact Interleave.exact_run prim {} three (family files 4) (Nat.le_refl _) rfl
    secondOrder

theorem partial_install (prim : Primitives) (files : Files) (requests : List (Interleave.Request 3)) :
    let s := family files 3
    let final := {s with heap := #[.evaluating, .suspended (paired.job {} 1),
      .suspended (stream.job {} 2)]}
    (Interleave.run prim {} three requests).run.run s =
      pure (.error ⟨"resource", "heap cell limit exceeded", {}⟩, final) ∧ Protects s final := by
  exact Interleave.short_run prim {} three (family files 3) (Nat.lt_succ_self _) rfl rfl requests

#print axioms same_demands
#print axioms shared_limit
#print axioms different_order
#print axioms partial_install
#print axioms ignored
#print axioms shadowed_reentry
#print axioms retried
#print axioms no_steps
#print axioms no_space
#print axioms productive_list
#print axioms productive_function
#print axioms formal_shadows
#print axioms reserved_name

end Examples
end NixLean.Recursive
