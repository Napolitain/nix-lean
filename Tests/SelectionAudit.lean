import NixLean.Proofs.Selection

namespace NixLean.Selection
open NixLean.Runtime NixLean.Interpreter

#print axioms named
#print axioms eval_path
#print axioms present
#print axioms missing
#print axioms intermediate_error
#print axioms update_lookup
#print axioms merge_error
#print axioms merge
#print axioms site_override
#print axioms merged_selection
#print axioms cached_path

namespace Examples
set_option maxRecDepth 8192

private def fieldMap (key : String) (addr : Addr) := ({} : Attrs).insert key addr
private def env : Env := {frames := .table (fieldMap "s" 0) .empty .full}
private def base : Expr := .loc {} (.var "s")
private def root : Value := .attrs (fieldMap "a" 1) {} 2
private def child : Value := .attrs (fieldMap "b" 2) {} 3
private def store (files : Files) (terminal : Cell) : Machine :=
  {config := {files}, nextAttrs := 4, heap := #[
    .evaluated (.ok root), .evaluated (.ok child), terminal]}

private theorem base_ready (prim : Primitives) (files : Files) (terminal : Cell) :
    let s := store files terminal
    ((operations prim 2).eval env base).run.run (advance s 1) =
      pure (.ok root, (advance s 2).hit) := by rfl'

private theorem nested (files : Files) (terminal : Cell) :
    Path (store files terminal).heap root "a" ["b"] 2 :=
  .next (a := 1) (v := child) rfl rfl (.last rfl)

/-- The existence result holds even for a suspended, evaluating or failed leaf. -/
theorem test_ignores_leaf (prim : Primitives) (files : Files) (terminal : Cell) :
    let s := store files terminal
    ∃ e, parse "s ? a.b" = .ok e ∧
      ((operations prim 3).eval env e).run.run s =
        pure (.ok (.bool true), {s with stats := {expressions := 2, hits := 2}}) := by
  refine ⟨.loc {column := 3} (.hasAttr base [.named "a", .named "b"]), by rfl', ?_⟩
  exact cached_path prim 1 {column := 3} env base "a" ["b"] none true
    (base_ready prim files terminal) (nested files terminal)

/-- A present leaf error bypasses `or`. -/
theorem leaf_error (prim : Primitives) (files : Files) (d : Diagnostic) :
    let s := store files (.evaluated (.error d))
    ∃ e, parse "s.a.b or 42" = .ok e ∧
      ((operations prim 3).eval env e).run.run s =
        pure (.error d, {s with stats := {expressions := 2, hits := 3}}) := by
  let alt : Expr := .loc {column := 10} (.int 42)
  refine ⟨.loc {} (.select base [.named "a", .named "b"] (some alt)), by rfl', ?_⟩
  exact (cached_path prim 1 {} env base "a" ["b"] (some alt) false
    (base_ready prim files (.evaluated (.error d))) (nested files _)).trans
    (force_cached (operations prim 1) {} 2
      (hits (advance (store files (.evaluated (.error d))) 2).hit 1) (.error d) rfl)

/-- The same error is demanded by an existence test one level deeper. -/
theorem prefix_error (prim : Primitives) (files : Files) (d : Diagnostic) :
    let s := store files (.evaluated (.error d))
    ∃ e, parse "s ? a.b.c" = .ok e ∧
      ((operations prim 3).eval env e).run.run s =
        pure (.error d, {s with stats := {expressions := 2, hits := 3}}) := by
  refine ⟨.loc {column := 3} (.hasAttr base [.named "a", .named "b", .named "c"]), by rfl', ?_⟩
  rfl'

theorem missing_default (prim : Primitives) (files : Files) (terminal : Cell) :
    let s := store files terminal
    ∃ e, parse "s.x or 42" = .ok e ∧
      ((operations prim 3).eval env e).run.run s =
        pure (.ok (.int 42), {s with stats := {expressions := 3, hits := 1}}) := by
  let alt : Expr := .loc {column := 8} (.int 42)
  refine ⟨.loc {} (.select base [.named "x"] (some alt)), by rfl', ?_⟩
  exact (missing (operations prim 2) {} env base "x" [] (some alt) false
    (base_ready prim files terminal) rfl).trans (by rfl')

private def atCol (col : Nat) (e : Expr) := Expr.loc {column := col} e
private def left := atCol 2 (.var "l")
private def right := atCol 7 (.var "r")
private def alt := atCol 15 (.int 99)
private def operands : Env := {frames := .table (fieldMap "l" 0) (.table (fieldMap "r" 1) .empty .full) .full}
private def start (files : Files) (hidden : Cell) : Machine :=
  {config := {files}, heap := #[
    .evaluated (.ok (.attrs (fieldMap "a" 2) {} 2)),
    .evaluated (.ok (.attrs (fieldMap "a" 3) {} 3)),
    hidden, .evaluated (.ok (.int 42))], nextAttrs := 4}

/-- Both operands contain the key. The right field wins even with an
    arbitrary hidden cell on the left. -/
theorem merge_shadow (prim : Primitives) (files : Files) (hidden : Cell) :
    let s := start files hidden
    ∃ e, parse "(l // r).a or 99" = .ok e ∧
      ((operations prim 4).eval operands e).run.run s =
        pure (.ok (.int 42), {s with nextAttrs := 5, stats := {expressions := 4, hits := 3}}) := by
  let s := start files hidden
  refine ⟨.loc {} (.select (atCol 4 (.binary .update left right)) [.named "a"] (some alt)),
    by rfl', ?_⟩
  have r : ((operations prim 2).eval operands right).run.run (advance (advance s 1) 1) =
      pure (.ok (.attrs (fieldMap "a" 3) {} 3), (advance s 3).hit) := by rfl'
  have l : ((operations prim 2).eval operands left).run.run (advance s 3).hit =
      pure (.ok (.attrs (fieldMap "a" 2) {} 2), (advance s 4).hit.hit) := by rfl'
  exact (merged_selection prim 2 {} {column := 4} operands left right "a" [] (some alt) false
    (s := advance s 1) (show 1 < 2000000 by decide) r l).trans (by rfl')

#print axioms base_ready
#print axioms nested
#print axioms test_ignores_leaf
#print axioms leaf_error
#print axioms prefix_error
#print axioms missing_default
#print axioms merge_shadow

end Examples
end NixLean.Selection
