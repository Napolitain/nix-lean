import NixLean.Proofs.SymbolReplay
import NixLean.Eval.Files
import NixLean.Eval.Interpreter

namespace NixLean.Runtime.SymbolReplay
open Parser

private def fixture (base : Symbols) (text : String)
    (report : String → String → Symbols → Except Diagnostic (Expr × Array String)) : Machine :=
  {config := {symbols := base, files := {
    resolve := fun _ _ => pure (.ok (some "/m"))
    read := fun _ => pure (.ok text)
    parse := fun t file => parse t file
    parseWithSymbols := parseWithSymbols
    parseImport? := some report}}
   heap := #[.succeeded (.path "/m"), .succeeded (.attrs {})]}

private def program (base : Symbols) (text : String) : Machine :=
  fixture base text (fun t file ids => Parser.parseImport t file ids)

private def after (prim : Primitives) (expr : Expr) : EvalM Value := do
  let dir := ((System.FilePath.mk "/m").parent.getD "/").toString
  let globals : Env := {frames := .table {} .empty .full, dir}
  let env := globals.extend {}
  ofExcept (validateScoped expr [])
  (operations prim 1).eval env expr

set_option maxRecDepth 8192

theorem parse_error (prim : Primitives) (base : Symbols) (d : Diagnostic) :
    let s := fixture base "bad" (fun _ _ _ => .error d)
    (fileOp (operations prim 1) {} "import" 0 (some 1)).run.run s =
      pure (.error d, {s with stats := {hits := 2}}) := by
  rfl'

theorem parse_then_validate (prim : Primitives) (base : Symbols) (expr : Expr) (added : Array String) :
    let s := fixture base "fixture" (fun _ _ _ => .ok (expr, added))
    let committed := {s with
      symbols := base.commit added
      stats := {hits := 2, imports := 1}}
    (fileOp (operations prim 1) {} "import" 0 (some 1)).run.run s =
      (after prim expr).run.run committed := by
  rfl'

/-- A recognized name followed by a trailing token fails in parseFrame.
    Even when the name is new, the importer's table stays unchanged. -/
theorem trailing_token (prim : Primitives) (base : Symbols) :
    let s := program base "t ;"
    let d : Diagnostic := ⟨"syntax", "expected end of input, found ';'", ⟨"/m", 1, 3⟩⟩
    (fileOp (operations prim 1) {} "import" 0 (some 1)).run.run s =
      pure (.error d, {s with stats := {hits := 2}}) := by
  rfl'

theorem parse_value (prim : Primitives) (base : Symbols) :
    let s := program base "42"
    (fileOp (operations prim 1) {} "import" 0 (some 1)).run.run s =
      pure (.ok (.int 42), {s with stats := {hits := 2, imports := 1, expressions := 1}}) := by
  rfl'

private def variableExpr := Expr.loc {source := "/m"} (.var "t")

theorem reports (base : Symbols) :
    Parser.parseImport "t" "/m" base = .ok (variableExpr,
      (["t"].foldl SymbolView.intern {inherited := some base}).added) ∧
    parseWithSymbols "t" "/m" base = .ok (variableExpr,
      ["t"].foldl Symbols.intern base) := by
  constructor <;> rfl'

private def unbound : Diagnostic := ⟨"undefined", "undefined variable 't'", variableExpr.pos⟩

private theorem invalid : validateScoped variableExpr [] = .error unbound := by
  have fresh : globals.contains "t" = false := by
    rw [globals, Std.HashSet.contains_ofList]
    rfl'
  change (do
    unless false || globals.contains "t" do
      throw ⟨"undefined", s!"undefined variable '{"t"}'", variableExpr.pos⟩ : Except Diagnostic Unit) = _
  rw [fresh]
  rfl'

/-- The actual staged parser succeeds. Subsequent static validation fails,
    and the table retains precisely the change from direct parsing. -/
theorem scoped_variable (prim : Primitives) (base : Symbols) :
    let s := program base "t"
    let committed := {s with
      symbols := ["t"].foldl Symbols.intern base
      stats := {hits := 2, imports := 1}}
    (fileOp (operations prim 1) {} "import" 0 (some 1)).run.run s =
      pure (.error unbound, committed) := by
  intro s committed
  refine Eq.trans (b := (after prim variableExpr).run.run committed) ?_ ?_
  · unfold committed
    rw [← SymbolView.commit_exact]
    rfl'
  · rw [after, invalid]
    rfl'

#print axioms SymbolView.commit_exact
#print axioms staged_then
#print axioms parse_error
#print axioms parse_then_validate
#print axioms trailing_token
#print axioms parse_value
#print axioms reports
#print axioms scoped_variable

end NixLean.Runtime.SymbolReplay
