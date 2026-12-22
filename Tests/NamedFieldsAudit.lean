import NixLean.Proofs.NamedFields
import NixLean.Eval.Interpreter

namespace NixLean.Runtime.NamedFields

#print axioms missing_iff
#print axioms first_wins
#print axioms cannot_repair
#print axioms listToAttrs_staged
#print axioms listToAttrs_view

namespace Examples
set_option maxRecDepth 8192

private def pairs (n v : Addr) : Attrs := .ofList [("name", n), ("value", v)]
private def location (site : Pos) : Positions := ({} : Positions).insert "value" site

/-- Probing either value address would raise a recursion error. -/
private def input (files : Files) (left right : Attrs) (xs ys : Positions) (later : Cell) : Machine :=
  { config := {files}
    heap := #[.succeeded (.list #[1, 2]), .succeeded (.attrs left xs), .succeeded (.attrs right ys),
      .succeeded (.string "k"), later, .evaluating, .evaluating] }

private def twice (s : Machine) : Machine :=
  {s with symbols := (s.symbols.intern "k").intern "k", stats := {hits := 5}}

private def winner (site : Positions) := Value.attrs (({} : Attrs).insert "k" 5) site 2

theorem winning_site (prim : Primitives) (files : Files) (p x y : Pos) :
    let s := input files (pairs 3 5) (pairs 4 6) (location x) (location y) (.succeeded (.string "k"))
    (listToAttrs (operations prim 1) p 0).run.run s =
      pure (.ok (winner (({} : Positions).insert "k" x)), {twice s with nextAttrs := 3}) := by
  rfl'

theorem no_borrowed_site (prim : Primitives) (files : Files) (p y : Pos) :
    let s := input files (pairs 3 5) (pairs 4 6) {} (location y) (.succeeded (.string "k"))
    (listToAttrs (operations prim 1) p 0).run.run s =
      pure (.ok (winner {}), {twice s with nextAttrs := 3}) := by
  rfl'

theorem duplicate_without_value (prim : Primitives) (files : Files) (p : Pos) :
    let s := input files (pairs 3 5) (.ofList [("name", 4)]) {} {} (.succeeded (.string "k"))
    (listToAttrs (operations prim 1) p 0).run.run s =
      pure (.ok (winner {}), {twice s with nextAttrs := 3}) := by
  rfl'

theorem first_without_value (prim : Primitives) (files : Files) (p : Pos) :
    let s := input files (.ofList [("name", 3)]) (pairs 4 6) {} {} (.succeeded (.string "k"))
    (listToAttrs (operations prim 1) p 0).run.run s =
      pure (.error ⟨"missing", "attribute 'value' missing", p⟩, twice s) := by
  rfl'

theorem late_failure (prim : Primitives) (files : Files) (p q : Pos) :
    let s := input files (.ofList [("name", 3)]) (pairs 4 6) {} (.ofList [("name", q)]) .evaluating
    (listToAttrs (operations prim 1) p 0).run.run s =
      pure (.error ⟨"recursion", "infinite recursion encountered", q⟩,
        {s with symbols := s.symbols.intern "k", stats := {hits := 4}}) := by
  rfl'

#print axioms winning_site
#print axioms no_borrowed_site
#print axioms duplicate_without_value
#print axioms first_without_value
#print axioms late_failure

end Examples
end NixLean.Runtime.NamedFields
