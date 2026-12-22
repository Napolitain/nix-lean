import NixLean.Syntax.Token

namespace NixLean.Parser.Atom

/-- The parser needs a recursive selection callback only for lists.
    For the other symbols, carry the grammar decision to the body
    so it can skip the second string match. -/
inductive Head where
  | literal | string | group | list | attrs | recursive | legacy

/-- Only the historical `let { ... }` spelling needs lookahead. -/
@[inline] def classify (token : TokenKind) (next : Unit → TokenKind) : Option Head :=
  match token with
  | .ident _ | .integer _ | .decimal _ | .uri _ | .pathStart _ | .searchPath _ | .homePath _ => some .literal
  | .symbol "[" => some .list
  | .symbol "{" => some .attrs
  | .symbol "(" => some .group
  | .symbol "\"" | .symbol "''" => some .string
  | .symbol "rec" => some .recursive
  | .symbol "let" => if next () == .symbol "{" then some .legacy else none
  | _ => none

end NixLean.Parser.Atom
