import NixLean.Syntax.Atom

namespace NixLean.Parser.Atom

/-- Original application lookahead. An invalid atom must fail at its
    opening token without consuming it. -/
def starts (token next : TokenKind) : Bool :=
  match token with
  | .ident _ | .integer _ | .decimal _ | .uri _ | .pathStart _ | .searchPath _ | .homePath _
  | .symbol "(" | .symbol "[" | .symbol "{" | .symbol "rec"
  | .symbol "\"" | .symbol "''" => true
  | .symbol "let" => next == .symbol "{"
  | _ => false

/-- The original parser tests the guard first and then dispatches. -/
def guarded (token next : TokenKind) : Option Head :=
  if starts token next then
    match token with
    | .symbol "\"" | .symbol "''" => some .string
    | .symbol "(" => some .group
    | .symbol "[" => some .list
    | .symbol "{" => some .attrs
    | .symbol "rec" | .symbol "let" => if token == .symbol "let" then some .legacy else some .recursive
    | _ => some .literal
  else none

theorem classify_eq (token : TokenKind) (next : Unit → TokenKind) :
    classify token next = guarded token (next ()) := by
  cases token <;> try rfl
  rename_i name
  unfold classify guarded starts
  split <;> simp_all <;> try rfl

theorem starts_eq (token : TokenKind) (next : Unit → TokenKind) :
    (classify token next).isSome = starts token (next ()) := by
  rw [classify_eq]
  unfold guarded
  cases h : starts token (next ())
  · rfl
  · simp only [↓reduceIte]
    split <;> try rfl
    all_goals split <;> rfl

end NixLean.Parser.Atom
