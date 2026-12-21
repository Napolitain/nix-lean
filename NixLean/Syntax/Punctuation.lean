import NixLean.Syntax.Scan

namespace NixLean.Lexer.Scan

inductive Punctuation where
  | unknown
  | pipe
  | token (width : Nat) (kind : TokenKind)

@[inline] def fromSingle (one : Char → Option String) (c : Char) : Punctuation :=
  match one c with
  | some text => .token 1 (.symbol text)
  | none => .unknown

/-- Original longest-match dispatch, including rejected experimental operators. -/
@[inline] def fromPair (one : Char → Option String) (c : Char) (word : String) : Punctuation :=
  if word == "<|" || word == "|>" then .pipe
  else if ["==", "!=", "<=", ">=", "&&", "||", "->", "//", "++"].contains word then
    .token 2 (.symbol word)
  else fromSingle one c

def candidate (c : Char) := "=!<>&|-+/".toList.contains c

@[inline] def original (get : Read) (one : Char → Option String) (s : String) (i : Nat) : Punctuation :=
  let c := get s i
  if candidate c then
    let d := get s (i+c.utf8Size)
    fromPair one c (String.Pos.Raw.extract s ⟨i⟩ ⟨i+1+d.utf8Size⟩)
  else fromSingle one c

/-- Write out the closed tokens so native code can share the entire
    constructor. Passing an allocator to a generic table still creates
    a fresh token object on every lookup in the pinned compiler. -/
def oneToken : Char → Punctuation
  | '(' => .token 1 (.symbol "(")
  | ')' => .token 1 (.symbol ")")
  | '[' => .token 1 (.symbol "[")
  | ']' => .token 1 (.symbol "]")
  | ';' => .token 1 (.symbol ";")
  | ':' => .token 1 (.symbol ":")
  | '.' => .token 1 (.symbol ".")
  | '=' => .token 1 (.symbol "=")
  | ',' => .token 1 (.symbol ",")
  | '?' => .token 1 (.symbol "?")
  | '@' => .token 1 (.symbol "@")
  | '+' => .token 1 (.symbol "+")
  | '-' => .token 1 (.symbol "-")
  | '*' => .token 1 (.symbol "*")
  | '/' => .token 1 (.symbol "/")
  | '<' => .token 1 (.symbol "<")
  | '>' => .token 1 (.symbol ">")
  | '!' => .token 1 (.symbol "!")
  | _ => .unknown

/-- The caller has already considered paths, URIs, comments, decimal
    points and ellipses. Two characters now determine the longest token. -/
def pair : Char → Char → Punctuation
  | '=', '=' => .token 2 (.symbol "==")
  | '!', '=' => .token 2 (.symbol "!=")
  | '<', '=' => .token 2 (.symbol "<=")
  | '>', '=' => .token 2 (.symbol ">=")
  | '&', '&' => .token 2 (.symbol "&&")
  | '|', '|' => .token 2 (.symbol "||")
  | '-', '>' => .token 2 (.symbol "->")
  | '/', '/' => .token 2 (.symbol "//")
  | '+', '+' => .token 2 (.symbol "++")
  | '<', '|' | '|', '>' => .pipe
  | c, _ => oneToken c

@[inline] def pairStart (c : Char) :=
  c == '=' || c == '!' || c == '<' || c == '>' || c == '&' || c == '|' ||
    c == '-' || c == '+' || c == '/'

@[inline] def dispatch (get : Read) (s : String) (i : Nat) : Punctuation :=
  let c := get s i
  if pairStart c then pair c (get s (i+1)) else oneToken c

end NixLean.Lexer.Scan
