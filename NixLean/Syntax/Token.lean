import NixLean.Syntax.AST

namespace NixLean

/-- Delimiters and reserved words use their spelling in the source.
    Fragment tokens allow interpolation to contain arbitrary Nix,
    including further strings and sets. Escapes in indented strings count
    as content even when the escaped character is whitespace. -/
inductive TokenKind where
  | symbol (spelling : String)
  | ident (name : String)
  | integer (value : Int)
  | decimal (value : Float)
  | uri (literal : String)
  | fragment (text : String)
  | escape (text : String)
  | pathStart (initial : String)
  | searchPath (key : String)
  | unsupportedPath (feature : String)
  | pathEnd
  | eof
  deriving Repr, BEq, Inhabited

def TokenKind.describe : TokenKind → String
  | .symbol s | .ident s => s!"'{s}'"
  | .integer _ => "an integer"
  | .decimal _ => "a floating-point number"
  | .uri _ => "a URL literal"
  | .fragment _ | .escape _ => "a string fragment"
  | .pathStart _ => "a path"
  | .searchPath _ => "a search path"
  | .unsupportedPath feature => feature
  | .pathEnd => "the end of a path"
  | .eof => "end of input"

structure Token where
  kind : TokenKind
  pos : Pos
  deriving Repr, Inhabited

end NixLean
