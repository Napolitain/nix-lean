import NixLean.Runtime.Types
import NixLean.Source.Path

/-! The pinned Nix expression library is an immutable filesystem independent
    of the host. See vendor/nix/README.md for origin and licence. -/
namespace NixLean.Runtime.CorePackage

def fetchurl := "\n" ++ include_str "../../vendor/nix/fetchurl.nix"

def entry := "/fetchurl.nix"

def kind (path : String) : Option String :=
  if path == entry then some "regular" else if path == "/" then some "directory" else none

private def contents (path : String) : Except String String :=
  if path == entry then .ok fetchurl else .error s!"missing core package file: <nix{path}>"

private def node (path : String) (_remaining : Nat) : IO (Except String Source.Node) :=
  return (contents path).map fun text => .regular text.toUTF8 false

/-- All access, including imports and hashing, stays inside this namespace.
    The parser is the only capability inherited from the host. -/
def files (parser : Files) : Files where
  parse := parser.parse
  parseWithSymbols := parser.parseWithSymbols
  resolve := fun path _ => pure (.ok (if (kind path).isSome then some path else none))
  fileType := fun path => pure (.ok (kind path))
  read := fun path => pure (contents path)
  readBytes := fun path => pure ((contents path).map String.toUTF8)
  readDir := fun path => pure (if path == "/" then .ok #[("fetchurl.nix", "regular")]
    else .error "not a core package directory")
  sourceReader := Source.Reader.direct node

def cacheKey (core : Bool) (name : String) : String := if core then "nix:" ++ name else name

end NixLean.Runtime.CorePackage
