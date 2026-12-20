import Std

namespace NixLean

/-- Nix tracks dependencies separately from the visible sequence of bytes. -/
inductive Dependency where
  | path (storePath : String)
  | allOutputs (derivation : String)
  | output (derivation name : String)
  deriving DecidableEq, Repr, Inhabited

def Dependency.asPath : Dependency → Dependency
  | .allOutputs drv => .path drv
  | d => d

structure NixString where
  text : String
  context : List Dependency := []
  deriving Repr, Inhabited

namespace NixString

def plain (s : String) : NixString := ⟨s, []⟩

/-- Interpret the context extensionally. Order and multiplicity are unobservable. -/
def append (a b : NixString) : NixString :=
  ⟨a.text ++ b.text, if b.context.isEmpty then a.context else (a.context ++ b.context).eraseDups⟩

instance : Append NixString := ⟨append⟩

def join (sep : String) (xs : Array NixString) : NixString :=
  let pieces := xs.toList
  ⟨String.intercalate sep (pieces.map (·.text)), (pieces.flatMap (·.context)).eraseDups⟩

def discardOutputs (s : NixString) : NixString :=
  { s with context := (s.context.map Dependency.asPath).eraseDups }

def addOutputs (s : NixString) : Option NixString := do
  let [d] := s.context.eraseDups | none
  let path ← match d with
    | .allOutputs drv => some drv
    | .path key => if key.endsWith ".drv" then some key else none
    | .output .. => none
  return { s with context := [.allOutputs path] }

end NixString
end NixLean
