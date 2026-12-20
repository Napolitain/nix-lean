import Std

namespace NixLean

/-- Nix tracks dependencies separately from the visible sequence of bytes. -/
inductive Dependency where
  | path (storePath : String)
  | allOutputs (derivation : String)
  | output (derivation name : String)
  deriving DecidableEq, Repr, Inhabited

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

end NixString
end NixLean
