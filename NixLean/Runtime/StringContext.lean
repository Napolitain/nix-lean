import Std

namespace NixLean

/-- Nix tracks dependencies separately from the visible sequence of bytes. -/
inductive Dependency where
  | path (storePath : String)
  | allOutputs (derivation : String)
  | output (derivation name : String)
  deriving DecidableEq, Hashable, Repr, Inhabited

def Dependency.asPath : Dependency → Dependency
  | .allOutputs drv => .path drv
  | d => d

/-- Contexts are finite sets stored as lists. Their order is unobservable. -/
abbrev Context := List Dependency

namespace Context

/-- Beyond a few entries a hash table replaces pairwise comparison. -/
def linearLimit : Nat := 8

def distinct (xs : Context) : Context :=
  if xs.length ≤ linearLimit then xs.eraseDups else (Std.HashSet.ofList xs).toList

/-- Entries of the first context that the second lacks. -/
def without (small large : Context) : Context :=
  if small.length ≤ linearLimit then small.filter (fun d => !large.contains d)
  else
    let known := Std.HashSet.ofList large
    small.filter (fun d => !known.contains d)

/-- Add the entries of the shorter context to the longer one. The longer
    list is shared, so extending a large context by one entry allocates
    at most one cell. -/
def merge (a b : Context) : Context :=
  if a.isEmpty then b
  else if b.isEmpty then a
  else if a.length < b.length then without a b ++ b
  else without b a ++ a

/-- Merging few contexts keeps their storage. Many pieces are collected once. -/
def gather (xs : List Context) : Context :=
  let xs := xs.filter (!·.isEmpty)
  if xs.length ≤ 4 then xs.foldl merge [] else distinct xs.flatten

end Context

structure NixString where
  text : String
  context : Context := []
  deriving Repr, Inhabited

namespace NixString

def plain (s : String) : NixString := ⟨s, []⟩

/-- Interpret the context extensionally. Order and multiplicity are unobservable. -/
def append (a b : NixString) : NixString :=
  ⟨a.text ++ b.text, a.context.merge b.context⟩

instance : Append NixString := ⟨append⟩

def join (sep : String) (xs : Array NixString) : NixString :=
  let pieces := xs.toList
  ⟨String.intercalate sep (pieces.map (·.text)), Context.gather (pieces.map (·.context))⟩

def discardOutputs (s : NixString) : NixString :=
  { s with context := Context.distinct (s.context.map Dependency.asPath) }

def addOutputs (s : NixString) : Option NixString := do
  let [d] := s.context.eraseDups | none
  let path ← match d with
    | .allOutputs drv => some drv
    | .path key => if key.endsWith ".drv" then some key else none
    | .output .. => none
  return { s with context := [.allOutputs path] }

end NixString
end NixLean
