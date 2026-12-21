import NixLean.Semantics.Scalar

/-!
Fresh semantics for a restricted read-only experiment. A world is one
immutable input, with path resolution and canonical objects kept separate.
No operation in the language can perform IO or consult a cache.
-/

namespace NixLean.ReadCache

inductive Profile where
  | pureEval
  | explicitInputs
  deriving DecidableEq, Repr

/-- All configuration that can distinguish executions in this model.
    The namespace and builtin revision identify the producer's contract.
    A missing identity still permits fresh evaluation. -/
structure Policy where
  profile : Profile
  cwd : String
  roots : List String
  provider : Option String
  builtinRevision : Option String
  schema : Nat := 1
  deriving DecidableEq, Repr

inductive Kind where
  | regular | directory | symlink | unknown
  deriving DecidableEq, Repr

def Kind.label : Kind → String
  | .regular => "regular"
  | .directory => "directory"
  | .symlink => "symlink"
  | .unknown => "unknown"

abbrev Listing := List (String × Kind)

/-- A failed operation is an observed outcome. Unavailable information
    cannot be treated as an observed failure or a missing file. -/
inductive Resolution where
  | missing
  | failed (message : String)
  | target (canonical : String)
  | unavailable
  deriving DecidableEq, Repr

inductive Object where
  | file (text : String)
  | directory (entries : Listing)
  | failed (message : String)
  | unavailable
  deriving DecidableEq, Repr

structure World where
  policy : Policy
  resolve : String → Resolution
  read : String → Object

inductive Observation where
  | missing
  | failed (message : String)
  | found (canonical : String) (value : Object)
  | unavailable
  deriving DecidableEq, Repr

/-- Two paths resolving to the same object necessarily see the same data. -/
def observe (w : World) (path : String) : Observation :=
  match w.resolve path with
  | .missing => .missing
  | .failed msg => .failed msg
  | .target target => .found target (w.read target)
  | .unavailable => .unavailable

inductive Location where
  | direct (path : String)
  | search (key : String)
  deriving Repr

inductive Operation where
  | readFile
  | pathExists
  | resolvedPath
  | directorySize
  | entryKind (name : String)
  deriving Repr

structure Probe where
  location : Location
  operation : Operation
  pos : Pos := {}
  deriving Repr

abbrev Bindings := List (String × Probe)

/-- Keys include the entire positioned scalar term and its input plan.
    The first binding of a name shadows later bindings. -/
structure Query where
  term : Core.Term
  bindings : Bindings
  deriving Repr

private def join (dir name : String) : String :=
  if dir.endsWith "/" then dir ++ name else dir ++ "/" ++ name

/-- Literal absolute paths, relative names in one explicit directory, and
    ordered local search roots. The resolver owns any path normalization. -/
def candidates (p : Policy) : Location → List String
  | .direct path => [if path.startsWith "/" then path else join p.cwd path]
  | .search key => p.roots.map (fun root => join root key)

/-- Only known absence permits trying a lower-priority path. -/
def resolveFirst (w : World) : List String → Observation
  | [] => .missing
  | path :: rest =>
    let value := observe w path
    if value = .missing then resolveFirst w rest else value

private def unavailable (p : Pos) : Core.Outcome :=
  .error ⟨"unsupported", "incomplete read-only snapshot", p⟩

private def absent (p : Probe) : Core.Outcome :=
  match p.operation, p.location with
  | .pathExists, _ => .ok (.bool false)
  | _, .direct path => .error ⟨"io", s!"file not found: {path}", p.pos⟩
  | _, .search key => .error ⟨"search", s!"file '{key}' was not found in the search path", p.pos⟩

def project (p : Probe) : Observation → Core.Outcome
  | .missing => absent p
  | .failed msg => .error ⟨"io", msg, p.pos⟩
  | .unavailable => unavailable p.pos
  | .found path value =>
    match p.operation, value with
    | .pathExists, _ => .ok (.bool true)
    | .resolvedPath, _ => .ok (.str path)
    | _, .failed msg => .error ⟨"io", msg, p.pos⟩
    | _, .unavailable => unavailable p.pos
    | .readFile, .file text =>
      if text.contains '\x00' then
        .error ⟨"serialization", "Nix strings cannot contain NUL bytes", p.pos⟩
      else .ok (.str text)
    | .readFile, .directory _ => .error ⟨"io", s!"is a directory: {path}", p.pos⟩
    | .directorySize, .directory entries => Core.checked p.pos entries.length
    | .entryKind name, .directory entries =>
      match entries.lookup name with
      | none => .ok .null
      | some kind => .ok (.str kind.label)
    | _, .file _ => .error ⟨"io", s!"not a directory: {path}", p.pos⟩

def probe (w : World) (p : Probe) : Core.Outcome :=
  project p (resolveFirst w (candidates w.policy p.location))

/-- The semantics makes probe results available on demand. An unavailable
    object in an unchosen branch therefore does not raise an error. -/
def environment (w : World) (bindings : Bindings) : Core.Env :=
  bindings.map fun (name, p) => (name, fun _ => probe w p)

def fresh (q : Query) (w : World) : Core.Outcome :=
  Core.eval q.term (environment w q.bindings)

end NixLean.ReadCache
