import NixLean.Runtime.Types

namespace NixLean.Runtime

def requireField (p : Pos) (attrs : Attrs) (name : String) : EvalM Addr := do
  let some a := attrs.get? name | failAt p "missing" s!"attribute '{name}' missing"
  return a

def runWork (ops : Ops) (p : Pos) : Work → EvalM Value
  | .expr env term => ops.eval env term
  | .call fn args => do appMany ops p (← ops.force p fn) args
  | .field source name => do
    let m ← asAttrs p (← ops.force p source)
    ops.force p (← requireField p m name)
  | .lookupPath => do
    let mut entries := #[]
    for (name, path) in (← get).config.lookupPath do
      let k ← ready (.string name)
      let v ← ready (.string path)
      entries := entries.push (← ready (.attrs (.ofList [("prefix", k), ("path", v)])))
    return .list entries
  | .unavailable name => failAt p "unsupported" s!"builtins.{name} is not implemented"

def force (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  match Heap.inspect (← getCell p a) with
  | .invalid => failAt p "internal" "uninitialized recursive binding"
  | .reentry => failAt p "recursion" "infinite recursion encountered"
  | .cached result =>
    bump fun s => { s with hits := s.hits + 1 }
    ofExcept result
  | .run work =>
    putCell a .evaluating
    bump fun s => { s with forced := s.forced + 1 }
    try
      let v ← runWork ops p work
      putCell a (Heap.complete (·.category == "resource") work (.ok v))
      return v
    catch err =>
      -- A fuel limit is a property of the run. Never memoize it as a Nix exception.
      putCell a (Heap.complete (·.category == "resource") work (.error err))
      throw err

def deep (ops : Ops) (p : Pos) (seen : Std.HashSet Addr) (a : Addr) :
    EvalM (Std.HashSet Addr) := do
  if seen.contains a then return seen
  let seen := seen.insert a
  match ← ops.force p a with
  | .attrs m _ => (← symbolOrder m).foldlM (fun acc kv => ops.deep p acc kv.2) seen
  | .list xs => xs.foldlM (ops.deep p) seen
  | _ => return seen

end NixLean.Runtime
