import NixLean.Runtime.Types

namespace NixLean.Runtime

def requireField (p : Pos) (attrs : Attrs) (name : String) : EvalM Addr := do
  let some a := attrs.get? name | failAt p "missing" s!"attribute '{name}' missing"
  return a

/-- A direct definition labels its lambda and any directly nested curried
    parameters. A function returned by an unrelated call keeps its own site. -/
@[inline] def evalNamed (ops : Ops) (env : Env) (e : Expr) (label : Option String) : EvalM Value :=
  match label with
  | none => ops.eval env e
  | some name => do
    if let .lambda .. := e.unloc then
      match ← ops.eval env e with
      | .closure param body cap site _ => return .closure param body cap site (some name)
      | other => return other
    ops.eval env e

@[inline] def runWork (ops : Ops) (p : Pos) : Work → EvalM Value
  | .expr env term => ops.eval env term
  | .namedLambda env term name => evalNamed ops env term (some name)
  | .call fn args => do appMany ops p (← ops.force p fn) args
  | .call1 fn x => do ops.apply p (← ops.force p fn) x
  | .call2 fn x y => do appMany ops p (← ops.force p fn) [x, y]
  | .field source name => do
    let m ← asAttrs p (← ops.force p source)
    ops.force p (← requireField p m name)
  | .lookupPath => do
    let mut entries := #[]
    for (name, path) in (← get).config.lookupPath do
      let k ← ready (.string name)
      let v ← ready (.string path)
      entries := entries.push (← ready (← newAttrs (.ofList [("prefix", k), ("path", v)])))
    return .list entries
  | .unavailable name => failAt p "unsupported" s!"builtins.{name} is not implemented"

/-- Each constructor specializes the same action used in the protocol.
    The final branch cannot be reached from a successful demand. -/
def runPacked (ops : Ops) (p : Pos) : Cell → EvalM Value
  | .expr env term => runWork ops p (.expr env term)
  | .namedLambda env term name => runWork ops p (.namedLambda env term name)
  | .call f args => runWork ops p (.call f args)
  | .call1 f x => runWork ops p (.call1 f x)
  | .call2 f x y => runWork ops p (.call2 f x y)
  | .field a key => runWork ops p (.field a key)
  | .lookupPath => runWork ops p .lookupPath
  | .unavailable name => runWork ops p (.unavailable name)
  | .reserved | .evaluating | .succeeded _ | .failed _ =>
    failAt p "internal" "expected suspended work"

def Machine.hit (s : Machine) : Machine :=
  { s with stats := { s.stats with hits := s.stats.hits + 1 } }

def Machine.beginDemand (s : Machine) (a : Addr) : Machine :=
  { s with heap := Heap.write s.heap a .evaluating
           stats := { s.stats with forced := s.stats.forced + 1 } }

/-- Read the slot once and handle completed cells without rebuilding an
    Except. Pending work starts after the slot and counter change together. -/
def force (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let s ← get
  let some cell := s.heap[a]? | failAt p "internal" s!"invalid heap address {a}"
  match cell with
  | .reserved => failAt p "internal" "uninitialized recursive binding"
  | .evaluating => failAt p "recursion" "infinite recursion encountered"
  | .succeeded v => set s.hit; return v
  | .failed err => set s.hit; throw err
  | pending =>
    set (s.beginDemand a)
    try
      let v ← runPacked ops p pending
      modify fun t => { t with heap := Heap.write t.heap a (.succeeded v) }
      return v
    catch err =>
      -- Restore the suspension on resource exhaustion. Preserve any
      -- intervening allocations in the machine produced by the job.
      let final := Cell.complete (·.category == "resource") pending (.error err)
      modify fun t => { t with heap := Heap.write t.heap a final }
      throw err

def deep (ops : Ops) (p : Pos) (seen : Std.HashSet Addr) (a : Addr) :
    EvalM (Std.HashSet Addr) := do
  if seen.contains a then return seen
  let seen := seen.insert a
  match ← ops.force p a with
  | .attrs m _ _ => (← symbolOrder m).foldlM (fun acc kv => ops.deep p acc kv.2) seen
  | .list xs => xs.foldlM (ops.deep p) seen
  | _ => return seen

end NixLean.Runtime
