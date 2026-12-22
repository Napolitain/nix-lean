import Lean.Data.Json
import NixLean.CLI.Files
import NixLean.Eval.Builtins

/-! Inspect a completed interpreter heap in a separate process. Counting runs
    after the observation and is never part of the timed executable. -/

open NixLean NixLean.Runtime

/-!
Post-observation inventory of addresses in the interpreter array. No
operation here forces a cell, runs a callback or alters the machine.
-/
namespace NixLean.Runtime.HeapEdges

/-- A nonzero byte means that the address has been scheduled exactly once.
    The pending stack contains scheduled addresses still to be visited. -/
private structure Walk where
  marks : ByteArray
  pending : Array Addr := #[]
  size : Nat := 0
  invalid : Option Addr := none

private def start (size : Nat) : Walk := Id.run do
  let mut marks := ByteArray.emptyWithCapacity size
  for _ in [:size] do marks := marks.push 0
  return {marks}

@[inline] private def Walk.discover (s : Walk) (a : Addr) : Walk :=
  if h : a < s.marks.size then
    if s.marks[a] == 0 then
      {s with marks := s.marks.set a 1, pending := s.pending.push a, size := s.size + 1}
    else s
  else {s with invalid := some a}

private def Walk.fields (s : Walk) (m : Attrs) : Walk :=
  m.foldl (fun w _ a => w.discover a) s

private def frames : Frames → Walk → Walk
  | .empty, s => s
  | .param _ a parent, s => frames parent (s.discover a)
  | .table m parent _, s => frames parent (s.fields m)

/-- Keep every captured binding, including shadowed and unused names.
    Dynamic scopes and static frames both hold addresses. -/
private def Walk.capture (s : Walk) (env : Env) : Walk :=
  env.scopes.foldl Walk.discover (frames env.frames s)

private def Walk.value (s : Walk) : Value → Walk
  | .attrs m _ _ => s.fields m
  | .list xs => xs.foldl Walk.discover s
  | .closure _ _ env _ _ => s.capture env
  | .prim _ _ args => args.foldl Walk.discover s
  | .int _ | .float _ | .bool _ | .null | .str _ | .path _ | .corePath _ => s

private def Walk.cell (s : Walk) : Cell → Walk
  | .succeeded v => s.value v
  | .expr env _ | .namedLambda env _ _ => s.capture env
  | .call f args => args.foldl Walk.discover (s.discover f)
  | .call1 f x => (s.discover f).discover x
  | .call2 f x y => ((s.discover f).discover x).discover y
  | .field a _ => s.discover a
  | .reserved | .evaluating | .failed _ | .lookupPath | .unavailable _ => s

/-- A slot contributes its normal edges and, if present, its redirect.
    Each iteration pops one previously unseen address. A nonempty worklist
    after the array bound would violate the discovery invariant. -/
private def drain (m : Machine) (initial : Walk) : Except String Walk := Id.run do
  let mut s := initial
  for _ in [:m.heap.size] do
    let some a := s.pending.back? | break
    s := {s with pending := s.pending.pop}
    let some cell := m.heap[a]? | return .error s!"invalid pending heap address {a}"
    if let some target := m.redirects[a]? then s := s.discover target
    s := s.cell cell
  if let some a := s.invalid then return .error s!"invalid reachable heap address {a}"
  unless s.pending.isEmpty do return .error "address traversal did not finish"
  return .ok s

/-- Cumulative sizes use a fixed order of additional roots. Repeated
    references never count the same slot twice within or across stages. -/
structure Snapshot where
  marks : ByteArray
  fromValue : Nat
  withGlobals : Nat
  withImports : Nat
  withRedirects : Nat

def trace (m : Machine) (v : Value) : Except String Snapshot := do
  let s ← drain m ((start m.heap.size).value v)
  let fromValue := s.size
  let s ← drain m (s.fields m.globals)
  let withGlobals := s.size
  let s ← drain m (m.imported.fold (fun w _ a => w.discover a) s)
  let withImports := s.size
  let s ← drain m (m.redirects.fold (fun w a b => (w.discover a).discover b) s)
  return ⟨s.marks, fromValue, withGlobals, withImports, s.size⟩

/-- Blocks are aligned groups of logical array indices, with a possibly
    short final block. These sizes do not describe the native allocator. -/
def blockWidth := 64

structure Layout where
  runs : Nat := 0
  occupiedBlocks : Nat := 0
  blocks : Nat := 0
  outside : Nat := 0
  deriving BEq, Repr

/-- Scan slots in allocation order. The caller can classify disconnected
    cells without building another array of addresses. -/
def Snapshot.scan (s : Snapshot) (heap : Array Cell) (init : α)
    (step : α → Cell → α) : Except String (Layout × α) := Id.run do
  unless heap.size == s.marks.size do return .error "heap size changed during inventory"
  let mut counts := init
  let mut layout : Layout := {}
  let mut previous := false
  let mut occupied := false
  for h : i in [:heap.size] do
    if i % blockWidth == 0 then
      occupied := false
      layout := {layout with blocks := layout.blocks + 1}
    let some byte := s.marks[i]? | return .error "inventory is missing a mark"
    let marked := byte != 0
    if marked then
      if !previous then layout := {layout with runs := layout.runs + 1}
      if !occupied then
        occupied := true
        layout := {layout with occupiedBlocks := layout.occupiedBlocks + 1}
    else
      layout := {layout with outside := layout.outside + 1}
      counts := step counts heap[i]
    previous := marked
  unless layout.outside + s.withRedirects == heap.size do
    return .error "inconsistent traversal count"
  return .ok (layout, counts)

end NixLean.Runtime.HeapEdges

/-! Whole-heap and disconnected-cell inventories share the same tag vocabulary. -/
private structure Census where
  cells : Std.TreeMap String Nat := {}
  captures : Nat := 0
  frames : Nat := 0
  frameFields : Nat := 0
  withScopes : Nat := 0
  sites : Nat := 0
  fields : Nat := 0
  listEntries : Nat := 0
  sourceNames : Std.HashSet String := {}

private def frameCounts : Frames → Nat → Nat → Nat × Nat
  | .empty, n, fields => (n, fields)
  | .table m outer _, n, fields => frameCounts outer (n+1) (fields+m.size)
  | .param _ _ outer, n, fields => frameCounts outer (n+1) (fields+1)

private def Census.capture (c : Census) (env : Env) (e : Expr) : Census :=
  let (frames, fields) := frameCounts env.frames c.frames c.frameFields
  { c with
    captures := c.captures + 1
    frames := frames
    frameFields := fields
    withScopes := c.withScopes + env.scopes.length
    sourceNames := c.sourceNames.insert e.pos.source }

private def Census.inc (c : Census) (tag : String) : Census :=
  { c with cells := c.cells.insert tag (c.cells.getD tag 0 + 1) }

private def count (calls : Bool) (c : Census) : Cell → Census
  | .reserved => c.inc "reserved"
  | .evaluating => c.inc "evaluating"
  | .call1 .. => c.inc (if calls then "packed1" else "call1")
  | .call2 .. => c.inc "packed2"
  | .call _ args => c.inc s!"call{args.length}"
  | .field .. => c.inc "field"
  | .lookupPath => c.inc "lookupPath"
  | .unavailable .. => c.inc "unavailable"
  | .expr env term => (c.capture env term).inc "expr"
  | .namedLambda env term _ => (c.capture env term).inc "namedLambda"
  | .failed _ => c.inc "failed"
  | .succeeded v =>
    let c := c.inc ("value." ++ v.kind)
    match v with
    | .closure _ body env .. => c.capture env body
    | .attrs m positions _ =>
      { c with fields := c.fields + m.size, sites := c.sites + positions.size }
    | .list xs => { c with listEntries := c.listEntries + xs.size }
    | _ => c

private def counters (c : Census) : Lean.Json :=
  Lean.Json.mkObj (c.cells.toList.map fun (k, n) => (k, Lean.toJson n))

private def reachability (s : Machine) (v : Value) : Except String Lean.Json := do
  let snapshot ← HeapEdges.trace s v
  let (layout, outside) ← snapshot.scan s.heap {} (count true)
  return Lean.Json.mkObj [
    ("fromValue", Lean.toJson snapshot.fromValue), ("withGlobals", Lean.toJson snapshot.withGlobals),
    ("withImports", Lean.toJson snapshot.withImports),
    ("withRedirects", Lean.toJson snapshot.withRedirects),
    ("runs", Lean.toJson layout.runs), ("blockWidth", Lean.toJson HeapEdges.blockWidth),
    ("occupiedBlocks", Lean.toJson layout.occupiedBlocks), ("blocks", Lean.toJson layout.blocks),
    ("outside", Lean.toJson layout.outside), ("outsideCells", counters outside)]

private inductive Mode where
  | legacy | json | whnf
  deriving BEq

private def observe (calls : Bool) (mode : Mode) (ops : Ops) (p : Pos) (v : Value) : EvalM String := do
  let result ← if mode == .whnf then pure ("kind", Lean.toJson v.kind)
    else do pure ("result", Lean.toJson (← renderResult .json ops p v))
  let s ← get
  let c := s.heap.foldl (count calls) {}
  let extra ← if mode == .legacy then pure [] else do
    match reachability s v with
    | .error msg => failAt p "internal" msg
    | .ok graph => pure [("reachability", graph),
        ("observation", Lean.toJson (if mode == .whnf then "whnf" else "json"))]
  return (Lean.Json.mkObj (extra ++ [
    result, ("cells", counters c), ("heap", Lean.toJson s.heap.size),
    ("imports", Lean.toJson s.stats.imports), ("importEntries", Lean.toJson s.imported.size),
    ("internedKeys", Lean.toJson s.fieldNames.size),
    ("symbols", Lean.toJson s.symbols.size), ("captures", Lean.toJson c.captures),
    ("frameRefs", Lean.toJson c.frames), ("frameFieldRefs", Lean.toJson c.frameFields),
    ("withRefs", Lean.toJson c.withScopes), ("positionEntries", Lean.toJson c.sites),
    ("attrEntries", Lean.toJson c.fields), ("listEntries", Lean.toJson c.listEntries),
    ("captureSources", Lean.toJson c.sourceNames.size)])).compress

def main (args : List String) : IO UInt32 := do
  let (reference, calls, mode, packages, text) ← match args with
    | [e] => pure (false, false, Mode.legacy, false, e)
    | ["--reference", e] => pure (true, false, Mode.legacy, false, e)
    | ["--calls", e] => pure (false, true, Mode.legacy, false, e)
    | ["--reference", "--calls", e] => pure (true, true, Mode.legacy, false, e)
    | ["--reachability", e] => pure (false, true, Mode.json, false, e)
    | ["--reachability", "--whnf", e] => pure (false, true, Mode.whnf, false, e)
    | ["--reachability", "--read-only", "--nixpkgs-compat", e] =>
      pure (false, true, Mode.json, true, e)
    | _ =>
      IO.eprintln "usage: retention [--reference] [--calls] EXPR"
      IO.eprintln "       retention --reachability [--whnf | --read-only --nixpkgs-compat] EXPR"
      return 2
  let root := (← IO.currentDir).toString
  let .ok (e, symbols) := parseWithSymbols text "<expr>" Parser.initialSymbols
    | do IO.eprintln "invalid expression"; return 2
  if let .error d := validateScoped e [] then IO.eprintln (toString d); return 1
  let sourceBytes ← IO.mkRef text.utf8ByteSize
  let base := CLI.hostFiles root
  let files := { base with read := fun path => do
    let r ← base.read path
    if let .ok part := r then sourceBytes.modify (· + part.utf8ByteSize)
    return r }
  let depth := if packages then 2048 else 1024
  let ops := if reference then operations builtins depth else sharedOperations builtins depth
  let (result, _, _) ← runWith ops
    { files, symbols, cwd := root, readOnly := packages, nixpkgsCompat := packages,
      maxCells := if packages then 5000000 else 1000000,
      maxSteps := if packages then 9000000 else 2000000,
      linearFields := !reference, compactFields := !reference,
      directFrames := !reference,
      compactCalls := !reference, batchCalls := !reference } root e (observe calls mode)
  match result with
  | .ok s =>
    IO.println s
    IO.eprintln s!"readBytes={(← sourceBytes.get)}"
    return 0
  | .error d => IO.eprintln (toString d); return 1
