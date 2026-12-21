import Lean.Data.Json
import NixLean.CLI.Files
import NixLean.Eval.Builtins

/-! Inspect a completed interpreter heap in a separate process. Counting runs
    after the observation and is never part of the timed executable. -/

open NixLean NixLean.Runtime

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
  | .table m outer, n, fields => frameCounts outer (n+1) (fields+m.size)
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
  | .suspended w =>
    match w with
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

private def observe (calls : Bool) (ops : Ops) (p : Pos) (v : Value) : EvalM String := do
  let value ← renderResult .json ops p v
  let s ← get
  let c := s.heap.foldl (count calls) {}
  let counters := Lean.Json.mkObj (c.cells.toList.map fun (k, n) => (k, Lean.toJson n))
  return (Lean.Json.mkObj [
    ("result", Lean.toJson value), ("cells", counters), ("heap", Lean.toJson s.heap.size),
    ("imports", Lean.toJson s.stats.imports), ("importEntries", Lean.toJson s.imported.size),
    ("internedKeys", Lean.toJson s.fieldNames.size),
    ("symbols", Lean.toJson s.symbols.size), ("captures", Lean.toJson c.captures),
    ("frameRefs", Lean.toJson c.frames), ("frameFieldRefs", Lean.toJson c.frameFields),
    ("withRefs", Lean.toJson c.withScopes), ("positionEntries", Lean.toJson c.sites),
    ("attrEntries", Lean.toJson c.fields), ("listEntries", Lean.toJson c.listEntries),
    ("captureSources", Lean.toJson c.sourceNames.size)]).compress

def main (args : List String) : IO UInt32 := do
  let (reference, calls, text) ← match args with
    | [e] => pure (false, false, e)
    | ["--reference", e] => pure (true, false, e)
    | ["--calls", e] => pure (false, true, e)
    | ["--reference", "--calls", e] => pure (true, true, e)
    | _ => IO.eprintln "usage: retention [--reference] [--calls] EXPR"; return 2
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
  let ops := if reference then operations builtins 1024 else sharedOperations builtins 1024
  let (result, _, _) ← runWith ops
    { files, symbols, cwd := root, linearFields := !reference, compactFields := !reference,
      directFrames := !reference,
      compactCalls := !reference, batchCalls := !reference } root e (observe calls)
  match result with
  | .ok s =>
    IO.println s
    IO.eprintln s!"readBytes={(← sourceBytes.get)}"
    return 0
  | .error d => IO.eprintln (toString d); return 1
