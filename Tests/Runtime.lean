import NixLean.Eval.Builtins
import NixLean.CLI.Files

/-! Inspect the actual interpreter state across success, failure and retry.
    The CLI normally discards a heap after an uncaught diagnostic. -/

open NixLean NixLean.Runtime

#guard CLI.nixSystem "arm64" "Darwin" == some "aarch64-darwin"
#guard CLI.nixSystem "aarch64" "Linux" == some "aarch64-linux"
#guard CLI.nixSystem "x86_64" "Linux" == some "x86_64-linux"
#guard CLI.nixSystem "unknown" "Linux" == none
#guard CLI.nixSystem "arm64" "unknown" == none

private def files : Files where
  resolve := fun _ _ => pure (.error "unexpected resolution")
  read := fun _ => pure (.error "unexpected read")
  parse := fun _ _ => .error {category := "internal", message := "unexpected parse"}

private def ops := operations builtins 32

private def require (condition : Bool) (message : String) : EvalM Unit := do
  unless condition do failAt {} "internal" message

private def expectError (a : Addr) (kind : String) (run : Ops := ops) : EvalM Unit := do
  try
    discard <| run.force {} a
    failAt {} "internal" "expected an error"
  catch e =>
    require (e.category == kind) s!"expected {kind}, got {e}"

private def expectDiagnostic (action : EvalM Value) (d : Diagnostic) : EvalM Unit := do
  try
    discard action
  catch err =>
    require (err.category == d.category && err.message == d.message && err.pos == d.pos)
      s!"expected {d}, got {err}"
    return
  failAt {} "internal" s!"expected {d}"

/-- Exercise the force boundary with nonzero counters. Both attempts
    append a cell, and the second error must be replayed at its own site. -/
private def checkDemand : IO Unit := do
  let p : Pos := ⟨"job.nix", 2, 5⟩
  let q : Pos := ⟨"caller.nix", 4, 8⟩
  let failed : Diagnostic := ⟨"throw", "stop", p⟩
  let s : Machine := {
    config := {files}
    heap := #[.expr {} (.int 9), .succeeded (.int 42), .reserved, .evaluating]
    stats := {forced := 7, hits := 10, expressions := 11}}
  let calls ← IO.mkRef (0 : Nat)
  let job : EvalM Value := do
    let n ← calls.get
    calls.set (n+1)
    let .evaluating ← getCell p 0 | failAt p "internal" "expected an active slot"
    require ((← get).stats.forced == n+8) "counter not visible to job"
    discard <| ready (.int n)
    if n == 0 then failAt p "resource" "retry"
    throw failed
  let demand := force {ops with eval := fun _ _ => job}
  let test : EvalM Unit := do
    expectDiagnostic (demand q 4) ⟨"internal", "invalid heap address 4", q⟩
    expectDiagnostic (demand q 2) ⟨"internal", "uninitialized recursive binding", q⟩
    expectDiagnostic (demand q 3) ⟨"recursion", "infinite recursion encountered", q⟩
    expectDiagnostic (demand p 0) ⟨"resource", "retry", p⟩
    let .expr _ (.int 9) ← getCell q 0 | failAt q "internal" "lost pending job"
    expectDiagnostic (demand p 0) failed
    expectDiagnostic (demand q 0) failed
    let .int 42 ← demand q 1 | failAt q "internal" "wrong cached value"
    let final ← get
    let #[.failed _, .succeeded _, .reserved, .evaluating,
        .succeeded (.int 0), .succeeded (.int 1)] := final.heap
      | failAt q "internal" "force changed another slot or dropped an allocation"
    require (final.stats.forced == 9 && final.stats.hits == 12 && final.stats.expressions == 11)
      "incorrect demand counters"
  let (result, _) ← test.run.run s
  IO.ofExcept result
  unless (← calls.get) == 2 do throw <| IO.userError "unexpected number of demand attempts"
  let hostFail : IO Value := throw <| IO.userError "nested host failure"
  let escaped ← try
    discard <| (force {ops with eval := fun _ _ => liftM hostFail} q 0).run.run s
    pure false
  catch err => pure (err.toString == "nested host failure")
  unless escaped do throw <| IO.userError "force swallowed a host IO error"

private def checkRetry : EvalM Unit := do
  let a ← alloc (.suspended (.expr {} (.int 42)))
  expectError a "resource" (operations builtins 1)
  let .expr _ (.int 42) ← getCell {} a
    | failAt {} "internal" "depth exhaustion poisoned the heap"
  for _ in [:2] do
    let .int 42 ← ops.force {} a | failAt {} "internal" "retry gave the wrong value"
  let stats := (← get).stats
  require (stats.forced == 2 && stats.hits == 1 && stats.expressions == 1)
    "expected one failed attempt, one evaluation and one ready read"

private def checkFailed (compact : Bool) : EvalM Unit := do
  let f ← ready (.prim "throw" 1 [])
  let msg ← ready (.string "just once")
  let a ← alloc (.suspended (Calls.unary compact f msg))
  let before := (← get).stats
  expectError a "throw"
  let .failed d ← getCell {} a
    | failAt {} "internal" "language exception was lost"
  require (d.message == "just once") "the wrong exception was cached"
  let middle := (← get).stats
  expectError a "throw"
  let after := (← get).stats
  require (after.forced == before.forced + 1 && after.applications == before.applications + 1 &&
    after.hits == middle.hits + 1) "replayed the suspended call on its second demand"

/-- Inspect the real suspended payloads, then force them with a small
    budget and again with enough depth. Distinct operands expose swapped
    arguments, and the closure must preserve its lexical capture and label. -/
private def checkStoredJobs : EvalM Unit := do
  let reserved ← alloc .reserved
  expectError reserved "internal"
  let .reserved ← getCell {} reserved | failAt {} "internal" "write into a reserved slot"
  let x ← ready (.int 45)
  let y ← ready (.int 3)
  let fn ← ready (.prim "sub" 2 [])
  for compact in [true, false] do
    let a ← alloc (.suspended (mappedCall compact fn x y))
    expectError a "resource" (operations builtins 1)
    match ← getCell {} a with
    | .call2 f i j => require (compact && f == fn && i == x && j == y) "lost binary call"
    | .call f [i, j] => require (!compact && f == fn && i == x && j == y) "lost general call"
    | _ => failAt {} "internal" "retry changed call representation"
    for _ in [:2] do
      let .int 42 ← ops.force {} a | failAt {} "internal" "incorrect binary application"
  let env := ({} : Env).extendParam "saved" x true
  let f ← alloc (.suspended (.namedLambda env (.lambda (.simple "ignored") (.var "saved")) "test"))
  expectError f "resource" (operations builtins 1)
  let .closure _ _ cap _ (some "test") ← ops.force {} f
    | failAt {} "internal" "lambda label changed"
  require (cap.lookup "saved" == some x) "lambda lost its environment"
  let record ← ready (.attrs (.ofList [("x", x), ("y", y)]))
  let field ← alloc (.suspended (.field record "y"))
  expectError field "resource" (operations builtins 1)
  let .int 3 ← ops.force {} field | failAt {} "internal" "wrong field"
  let unknown ← alloc (.suspended (.unavailable "fixture"))
  for _ in [:2] do expectError unknown "unsupported"
  let .failed d ← getCell {} unknown | failAt {} "internal" "missing unsupported diagnostic"
  require (d.message == "builtins.fixture is not implemented") "unsupported name changed"
  let path ← alloc (.suspended .lookupPath)
  let .list #[entry] ← ops.force {} path | failAt {} "internal" "lookup entry missing"
  let .attrs attrs _ _ ← ops.force {} entry | failAt {} "internal" "invalid lookup entry"
  let v ← ops.force {} (← requireField {} attrs "path")
  require ((← asStr {} v).text == "/fixture") "lookup path changed"

private inductive Slot where
  | num (n : Int)
  | unary (compact : Bool) (f x : Addr)
  | running
  | unexpected
  deriving BEq, Repr

private def slot : Cell → Slot
  | .call1 f x => .unary true f x
  | .call f [x] => .unary false f x
  | .evaluating => .running
  | .succeeded (.int n) => .num n
  | _ => .unexpected

private def checkCallDemand (compact : Bool) : EvalM Unit := do
  let f ← ready (.closure (.simple "x") (.var "x") {})
  let x ← ready (.int 42)
  let a ← alloc (.suspended (Calls.unary compact f x))
  expectError a "resource" (operations builtins 1)
  require (slot (← getCell {} a) == .unary compact f x) "retry lost unary call"
  for _ in [:2] do
    let .int 42 ← ops.force {} a | failAt {} "internal" "unary call retry failed"
  let next := (← get).heap.size
  let cycle ← alloc (.suspended (Calls.unary compact next x))
  expectError cycle "recursion"
  let .failed d ← getCell {} cycle | failAt {} "internal" "forgot recursion error"
  require (d.category == "recursion") "wrong unary reentry error"
  expectError cycle "recursion"

/-- Check the complete heap prefix and diagnostic position at every
    short capacity. The expected layout is independent of the allocator. -/
private def checkCallHeap (gen compact batch : Bool) (n : Nat) : IO Unit := do
  let start : Array Cell := #[.evaluating, .succeeded (.int 10), .succeeded (.int 20)]
  let args := (Array.range n).map (fun i => 1 + i % 2)
  let src : Calls.Inputs := if gen then .generated n else .mapped args
  let mut expected := start.map slot
  let mut addrs := #[]
  for i in [:n] do
    let arg := if gen then expected.size else 1 + i % 2
    if gen then expected := expected.push (.num i)
    addrs := addrs.push expected.size
    expected := expected.push (.unary compact 0 arg)
  let p : Pos := {source := "calls", line := 3, column := 8}
  for cap in [:expected.size + 2] do
    let state : Machine := {heap := start, config :=
      {files, maxCells := cap, batchCalls := batch, compactCalls := compact}}
    let (result, s) ← (Calls.defer p 0 src).run.run state
    let label := s!"gen={gen} compact={compact} batch={batch} n={n} cap={cap}"
    unless s.heap.map slot == expected.extract 0 (max start.size cap) do
      throw <| IO.userError s!"unexpected heap prefix {label}"
    if n == 0 || expected.size ≤ cap then
      let .ok (.list actual) := result | throw <| IO.userError s!"expected list {label}"
      unless actual == addrs do throw <| IO.userError s!"wrong output addresses {label}"
    else
      let .error d := result | throw <| IO.userError s!"expected exhaustion {label}"
      let atInteger := gen && (cap - start.size) % 2 == 0
      unless d.category == "resource" && d.message == "heap cell limit exceeded" &&
          d.pos == (if atInteger then {} else p) do
        throw <| IO.userError s!"wrong diagnostic {label} {d}"

private def checkString : EvalM Unit := do
  let a ← ready (.str ⟨"hello", [.path "one", .path "two"]⟩)
  let b ← ready (.str ⟨"world", [.path "two", .output "d.drv" "out"]⟩)
  let sep ← ready (.str ⟨":", [.allOutputs "d.drv"]⟩)
  let joined ← asStr {} (← concatStringsSep ops {} sep (← ready (.list #[a, b])))
  require (joined.text == "hello:world" && joined.context.length == 4)
    "lost a dependency during concatenation"
  let s ← ready (.str joined)
  let i ← ready (.int 0)
  let sub ← asStr {} (← substring ops {} i i s)
  require (sub.text.isEmpty && sub.context == joined.context) "zero-length substring lost context"
  let ctx ← getContext sub
  let data ← (ops.render {} .json [] ctx).run' {}
  require (data.text ==
    "{\"d.drv\":{\"allOutputs\":true,\"outputs\":[\"out\"]},\"one\":{\"path\":true},\"two\":{\"path\":true}}")
    s!"incorrect dependency projection {data.text}"
  let json ← (ops.render {} .toJSON [] (.list #[s])).run' {}
  require (json.context == joined.context) "JSON rendering lost context"

/-- Compare context sets with pairwise deduplication on both sides of the
    size limits, including overlaps, containment and empty operands. -/
private def checkContexts : IO Unit := do
  let entries (start n : Nat) : Context := (List.range n).map fun i =>
    let key := s!"/nix/store/{(start + i) / 3}"
    match (start + i) % 3 with
    | 0 => .path key
    | 1 => .allOutputs key
    | _ => .output key "out"
  let same (label : String) (got : Context) (all : List Dependency) : IO Unit := do
    let want := all.eraseDups
    unless got.length == want.length && want.all got.contains do
      throw <| IO.userError s!"context mismatch {label}"
  let sizes := [0, 1, 2, 7, 8, 9, 40]
  for n in sizes do
    same s!"distinct {n}" (Context.distinct (entries 0 n ++ entries 0 n)) (entries 0 n)
    for m in sizes do
      for start in [0, 1, 5, 9, 60] do
        let (a, b) := (entries 0 n, entries start m)
        same s!"merge {n} {m} {start}" (a.merge b) (a ++ b)
        same s!"gather {n} {m} {start}" (Context.gather [a, b, [], a]) (a ++ b)
        same s!"flat {n} {m} {start}" (Context.gather [a, b, a, b, entries 3 4, a]) (a ++ b ++ entries 3 4)

/-- Use only the pure parser callbacks from the host adapter. Each file
    body is synthetic and resolution stays inside this fixture. -/
private def importFiles (staged : Bool) : Files :=
  let host := CLI.hostFiles "/fixture" none staged
  { files with
    resolve := fun path _ => pure (.ok (some path))
    read := fun path => pure <| match path with
      | "/bad" => .ok "{ rollbackField = 1; rollbackField = 2; }"
      | "/invalid" => .ok "let parsedBeforeError = 1; in unknownAfterParse"
      | "/plain" => .ok "let importedName = 42; in importedName"
      | "/scoped" => .ok "fromScope"
      | _ => .error "unknown fixture"
    parseWithSymbols := host.parseWithSymbols
    parseImport? := host.parseImport? }

private def expectImportError (path kind : String) : EvalM Unit := do
  try
    discard <| fileOp ops {} "import" (← ready (.path path))
    failAt {} "internal" "expected import failure"
  catch d =>
    require (d.category == kind && d.pos.source == path) s!"unexpected import diagnostic {d}"

private def checkImports : EvalM Unit := do
  internName "priorDynamic"
  let base := (← get).symbols
  expectImportError "/bad" "duplicate"
  require ((← get).symbols == base) "a failed parse leaked partial symbols"
  expectImportError "/invalid" "undefined"
  let parsed := (base.intern "parsedBeforeError").intern "unknownAfterParse"
  require ((← get).symbols == parsed) "validation failure lost completed parse symbols"
  for _ in [:2] do
    let .int 42 ← fileOp ops {} "import" (← ready (.path "/plain"))
      | failAt {} "internal" "wrong cached import result"
  for n in [11, 12] do
    let scope ← ready (.attrs (({} : Attrs).insert "fromScope" (← ready (.int n))))
    let .int result ← fileOp ops {} "import" (← ready (.path "/scoped")) (some scope)
      | failAt {} "internal" "wrong scoped import type"
    require (result == n) "a scoped import reused the other scope"
  let s ← get
  require (s.symbols == (parsed.intern "importedName").intern "fromScope") "incorrect import IDs"
  require (s.stats.imports == 4 && s.stats.importHits == 1) "import cache or validation order changed"

private def testImportProviders : IO Unit := do
  for staged in [false, true] do
    let provider := importFiles staged
    unless provider.parseImport?.isSome == staged do throw (IO.userError "wrong import parser selected")
    let (result, _) ← checkImports.run.run {config := {files := provider}}
    IO.ofExcept result
  let custom := { importFiles false with
    parseWithSymbols := fun _ path _ => .error ⟨"provider", "custom parser", ⟨path, 4, 7⟩⟩ }
  let (result, _) ← (expectImportError "/plain" "provider").run.run {config := {files := custom}}
  IO.ofExcept result

/-- Record lifted effects across a language exception, then distinguish a
    host IO failure from that exception. Each action starts from a fresh heap. -/
private def checkEffects : IO Unit := do
  -- Calling the very same lifted action twice must consume successive inputs.
  let supply ← IO.mkRef 7
  let issue : IO Nat := do
    let n ← supply.get
    supply.set (n + 1)
    return n
  let pair : EvalM (Int × Nat) := do
    let a ← ready (.int (← issue))
    let y ← issue
    let .evaluated (.ok (.int x)) ← getCell {} a
      | failAt {} "internal" "lost first lifted result"
    return (x, y)
  let (numbers, _) ← pair.run.run {config := {files}}
  unless (← IO.ofExcept numbers) == (7, 8) && (← supply.get) == 9 do
    throw <| IO.userError "repeated lifted action reused, skipped or reordered input"
  let events ← IO.mkRef (#[] : Array String)
  let record (event : String) : IO Unit := events.modify (·.push event)
  let raise : EvalM Unit := do
    record "start"
    discard (ready (.int 3))
    failAt {} "throw" "test"
  let recover : EvalM Nat := do
    try
      raise
      record "unreachable"
      return 0
    catch err =>
      record err.category
      return (← get).heap.size
  let (result, s) ← recover.run.run {config := {files}}
  unless (← IO.ofExcept result) == 1 && s.heap.size == 1 &&
      (← events.get) == #["start", "throw"] do
    throw <| IO.userError "language exception lost state or reordered lifted effects"
  let hostFail : IO Unit := do
    record "host"
    throw <| IO.userError "lifted failure"
  let handle : EvalM Unit := do
    try
      hostFail
      record "continued"
    catch _ => record "caught"
  let escaped ← try
    discard <| handle.run.run {config := {files}}
    pure false
  catch err => pure (err.toString == "lifted failure")
  unless escaped && (← events.get) == #["start", "throw", "host"] do
    throw <| IO.userError "host failure crossed a language handler incorrectly"

/-- Two numbers share a slot. A write must not touch its neighbour, also at the
    largest number, and places past the end must read as zero. -/
def checkPacked : IO Unit := do
  let edge := Packed.limit - 1
  let samples := #[0, 1, edge, edge - 1, 1 <<< 30, 12345, edge, edge]
  let mut plain : Array Nat := #[]
  let mut packed : Packed := {}
  for i in [:101] do
    let x := samples[(i * i + i / 3) % samples.size]!
    packed := packed.push plain.size x
    plain := plain.push x
  let mut zeros := Packed.zeros plain.size
  for step in [:1000] do
    let i := step * 37 % plain.size
    let x := samples[(step * step + step / 7) % samples.size]!
    plain := plain.set! i x
    packed := packed.set i x
    zeros := zeros.set i x
    unless (packed.set 5000 edge).slots == packed.slots do
      throw <| IO.userError "write past the end changed a packed array"
    if step % 50 == 0 || step == 999 then
      for k in [:plain.size + 10] do
        unless packed.get k == plain[k]?.getD 0 do
          throw <| IO.userError s!"packed array differs at {k} after write {step}"
  unless packed.extract 0 plain.size == plain && zeros.extract 0 plain.size == plain do
    throw <| IO.userError "packed arrays lost numbers"

def main : IO Unit := do
  checkPacked
  checkDemand
  checkContexts
  checkEffects
  testImportProviders
  let (result, _) ← checkStoredJobs.run.run {config := {files, lookupPath := [("test", "/fixture")]}}
  IO.ofExcept result
  let checks : EvalM Unit := do
    checkRetry
    for compact in [true, false] do
      checkFailed compact
      checkCallDemand compact
    checkString
  let (result, _) ← checks.run.run {config := {files}}
  IO.ofExcept result
  for gen in [true, false] do
    for compact in [true, false] do
      for batch in [true, false] do
        for n in [:9] do checkCallHeap gen compact batch n
  IO.println "packed arrays, import symbol state, heap retry, unary calls, exception sharing, lifted IO and string dependency checks passed"
