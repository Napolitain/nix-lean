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

private def checkRetry : EvalM Unit := do
  let a ← alloc (.suspended (.expr {} (.int 42)))
  expectError a "resource" (operations builtins 1)
  let .suspended (.expr _ (.int 42)) ← getCell {} a
    | failAt {} "internal" "depth exhaustion poisoned the heap"
  for _ in [:2] do
    let .int 42 ← ops.force {} a | failAt {} "internal" "retry gave the wrong value"
  let stats := (← get).stats
  require (stats.forced == 2 && stats.hits == 1 && stats.expressions == 1)
    "expected one failed attempt, one evaluation and one ready read"

private def checkFailed : EvalM Unit := do
  let f ← ready (.prim "throw" 1 [])
  let msg ← ready (.string "just once")
  let a ← alloc (.suspended (.call f [msg]))
  let before := (← get).stats
  expectError a "throw"
  let .evaluated (.error d) ← getCell {} a
    | failAt {} "internal" "language exception was lost"
  require (d.message == "just once") "the wrong exception was cached"
  let middle := (← get).stats
  expectError a "throw"
  let after := (← get).stats
  require (after.forced == before.forced + 1 && after.applications == before.applications + 1 &&
    after.hits == middle.hits + 1) "replayed the suspended call on its second demand"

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

def main : IO Unit := do
  testImportProviders
  let checks : EvalM Unit := do
    checkRetry
    checkFailed
    checkString
  let (result, _) ← checks.run.run {config := {files}}
  IO.ofExcept result
  IO.println "import symbol state, heap retry, exception sharing and string dependency checks passed"
