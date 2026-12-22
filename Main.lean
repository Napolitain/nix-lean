import NixLean.Compiler.Pipeline
import NixLean.CLI.Options
import NixLean.CLI.Files
import NixLean.CLI.ParseAhead
import NixLean.Eval.Builtins
import NixLean.Eval.Reuse
import NixLean.Store.Description
import Std.Async.System

open NixLean NixLean.CLI NixLean.Runtime

private def report (d : Diagnostic) : IO UInt32 := do
  IO.eprintln (toString d)
  return match d.category with
    | "unsupported" => 2
    | "resource" => 3
    | "internal" => 4
    | _ => 1

/-- Hold the final evaluator state of a successful single run. Freeing
    millions of cells one by one just before the process ends is wasted work. -/
private abbrev Retained := IO.Ref (Option Machine)

/-- Answer once, then once more for each input line. The preparation for the
    next version happens after the answer is written. Only one reference to
    the machine may exist here, or every update would copy its arrays. -/
private partial def session (c : Reuse.Session) (stats : Bool) (retained : Retained) (began : Nat) :
    Reuse.Answer × Machine → IO UInt32
  | (answer, machine) => do
    let output ← IO.getStdout
    match answer.text with
    | .ok text => output.putStrLn text
    | .error d => output.putStrLn s!"error: {d}"
    output.flush
    let answered ← IO.monoNanosNow
    let cells := machine.heap.size
    let machine := Reuse.arrange (Reuse.index machine)
    let ready ← IO.monoNanosNow
    if stats then
      IO.eprintln (Json.mkObj [("full", toJson (answer.full.getD "")), ("answerNs", toJson (answered - began)),
        ("prepareNs", toJson (ready - answered)), ("reran", toJson answer.reran),
        ("verified", toJson answer.verified), ("marked", toJson answer.marked), ("cells", toJson cells),
        ("rows", toJson machine.track.rows.slots.size)]).compress
    if (← (← IO.getStdin).getLine).isEmpty then
      retained.set (some machine)
      return 0
    let began ← IO.monoNanosNow
    let (c, state) ← Reuse.next c machine
    session c stats retained began state

private def execute (o : Options) (client : Option Metadata.Client) (retained : Retained) : IO UInt32 := do
  let query := (client.map (·.query)).getD Metadata.direct
  let cwd := (← IO.currentDir).toString
  let mut source := "<expr>"
  let mut dir := cwd
  let mut input := o.input.getD ""
  if let some path := o.file then
    let file ← IO.FS.realPath path
    let file ← if ← file.isDir then IO.FS.realPath (file / "default.nix") else pure file
    source := file.toString
    dir := (file.parent.getD "/").toString
    match ← readSource source with
    | .error msg => return ← report ⟨"io", msg, {source}⟩
    | .ok text => input := text
  let root ← IO.FS.realPath (o.root.getD dir)
  unless ← root.isDir do return ← report ⟨"io", "read root must be a directory", {source}⟩
  let home ← if o.impure then do pure (some ((← IO.getEnv "HOME").getD "")) else pure none
  let start ← IO.monoNanosNow
  let startIds := if o.impure then Parser.impureSymbols else Parser.initialSymbols
  let (expr, symbols) ← match parseWithHome input source startIds home with
    | .error d => return ← report d
    | .ok e => pure e
  let parsed ← IO.monoNanosNow
  let names := if o.impure then hostNames else []
  if let .error d := validateScoped expr names then return ← report d
  let checked ← IO.monoNanosNow
  let mut result := ""
  let mut counters := []
  let mut compileNs := 0
  if o.command == "parse" then
    unless o.quiet do result := toString (repr expr)
  else if o.command == "compile" || o.engine == "vm" then
    let term ← match Pipeline.lower expr with
      | .error d => return ← report d
      | .ok t => pure t
    let opts : NixLean.Core.Optimizations := { foldConstants := o.fold, pruneBranches := o.prune }
    let code := Pipeline.compileWith term opts
    if let .error d := VM.check code o.fuel o.depth then return ← report d
    compileNs := (← IO.monoNanosNow) - checked
    if o.command == "compile" then
      unless o.quiet do result := Pipeline.dump code
    else
      -- Reading the same immutable code via a reference prevents loop-invariant
      -- motion from silently turning a benchmark into a single execution.
      let program ← IO.mkRef code
      for _ in [:o.repeatCount] do
        match VM.execute (← program.get) with
        | .error d => return ← report d
        | .ok value =>
          if o.output == .raw then
            let .str text := value | return ← report ⟨"type", "expected a string", expr.pos⟩
            result := text
          else
            result := Pipeline.scalarJSON value
            if o.output == .nix then result := result.replace "${" "\\${"
    counters := [("fold", toJson o.fold), ("prune", toJson o.prune)]
  else
    let mut host := none
    if o.impure then
      let os ← Std.Async.System.getSystemInfo
      let some system := nixSystem os.machine os.name
        | return ← report ⟨"unsupported", "unknown platform for currentSystem", expr.pos⟩
      let seconds := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val
      host := some ({ system, time := seconds.toInt64, getEnv := fun k => do return ← IO.getEnv k } : HostInputs)
    let modes ← if o.batchStat && o.metadataHelper then do pure (some (← IO.mkRef {})) else pure none
    let ahead ← match client, modes with
      | some client, some modes => some <$> Ahead.new client modes
      | _, _ => pure none
    let files := hostFiles root.toString home o.stagedSymbols o.batchStat query modes ahead
    let loader ← if o.parseAhead && o.command != "session" && (← severalCores) then
        some <$> Loader.new root.toString home names
      else pure none
    let config : Config := {
      host := host
      files := match loader with
        | some l => l.attach ahead files
        | none => files
      cwd := cwd
      lookupPath := o.entries.reverse
      maxSteps := o.fuel
      maxCells := o.cells
      maxNarBytes := o.narBytes.getD Source.maxBytes
      maxDerivationBytes := o.derivationBytes.getD 2097152
      symbols := symbols
      readOnly := o.readOnly || o.command == "describe" || o.command == "graph"
      captureGraph := o.command == "graph"
      sourceView := o.sourceView
      nixpkgsCompat := o.nixpkgsCompat
      compactFields := o.compactFields
      compactCalls := o.compactCalls
      batchCalls := o.batchCalls
      directFrames := o.directFrames
      linearFields := o.linearFields
      sparseSites := o.sparseSites
      seedZip := o.seedZip
      alterZip := o.alterZip
      cacheGlobals := o.cacheGlobals }
    if o.command == "session" then
      let c : Reuse.Session := {
        ops := Reuse.operations (builtinTable o.fastIntersect) o.depth
        config, dir, term := expr, text := input, first := startIds
        read := do
          if o.file.isNone then return .ok input
          return (← readSource source).mapError fun msg => ⟨"io", msg, {source}⟩
        parse := fun text ids => do
          let (term, ids) ← parseWithHome text source ids home
          validateScoped term names
          return (term, ids)
        observe := renderResult o.output, log := ← IO.mkRef #[]
        renew := modes.forM fun cache => cache.modify (·.filter fun path _ => immutablePath path) }
      return ← session c o.stats retained start (← Reuse.start c)
    for _ in [:o.repeatCount] do
      let prim := builtinTable o.fastIntersect
      let ops := if o.sharedOps then sharedOperations prim o.depth else operations prim o.depth
      let observer := if o.command == "describe" then
          if o.paths then describePaths else NixLean.Store.describe
        else if o.command == "graph" then graphResult else renderResult o.output
      let observer := if o.repeatCount == 1 then fun ops p value => do
          let text ← observer ops p value
          retained.set (some (← get))
          return text
        else observer
      let (out, stats, size) ← runWith ops config dir expr observer
      match out with
      | .error d => return ← report d
      | .ok s => result := s
      if o.stats then
        counters := [("expressions", toJson stats.expressions), ("forced", toJson stats.forced),
          ("readyReads", toJson stats.hits), ("applications", toJson stats.applications),
          ("cells", toJson size), ("imports", toJson stats.imports),
          ("importHits", toJson stats.importHits), ("globalsCache", toJson o.cacheGlobals),
          ("compactFields", toJson o.compactFields), ("directFrames", toJson o.directFrames),
          ("stagedSymbols", toJson o.stagedSymbols),
          ("compactCalls", toJson o.compactCalls), ("batchCalls", toJson o.batchCalls),
          ("linearFields", toJson o.linearFields),
          ("sparseSites", toJson o.sparseSites),
          ("seedZip", toJson o.seedZip),
          ("alterZip", toJson o.alterZip),
          ("fastIntersect", toJson o.fastIntersect), ("sharedOps", toJson o.sharedOps)]
  let done ← IO.monoNanosNow
  unless o.quiet do
    if o.output == .raw then IO.print result else IO.println result
  if o.stats then
    let metrics := [("engine", toJson (if o.command == "compile" then "vm" else o.engine)), ("runs", toJson o.repeatCount),
      ("parseNs", toJson (parsed - start)), ("validateNs", toJson (checked - parsed)),
      ("compileNs", toJson compileNs), ("evalNs", toJson (done - checked - compileNs))]
    IO.eprintln (Json.mkObj (metrics ++ counters)).compress
  return 0

def main (args : List String) : IO UInt32 := do
  if args == ["--version"] then IO.println "nixlean 0.1.0"; return 0
  if args == [Metadata.helperFlag] then return ← Metadata.serve
  if args == ["--help"] || args == ["-h"] then IO.println help; return 0
  match options args with
  | .error msg => IO.eprintln s!"{msg}\n{help}"; return 2
  | .ok o =>
    let retained ← IO.mkRef none
    let code ← try
        if o.metadataHelper then
          let client ← Metadata.Client.new (← IO.appPath)
          try execute o (some client) retained finally client.close
        else execute o none retained
      catch err => report ⟨"io", toString err, { source := o.file.getD "<expr>" }⟩
    (← IO.getStdout).flush
    if (← retained.get).isSome then
      let _ : Unit ← IO.Process.exit code.toUInt8
    -- This use after the exit keeps the state alive until then.
    retained.set none
    return code
