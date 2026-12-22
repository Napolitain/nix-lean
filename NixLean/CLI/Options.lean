import NixLean.Runtime.Types

namespace NixLean.CLI

open NixLean.Runtime

def help := "NixLean 0.1.0\n\n" ++
  "  nixlean eval (--expr EXPR | --file PATH) [--json | --raw]\n" ++
  "  nixlean session (--expr EXPR | --file PATH) [--json | --raw]\n" ++
  "                            answer again after each input line, reusing unchanged work\n" ++
  "  nixlean describe (--expr ATTRS | --file PATH) [--paths]  read-only derivation inputs\n" ++
  "  nixlean graph (--expr DERIVATION | --file PATH)  read-only derivation closure\n" ++
  "  nixlean parse PATH [--quiet]\n" ++
  "  nixlean compile --dump-bytecode PATH\n\n" ++
  "  --engine interpreter|vm   choose the evaluator (default interpreter)\n" ++
  "  --no-opt | --no-fold | --no-prune   disable VM optimizations\n" ++
  "  --no-fast-intersect       scan the full right set in intersectAttrs\n" ++
  "  --no-compact-calls        store unary map and genList calls with argument lists\n" ++
  "  --no-batch-calls          allocate map and genList cells one at a time\n" ++
  "  --no-direct-frames        bind simple parameters in singleton attribute tables\n" ++
  "  --no-compact-fields       disable key payload reuse and binary call cells\n" ++
  "  --no-sparse-sites         scan the position map on attribute updates\n" ++
  "  --no-seed-zip             insert the first zipAttrsWith group key by key\n" ++
  "  --no-alter-zip            look up and insert zipAttrsWith groups separately\n" ++
  "  --no-linear-fields        insert mapped attributes one at a time\n" ++
  "  --no-staged-symbols       copy the symbol table for each import with new names\n" ++
  "  --no-shared-ops          rebuild dispatch functions on each descent\n" ++
  "  --no-globals-cache        rebuild the interpreter globals for each run\n" ++
  "  -I [NAME=]PATH            local search entry within the read root (repeatable)\n" ++
  "  --impure                 expand ~/ using HOME, expose system, clock and environment\n" ++
  "  --nixpkgs-compat         select the labelled 2.18 profile and Nix dialect 6\n" ++
  "  --read-only              plan supported derivations without registration\n" ++
  "  --source-view            read back locally archived paths without registration\n" ++
  "  --root DIR                read root (default source directory)\n" ++
  "  --stats                   write a JSON timing record to stderr\n" ++
  "  --repeat N                reuse parsed input, run N fresh evaluations\n" ++
  "  --max-depth N | --fuel N   dynamic depth/visits or static VM depth/instructions\n" ++
  "  --max-cells N              interpreter heap limit\n" ++
  "  --no-batch-stat           query each archived file mode separately\n" ++
  "  --no-metadata-helper      start each metadata tool from the evaluator process\n" ++
  "  --no-parse-ahead          parse each file only when it is imported\n" ++
  "  --max-nar-bytes N          encoded source limit (16 MiB default, up to 256 MiB)\n" ++
  "  --max-derivation-bytes N   strict field limit (2 MiB default, up to 32 MiB)"

structure Options where
  command : String
  engine : String := "interpreter"
  input : Option String := none
  file : Option String := none
  root : Option String := none
  entries : List (String × String) := []
  output : Runtime.Format := .nix
  stats : Bool := false
  impure : Bool := false
  readOnly : Bool := false
  sourceView : Bool := false
  nixpkgsCompat : Bool := false
  paths : Bool := false
  dump : Bool := false
  quiet : Bool := false
  repeatCount : Nat := 1
  depth : Nat := 1024
  fuel : Nat := 2000000
  cells : Nat := 1000000
  batchStat : Bool := true
  metadataHelper : Bool := true
  parseAhead : Bool := true
  narBytes : Option Nat := none
  derivationBytes : Option Nat := none
  fold : Bool := true
  prune : Bool := true
  compactFields : Bool := true
  compactCalls : Bool := true
  batchCalls : Bool := true
  directFrames : Bool := true
  linearFields : Bool := true
  sparseSites : Bool := true
  seedZip : Bool := true
  alterZip : Bool := true
  stagedSymbols : Bool := true
  sharedOps : Bool := true
  cacheGlobals : Bool := true
  fastIntersect : Bool := true

private def requireNat (flag arg : String) : Except String Nat := do
  let some n := arg.toNat? | throw s!"{flag} expects a nonnegative integer"
  return n

private def flags (o : Options) : List String → Except String Options
  | [] => do
    if o.file.isSome == o.input.isSome then throw "provide one expression or file"
    unless o.engine == "interpreter" || o.engine == "vm" do throw "unknown engine"
    if o.repeatCount == 0 then throw "--repeat requires a positive count"
    if o.depth > 2048 then throw "--max-depth cannot exceed 2048"
    if o.dump && o.command != "compile" then throw "--dump-bytecode requires compile"
    let executes := ["eval", "session", "describe", "graph"].contains o.command
    -- These commands only plan derivations when asked to.
    let planned := ["eval", "session"].contains o.command
    if o.command == "session" && (o.engine != "interpreter" || o.repeatCount != 1) then
      throw "session requires the interpreter and evaluates once per input line"
    if o.engine != "vm" && executes && (!o.fold || !o.prune) then
      throw "optimization switches require --engine vm"
    if o.sourceView && (!executes || o.engine != "interpreter" || (!o.readOnly && planned)) then
      throw "--source-view requires read-only evaluation"
    if !o.batchStat && (!executes || o.engine != "interpreter" || (!o.readOnly && planned)) then
      throw "--no-batch-stat requires read-only evaluation"
    if !o.metadataHelper && (!executes || o.engine != "interpreter" || (!o.readOnly && planned)) then
      throw "--no-metadata-helper requires read-only evaluation"
    if !o.parseAhead && (!executes || o.engine != "interpreter") then
      throw "--no-parse-ahead requires the interpreter"
    if let some n := o.narBytes then
      unless executes && o.engine == "interpreter" && (o.readOnly || !planned) do
        throw "--max-nar-bytes requires read-only evaluation"
      if n > Source.maxAllowedBytes then throw "--max-nar-bytes cannot exceed 268435456"
    if let some n := o.derivationBytes then
      unless executes && o.engine == "interpreter" && (o.readOnly || !planned) do
        throw "--max-derivation-bytes requires read-only evaluation"
      if n > 33554432 then throw "--max-derivation-bytes cannot exceed 33554432"
    if o.paths && o.command != "describe" then throw "--paths requires describe"
    if o.nixpkgsCompat && (!executes || o.engine != "interpreter") then
      throw "--nixpkgs-compat requires the interpreter"
    if o.command == "describe" && (o.engine != "interpreter" || o.output == .raw) then
      throw "describe requires the interpreter and emits JSON"
    if o.command == "graph" && (o.engine != "interpreter" || o.output == .raw) then
      throw "graph requires the interpreter and emits JSON"
    if o.impure && (o.command == "compile" || o.engine != "interpreter") then
      throw "--impure requires the interpreter"
    if o.readOnly && (!executes || o.engine != "interpreter") then
      throw "--read-only requires the interpreter"
    if !o.compactCalls && (!executes || o.engine != "interpreter") then
      throw "--no-compact-calls requires the interpreter"
    if !o.batchCalls && (!executes || o.engine != "interpreter") then
      throw "--no-batch-calls requires the interpreter"
    if !o.directFrames && (!executes || o.engine != "interpreter") then
      throw "--no-direct-frames requires the interpreter"
    if !o.compactFields && (!executes || o.engine != "interpreter") then
      throw "--no-compact-fields requires the interpreter"
    if !o.sparseSites && (!executes || o.engine != "interpreter") then
      throw "--no-sparse-sites requires the interpreter"
    if !o.seedZip && (!executes || o.engine != "interpreter") then
      throw "--no-seed-zip requires the interpreter"
    if !o.alterZip && (!executes || o.engine != "interpreter") then
      throw "--no-alter-zip requires the interpreter"
    if !o.linearFields && (!executes || o.engine != "interpreter") then
      throw "--no-linear-fields requires the interpreter"
    if !o.stagedSymbols && (!executes || o.engine != "interpreter") then
      throw "--no-staged-symbols requires the interpreter"
    if !o.sharedOps && (!executes || o.engine != "interpreter") then
      throw "--no-shared-ops requires the interpreter"
    if (!o.fastIntersect || !o.cacheGlobals) && (o.engine != "interpreter" || o.command != "eval") then
      throw "--no-fast-intersect and --no-globals-cache require the interpreter"
    if o.command != "eval" && o.repeatCount != 1 then throw "--repeat requires eval"
    if !executes && o.output != .nix then throw "--raw and --json require eval"
    return o
  | "--expr" :: s :: xs => do
    if o.input.isSome then throw "duplicate expression"
    flags { o with input := some s } xs
  | "--file" :: f :: xs => do
    if o.file.isSome then throw "duplicate file"
    flags { o with file := some f } xs
  | "--engine" :: e :: xs => flags { o with engine := e } xs
  | "--root" :: d :: xs => flags { o with root := some d } xs
  | "-I" :: entry :: xs | "--include" :: entry :: xs => do
    let pair := match entry.splitOn "=" with
      | name :: value :: rest => (name, String.intercalate "=" (value :: rest))
      | _ => ("", entry)
    if pair.2.isEmpty then throw "provide a search path"
    flags { o with entries := pair :: o.entries } xs
  | "--impure" :: xs => flags { o with impure := true } xs
  | "--nixpkgs-compat" :: xs => flags { o with nixpkgsCompat := true } xs
  | "--paths" :: xs => flags { o with paths := true } xs
  | "--source-view" :: xs => flags { o with sourceView := true } xs
  | "--read-only" :: xs => flags { o with readOnly := true } xs
  | "--stats" :: xs => flags { o with stats := true } xs
  | "--quiet" :: xs => flags { o with quiet := true } xs
  | "--dump-bytecode" :: xs => flags { o with dump := true } xs
  | "--no-fast-intersect" :: xs => flags { o with fastIntersect := false } xs
  | "--no-compact-calls" :: xs => flags { o with compactCalls := false } xs
  | "--no-batch-calls" :: xs => flags { o with batchCalls := false } xs
  | "--no-direct-frames" :: xs => flags { o with directFrames := false } xs
  | "--no-compact-fields" :: xs => flags { o with compactFields := false } xs
  | "--no-sparse-sites" :: xs => flags { o with sparseSites := false } xs
  | "--no-seed-zip" :: xs => flags { o with seedZip := false } xs
  | "--no-alter-zip" :: xs => flags { o with alterZip := false } xs
  | "--no-linear-fields" :: xs => flags { o with linearFields := false } xs
  | "--no-staged-symbols" :: xs => flags { o with stagedSymbols := false } xs
  | "--no-shared-ops" :: xs => flags { o with sharedOps := false } xs
  | "--no-globals-cache" :: xs => flags { o with cacheGlobals := false } xs
  | "--no-opt" :: xs => flags { o with fold := false, prune := false } xs
  | "--no-fold" :: xs => flags { o with fold := false } xs
  | "--no-prune" :: xs => flags { o with prune := false } xs
  | "--json" :: xs => do
    if o.output == .raw then throw "choose --json or --raw"
    flags { o with output := .json } xs
  | "--raw" :: xs => do
    if o.output == .json then throw "choose --json or --raw"
    flags { o with output := .raw } xs
  | "--repeat" :: n :: xs => do flags { o with repeatCount := ← requireNat "--repeat" n } xs
  | "--max-depth" :: n :: xs => do flags { o with depth := ← requireNat "--max-depth" n } xs
  | "--fuel" :: n :: xs => do flags { o with fuel := ← requireNat "--fuel" n } xs
  | "--no-batch-stat" :: xs => flags { o with batchStat := false } xs
  | "--no-parse-ahead" :: xs => flags { o with parseAhead := false } xs
  | "--no-metadata-helper" :: xs => flags { o with metadataHelper := false } xs
  | "--max-nar-bytes" :: n :: xs => do
    flags { o with narBytes := some (← requireNat "--max-nar-bytes" n) } xs
  | "--max-derivation-bytes" :: n :: xs => do
    flags { o with derivationBytes := some (← requireNat "--max-derivation-bytes" n) } xs
  | "--max-cells" :: n :: xs => do flags { o with cells := ← requireNat "--max-cells" n } xs
  | f :: xs => do
    if f.startsWith "-" || o.file.isSome then throw s!"unexpected argument '{f}'"
    flags { o with file := some f } xs

def options : List String → Except String Options
  | command :: args => do
    unless ["parse", "compile", "eval", "session", "describe", "graph"].contains command do throw s!"unknown command '{command}'"
    flags { command } args
  | [] => .error "expected a command"

end NixLean.CLI
