import NixLean.CLI.Metadata
import NixLean.Syntax.Parser
import NixLean.Runtime.Types
import NixLean.Source.Path

namespace NixLean.CLI

open NixLean.Runtime

/-- The pinned Linux Lean package omits its optional LLVM target triple.
    Normalize the OS-reported process architecture on every supported host. -/
def nixSystem (machine name : String) : Option String :=
  match machine, name with
  | "arm64", "Darwin" | "aarch64", "Darwin" => some "aarch64-darwin"
  | "aarch64", "Linux" | "arm64", "Linux" => some "aarch64-linux"
  | "x86_64", "Linux" => some "x86_64-linux"
  | _, _ => none

private def inside (root path : String) : Bool :=
  root == "/" || path == root || path.startsWith (root ++ "/")

private def resolve (root path : String) (forImport : Bool) :
    IO (Except String (Option String)) := do
  if !inside root path || path.contains '\x00' then return .error "path outside the read root"
  try
    let original : System.FilePath := path
    unless ← original.pathExists do return .ok none
    let canonical ← IO.FS.realPath original
    unless inside root canonical.toString do return .error "symlink escapes the read root"
    -- Relative imports use the spelling of an ordinary file's parent even
    -- when that parent is a symlink. The canonical checks above and below
    -- apply independently of the source name used for evaluation.
    let origin ← if forImport && (← original.symlinkMetadata).type != .symlink then
        pure original
      else pure canonical
    if forImport && (← canonical.isDir) then
      let file := origin / "default.nix"
      unless ← file.pathExists do return .ok none
      let target ← IO.FS.realPath file
      unless inside root target.toString do return .error "default.nix escapes the read root"
      return .ok (some file.toString)
    return .ok (some origin.toString)
  catch err => return .error (toString err)

private def readBytes (path : String) : IO (Except String ByteArray) := do
  try
    let file : System.FilePath := path
    let info ← file.metadata
    if info.type != .file then return .error "expected an ordinary file"
    if info.byteSize > 16777216 then return .error "file exceeds the 16 MiB read limit"
    return .ok (← IO.FS.readBinFile file)
  catch err => return .error (toString err)

def readSource (path : String) : IO (Except String String) := do
  return (← readBytes path).bind fun bytes =>
    match String.fromUTF8? bytes with
    | some text => .ok text
    | none => .error "expected a UTF-8 encoded file"

private def typeName : IO.FS.FileType → String
  | .dir => "directory"
  | .file => "regular"
  | .symlink => "symlink"
  | .other => "unknown"

-- Query the link itself. Only its parent must be followed to read this
-- metadata. Even dangling links can be observed through this operation.
private def fileType (root path : String) : IO (Except String (Option String)) := do
  if !inside root path || path.contains '\x00' then return .error "path outside the read root"
  try
    let file : System.FilePath := path
    if path != root then
      let parent ← IO.FS.realPath (file.parent.getD "/")
      unless inside root parent.toString do return .error "symlink escapes the read root"
    return .ok (some (typeName (← file.symlinkMetadata).type))
  catch err =>
    match err with
    | .noFileOrDirectory .. | .inappropriateType .. => return .ok none
    | _ => return .error (toString err)

private def readDir (root path : String) : IO (Except String (Array (String × String))) := do
  match ← resolve root path false with
  | .ok (some dir) =>
    try
      let entries ← (System.FilePath.mk dir).readDir
      let mut result := #[]
      for entry in entries do
        let kind := typeName (← entry.path.symlinkMetadata).type
        result := result.push (entry.fileName, kind)
      return .ok result
    catch err => return .error (toString err)
  | .ok none => return .error s!"directory not found: {path}"
  | .error msg => return .error msg

private def decodeMode (mode : String) : Except String Bool := do
  if mode.isEmpty || mode.length > 7 || !mode.all (fun c => '0' ≤ c && c ≤ '7') then
    throw "invalid permissions"
  -- Both formats use octal digits. The third digit from the right
  -- contains the owner's three permission bits, including S_IXUSR.
  let some digits := mode.toNat? | throw "invalid permissions"
  return digits / 100 % 2 == 1

private def modeFormat : Array String :=
  if System.Platform.isOSX then #["-f", "%p"] else #["-c", "%a"]

private def decodeModes (count : Nat) (bytes : ByteArray) : Except String (Array Bool) := do
  let some text := String.fromUTF8? bytes | throw "non-text permissions"
  let lines := (text.trimAscii.toString.splitOn "\n").toArray
  if lines.size != count then throw "invalid source metadata count"
  lines.mapM decodeMode

/-- Each command prints only the mode, one line per positional argument.
    Paths are absolute, so names containing whitespace, newlines and dashes
    neither become options nor affect decoding. Reject incomplete batches. -/
private def queryModes (query : Metadata.Query) (paths : Array String) : IO (Except String (Array Bool)) := do
  return (← query "stat" (modeFormat ++ paths)).bind (decodeModes paths.size)

/-- Bound both the argument count and the total size sent to the OS.
    The paths come from sourceNode, which checked and read them, or from
    `neighbours`, which lists directories below the read root. -/
private def ownerModes (query : Metadata.Query) (paths : Array String) : IO (Except String (Array Bool)) := do
  let mut result := #[]
  let mut batch := #[]
  let mut bytes := 0
  for path in paths do
    let n := path.utf8ByteSize + 1
    if batch.size ≥ 512 || bytes + n > 65536 then
      match ← queryModes query batch with
      | .error msg => return .error msg
      | .ok bits => result := result ++ bits
      batch := #[]
      bytes := 0
    batch := batch.push path
    bytes := bytes + n
  if batch.isEmpty then return .ok result
  return (← queryModes query batch).map (result ++ ·)

/-- Modes already reported in this evaluation, by absolute path. -/
abbrev ModeCache := IO.Ref (Std.HashMap String Bool)

/-- Entries of the same directories as the given files, those files first.
    Sources tend to share a few directories, so one process can answer for
    all of them. Directory entries are names only, and stat never follows a
    final link. Only directories strictly below the read root are listed: a
    source may be the root itself, or an entry of a very large store. -/
private def neighbours (root : String) (paths : Array String) : IO (Array String) := do
  let mut seen := Std.HashSet.ofList paths.toList
  let mut dirs : Std.HashSet String := {}
  let mut result := paths
  let mut bytes := paths.foldl (· + ·.utf8ByteSize + 1) 0
  for path in paths do
    let some dir := (System.FilePath.mk path).parent | continue
    if dir.toString == root || !inside root dir.toString then continue
    if dirs.contains dir.toString then continue
    dirs := dirs.insert dir.toString
    let entries ← try dir.readDir catch _ => pure #[]
    for entry in entries do
      let next := entry.path.toString
      let n := next.utf8ByteSize + 1
      if result.size ≥ 512 || bytes + n > 65536 then return result
      unless seen.contains next do
        seen := seen.insert next
        result := result.push next
        bytes := bytes + n
  return result

/-- Answer from the cache, or ask about the missing files and their
    neighbours together. The wider query is an optimization only: if it
    fails, the exact request decides the result. -/
private def cachedModes (root : String) (query : Metadata.Query) (cache : ModeCache)
    (paths : Array String) : IO (Except String (Array Bool)) := do
  let before ← cache.get
  let missing := paths.filter (!before.contains ·)
  unless missing.isEmpty || missing.size > 256 do
    let wider ← neighbours root missing
    if let .ok bits ← ownerModes query wider then
      cache.modify fun known => (wider.zip bits).foldl (fun m (path, bit) => m.insert path bit) known
  let known ← cache.get
  match paths.mapM (known[·]?) with
  | some bits => return .ok bits
  | none => ownerModes query paths

/-- Files whose permissions will probably be needed soon. -/
structure Ahead where
  post : String → Array String → (Except String ByteArray → IO Unit) → IO Unit
  cache : ModeCache
  seen : IO.Ref (Std.HashSet String)
  batch : IO.Ref (Array String)

def Ahead.new (client : Metadata.Client) (cache : ModeCache) : IO Ahead :=
  return ⟨client.post, cache, ← IO.mkRef {}, ← IO.mkRef #[]⟩

/-- An expression tends to use the other files next to it, such as patches and
    scripts. Ask for their permissions while evaluation goes on. Store objects
    never change, so it does not matter when the reply arrives. -/
private def Ahead.note (ahead : Ahead) (root path : String) : IO Unit := do
  unless immutablePath path do return
  let some dir := (System.FilePath.mk path).parent | return
  if dir.toString == root || !inside root dir.toString || (← ahead.seen.get).contains dir.toString then return
  ahead.seen.modify (·.insert dir.toString)
  let entries ← try dir.readDir catch _ => return
  let known ← ahead.cache.get
  let files := entries.filterMap fun entry =>
    let file := entry.path.toString
    if entry.fileName.endsWith ".nix" || known.contains file then none else some file
  -- A directory with many files is more likely to be a collection.
  if files.isEmpty || files.size > 64 then return
  let batch := (← ahead.batch.get) ++ files
  if batch.size < 32 then ahead.batch.set batch else
    ahead.batch.set #[]
    if batch.foldl (· + ·.utf8ByteSize + 1) 0 > 65536 then return
    ahead.post "stat" (modeFormat ++ batch) fun reply => do
      if let .ok bits := reply.bind (decodeModes batch.size) then
        ahead.cache.modify fun known => (batch.zip bits).foldl (fun m (file, bit) => m.insert file bit) known

private def sourceNode (query : Metadata.Query) (root : String) (batchStat : Bool) (path : String) (remaining : Nat) : IO (Except String Source.Node) := do
  let file : System.FilePath := path
  -- Follow and authorize the parent, but never dereference a final symlink.
  match ← fileType root path with
  | .error msg => return .error msg
  | .ok none => return .error "missing source path"
  | .ok (some "regular") =>
    if (← file.symlinkMetadata).byteSize.toNat > remaining then
      return .error "source archive exceeds byte limit"
    if batchStat then return .ok (.pendingMode (← IO.FS.readBinFile file))
    match ← queryModes query #[path] with
    | .error msg => return .error msg
    | .ok bits =>
      let some bit := bits[0]? | return .error "missing source metadata"
      return .ok (.regular (← IO.FS.readBinFile file) bit)
  | .ok (some "directory") => return .ok (.directory ((← file.readDir).map (·.fileName)))
  | .ok (some "symlink") => return (← query "readlink" #["-n", path]).map .symlink
  | _ => return .error "unsupported source type"

/-- Both resolution and reading check the canonical root. The host tree must
    remain stable across checks and reads. This is not a process sandbox. -/
def hostFiles (root : String) (home : Option String := none) (stagedSymbols : Bool := false)
    (batchStat := true) (query : Metadata.Query := Metadata.direct)
    (modes : Option ModeCache := none) (ahead : Option Ahead := none) : Files where
  parse := fun s src => (parseWithHome s src Parser.initialSymbols home).map Prod.fst
  parseWithSymbols := fun s src ids => parseWithHome s src ids home
  parseImport? := if stagedSymbols then some (fun s src ids => Parser.parseImport s src ids home) else none
  resolve := resolve root
  fileType := fileType root
  sourceReader := {
    read := sourceNode query root batchStat
    ownerModes := match modes with
      | some cache => cachedModes root query cache
      | none => ownerModes query
  }
  readDir := readDir root
  readBytes := fun path => do
    match ← resolve root path false with
    | .ok (some file) => readBytes file
    | .ok none => return .error s!"file not found: {path}"
    | .error msg => return .error msg
  read := read
  readImport? := ahead.map fun ahead path => do
    ahead.note root path
    read path
where
  read (path : String) : IO (Except String String) := do
    match ← resolve root path false with
    | .ok (some file) => readSource file
    | .ok none => return .error s!"file not found: {path}"
    | .error msg => return .error msg

end NixLean.CLI
