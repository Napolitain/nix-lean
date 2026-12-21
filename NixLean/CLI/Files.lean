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

/-- Lean 4.35's file metadata lacks both the permission bits and the
    uninterpreted link target. Query only these two observations using fixed
    OS utilities. Absolute arguments, no shell, and no search through PATH. -/
private def metadataBytes (tool : String) (args : Array String) : IO (Except String ByteArray) := do
  let dirs := if System.Platform.isOSX then ["/usr/bin"] else
    ["/run/current-system/sw/bin", "/usr/bin", "/bin"]
  for dir in dirs do
    let cmd := dir ++ "/" ++ tool
    if ← (System.FilePath.mk cmd).pathExists then
      let child ← IO.Process.spawn {
        cmd, args, stdin := .null, stdout := .piped, stderr := .null
        env := #[("LC_ALL", some "C")] }
      let bytes ← child.stdout.readBinToEnd
      if (← child.wait) != 0 then return .error s!"source metadata query failed ({tool})"
      return .ok bytes
  return .error s!"missing source metadata provider ({tool})"

private def decodeMode (mode : String) : Except String Bool := do
  if mode.isEmpty || mode.length > 7 || !mode.all (fun c => '0' ≤ c && c ≤ '7') then
    throw "invalid permissions"
  -- Both formats use octal digits. The third digit from the right
  -- contains the owner's three permission bits, including S_IXUSR.
  let some digits := mode.toNat? | throw "invalid permissions"
  return digits / 100 % 2 == 1

/-- Each command prints only the mode, one line per positional argument.
    Paths are absolute, so names containing whitespace, newlines and dashes
    neither become options nor affect decoding. Reject incomplete batches. -/
private def queryModes (paths : Array String) : IO (Except String (Array Bool)) := do
  let args := if System.Platform.isOSX then #["-f", "%p"] else #["-c", "%a"]
  let result ← metadataBytes "stat" (args ++ paths)
  return do
    let bytes ← result
    let some text := String.fromUTF8? bytes | throw "non-text permissions"
    let lines := (text.trimAscii.toString.splitOn "\n").toArray
    if lines.size != paths.size then throw "invalid source metadata count"
    lines.mapM decodeMode

/-- Bound both the argument count and the total size sent to the OS.
    Only paths already checked and read by sourceNode are requested. -/
private def ownerModes (paths : Array String) : IO (Except String (Array Bool)) := do
  let mut result := #[]
  let mut batch := #[]
  let mut bytes := 0
  for path in paths do
    let n := path.utf8ByteSize + 1
    if batch.size ≥ 512 || bytes + n > 65536 then
      match ← queryModes batch with
      | .error msg => return .error msg
      | .ok bits => result := result ++ bits
      batch := #[]
      bytes := 0
    batch := batch.push path
    bytes := bytes + n
  if batch.isEmpty then return .ok result
  return (← queryModes batch).map (result ++ ·)

private def sourceNode (root : String) (batchStat : Bool) (path : String) (remaining : Nat) : IO (Except String Source.Node) := do
  let file : System.FilePath := path
  -- Follow and authorize the parent, but never dereference a final symlink.
  match ← fileType root path with
  | .error msg => return .error msg
  | .ok none => return .error "missing source path"
  | .ok (some "regular") =>
    if (← file.symlinkMetadata).byteSize.toNat > remaining then
      return .error "source archive exceeds byte limit"
    if batchStat then return .ok (.pendingMode (← IO.FS.readBinFile file))
    match ← queryModes #[path] with
    | .error msg => return .error msg
    | .ok bits =>
      let some bit := bits[0]? | return .error "missing source metadata"
      return .ok (.regular (← IO.FS.readBinFile file) bit)
  | .ok (some "directory") => return .ok (.directory ((← file.readDir).map (·.fileName)))
  | .ok (some "symlink") => return (← metadataBytes "readlink" #["-n", path]).map .symlink
  | _ => return .error "unsupported source type"

/-- Both resolution and reading check the canonical root. The host tree must
    remain stable across checks and reads. This is not a process sandbox. -/
def hostFiles (root : String) (home : Option String := none) (stagedSymbols : Bool := false)
    (batchStat := true) : Files where
  parse := fun s src => (parseWithHome s src Parser.initialSymbols home).map Prod.fst
  parseWithSymbols := fun s src ids => parseWithHome s src ids home
  parseImport? := if stagedSymbols then some (fun s src ids => Parser.parseImport s src ids home) else none
  resolve := resolve root
  fileType := fileType root
  sourceReader := { read := sourceNode root batchStat, ownerModes }
  readDir := readDir root
  readBytes := fun path => do
    match ← resolve root path false with
    | .ok (some file) => readBytes file
    | .ok none => return .error s!"file not found: {path}"
    | .error msg => return .error msg
  read := fun path => do
    match ← resolve root path false with
    | .ok (some file) => readSource file
    | .ok none => return .error s!"file not found: {path}"
    | .error msg => return .error msg

end NixLean.CLI
