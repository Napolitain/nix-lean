import NixLean.Syntax.Parser
import NixLean.Runtime.Types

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

def readSource (path : String) : IO (Except String String) := do
  try
    let file : System.FilePath := path
    let info ← file.metadata
    if info.type != .file then return .error "expected an ordinary file"
    if info.byteSize > 16777216 then return .error "file exceeds the 16 MiB read limit"
    let bytes ← IO.FS.readBinFile file
    let some text := String.fromUTF8? bytes | return .error "expected a UTF-8 encoded file"
    return .ok text
  catch err => return .error (toString err)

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

/-- Both resolution and reading check the canonical root. The host tree must
    remain stable across checks and reads. This is not a process sandbox. -/
def hostFiles (root : String) : Files where
  parse := fun s src => NixLean.parse s src
  parseWithSymbols := NixLean.parseWithSymbols
  resolve := resolve root
  fileType := fileType root
  readDir := readDir root
  read := fun path => do
    match ← resolve root path false with
    | .ok (some file) => readSource file
    | .ok none => return .error s!"file not found: {path}"
    | .error msg => return .error msg

end NixLean.CLI
