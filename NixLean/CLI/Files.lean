import NixLean.Syntax.Parser
import NixLean.Runtime.Types

namespace NixLean.CLI

open NixLean.Runtime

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

/-- Both resolution and reading check the canonical root. The host tree must
    remain stable across checks and reads. This is not a process sandbox. -/
def hostFiles (root : String) : Files where
  parse := fun s src => NixLean.parse s src
  resolve := resolve root
  read := fun path => do
    match ← resolve root path false with
    | .ok (some file) => readSource file
    | .ok none => return .error s!"file not found: {path}"
    | .error msg => return .error msg

end NixLean.CLI
