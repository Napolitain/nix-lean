import NixLean.Source.Archive
import NixLean.Store.Plan
import Hash.Sha256.Fast

namespace NixLean.Source

private def checkName (name : String) : Except String Unit := do
  if name.endsWith ".drv" then throw "source paths ending in .drv are forbidden"
  unless Store.validName name do throw "invalid store path name"

/-- Compute a recursive SHA-256 source store path given a complete NAR.
    This pure function accepts already encoded bytes. It does not parse a
    NAR or claim that the resulting path exists. -/
def fromArchive (name : String) (nar : ByteArray) (limit := maxBytes) : Except String String := do
  checkName name
  if nar.size > limit || limit > maxAllowedBytes then throw "source archive exceeds byte limit"
  let fingerprint ← Store.hexBytes Hash.Sha256.Fast.sha256 nar
  Store.pathFor Hash.Sha256.Fast.sha256 "source" fingerprint name

/-- Predict the source path for Nix's read-only interpolation of an
    absolute local path. All reads pass through the supplied capability.
    No store is queried, modified or required. -/
def compute (reader : Reader) (path : String) (limit := maxBytes) : IO (Except String String) := do
  let some name := (System.FilePath.mk path).fileName
    | return .error "missing source basename"
  if let .error message := checkName name then return .error message
  return (← archive reader path limit).bind (fun bytes => fromArchive name bytes limit)

end NixLean.Source
