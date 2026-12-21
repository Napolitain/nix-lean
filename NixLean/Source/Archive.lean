import Std

/-! A bounded Nix archive encoder for capabilities providing immutable
    source objects. The encoder has no ambient filesystem authority. -/
namespace NixLean.Source

/-- The executable flag is the owner's execute bit (S_IXUSR).
    A directory reports only its immediate child names. A symlink reports
    the target bytes without resolving or following the link. -/
inductive Node where
  | regular (bytes : ByteArray) (executable : Bool)
  | pendingMode (bytes : ByteArray)
  | directory (names : Array String)
  | symlink (target : ByteArray)

/-- The provider owns authorization, stable observations, and bounds on
    individual reads. The second argument is the remaining NAR byte budget.
    Every traversed path must be authorized independently. -/
structure Reader where
  read : String → Nat → IO (Except String Node)

  /-- Return one bit per authorized regular file in the exact requested order. -/
  ownerModes : Array String → IO (Except String (Array Bool)) :=
    fun _ => pure (.error "missing source metadata provider")

def Reader.direct (read : String → Nat → IO (Except String Node)) : Reader := { read }

def maxBytes := 16 * 1024 * 1024
def maxAllowedBytes := 256 * 1024 * 1024
def maxNodes := 65536
def maxLargeNodes := 131072
def maxDepth := 64

namespace Nar

/-- Little-endian bytes of the requested width. -/
def littleEndian (n : Nat) : Nat → List UInt8
  | 0 => []
  | width + 1 => n.toUInt8 :: littleEndian (n / 256) width

def padding (n : Nat) : Nat := (8 - n % 8) % 8

/-- NAR strings are length-prefixed byte vectors with zero padding to
    eight-byte alignment. No text conversion is applied to payloads. -/
def field (out value : ByteArray) : ByteArray :=
  out ++ (littleEndian value.size 8).toByteArray ++ value ++
    (List.replicate (padding value.size) (0 : UInt8)).toByteArray

def text (out : ByteArray) (token : String) : ByteArray := field out token.toUTF8

def header : ByteArray := text ByteArray.empty "nix-archive-1"

def beginNode (out : ByteArray) (kind : String) : ByteArray :=
  text (text (text out "(") "type") kind

def executableMarker := text (text ByteArray.empty "executable") ""

def regularContents (out contents : ByteArray) : ByteArray :=
  text (field (text out "contents") contents) ")"

def regular (out contents : ByteArray) (executable : Bool) : ByteArray :=
  let out := beginNode out "regular"
  let out := if executable then text (text out "executable") "" else out
  text (field (text out "contents") contents) ")"

def symlink (out target : ByteArray) : ByteArray :=
  text (field (text (beginNode out "symlink") "target") target) ")"

def entry (out : ByteArray) (name : String) : ByteArray :=
  text (text (text (text (text out "entry") "(") "name") name) "node"

end Nar

private def component (name : String) : Bool :=
  !name.isEmpty && name != "." && name != ".." && !name.contains '/' && !name.contains '\x00'

private def validPath (path : String) : Bool :=
  path.utf8ByteSize ≤ 4096 && path.startsWith "/" && (path.splitOn "/").tail.all component

/-- Validate names before issuing any child requests. Reject ambiguous
    platform-specific case-hack spellings instead of reinterpreting them. -/
def children (names : Array String) (remaining : Nat) : Except String (Array String) := do
  let mut total := 0
  for name in names do
    total := total + name.utf8ByteSize
    if total > remaining then throw "source archive exceeds byte limit"
    unless component name do throw "invalid source directory entry"
    if name.contains "~nix~case~hack~" then throw "unsupported case-hack source name"
  let sorted := names.qsort (· < ·)
  let mut previous := ""
  for name in sorted do
    if name == previous then throw "duplicate source directory entry"
    previous := name
  return sorted

/-- A pending piece ends just before a regular file's execute marker.
    The following piece starts with its "contents" field. This lets a host
    group metadata queries without reading entries that a filter drops. -/
private structure Writer where
  out : ByteArray
  left : Nat
  pending : Array (String × ByteArray) := #[]
  previous : Nat := 0

private abbrev Encode (m : Type → Type) := ExceptT String m

private def bounded [Monad m] (limit : Nat) (w : Writer) : Encode m Writer := do
  if w.previous + w.out.size > limit then throw "source archive exceeds byte limit"
  return w

private def readNode (reader : Reader) (path : String) (available : Nat) : IO (Except String Node) := do
  try reader.read path available
  catch _ => return .error "source reader failed"

private def walk [Monad m] [MonadLiftT IO m] (reader : Reader) (keep : String → m Bool) (limit : Nat) :
    Nat → String → Writer → Encode m Writer
  | 0, _, _ => throw "source archive exceeds depth limit"
  | depth + 1, path, w => do
    if path.utf8ByteSize > 4096 then throw "source path exceeds 4096 bytes"
    if w.left == 0 then throw "source archive exceeds node limit"
    let available := limit - (w.previous + w.out.size)
    let node ← ExceptT.mk (liftM (readNode reader path available))
    let left := w.left - 1
    match node with
    | .regular bytes executable =>
      if bytes.size > available then throw "source archive exceeds byte limit"
      bounded limit { w with out := Nar.regular w.out bytes executable, left }
    | .pendingMode bytes =>
      if bytes.size > available then throw "source archive exceeds byte limit"
      let head := Nar.beginNode w.out "regular"
      let body := Nar.regularContents ByteArray.empty bytes
      bounded limit {
        out := body
        left
        previous := w.previous + head.size
        pending := w.pending.push (path, head) }
    | .symlink target =>
      if target.size > available then throw "source archive exceeds byte limit"
      if target.isEmpty || (target.findIdx? (· == 0)).isSome then
        throw "invalid source symlink target"
      bounded limit { w with out := Nar.symlink w.out target, left }
    | .directory names =>
      if names.size > left then throw "source archive exceeds node limit"
      let sorted ← ofExcept (children names available)
      let mut state ← bounded limit { w with out := Nar.beginNode w.out "directory", left }
      for name in sorted do
        if state.left == 0 then throw "source archive exceeds node limit"
        let next := path ++ "/" ++ name
        if next.utf8ByteSize > 4096 then throw "source path exceeds 4096 bytes"
        unless ← liftM (keep next) do
          state := { state with left := state.left - 1 }
          continue
        let child ← bounded limit { state with out := Nar.entry state.out name }
        let result ← walk reader keep limit depth next child
        state ← bounded limit { result with out := Nar.text result.out ")" }
      bounded limit { state with out := Nar.text state.out ")" }

/-- Emit complete pieces only after matching every pending input to a
    permission bit. The byte limit includes all execute markers. -/
private def finish (reader : Reader) (limit : Nat) (w : Writer) : IO (Except String ByteArray) := do
  if w.pending.isEmpty then return .ok w.out
  let modes ← try reader.ownerModes (w.pending.map Prod.fst)
    catch _ => return .error "source metadata reader failed"
  return do
    let bits ← modes
    if bits.size != w.pending.size then throw "invalid source metadata count"
    let total := w.previous + w.out.size +
      bits.foldl (fun n bit => if bit then n + Nar.executableMarker.size else n) 0
    if total > limit then throw "source archive exceeds byte limit"
    let mut out := ByteArray.emptyWithCapacity total
    for (_, part) in w.pending, bit in bits do
      out := out ++ part
      if bit then out := out ++ Nar.executableMarker
    return out ++ w.out

/-- Visit children in NAR order. The predicate runs before the child's
    content read or directory listing. The root is never filtered.
    Predicate failures retain the caller's own exception type. -/
def archiveWith [Monad m] [MonadLiftT IO m] (reader : Reader) (keep : String → m Bool)
    (path : String) (limit := maxBytes) : m (Except String ByteArray) := do
  if limit > maxAllowedBytes || limit < Nar.header.size then
    return .error "source archive exceeds byte limit"
  unless validPath path do return .error "expected a normalized absolute source path"
  let left := if limit > maxBytes then maxLargeNodes else maxNodes
  let result ← (walk reader keep limit maxDepth path { out := Nar.header, left }).run
  match result with
  | .error msg => return .error msg
  | .ok writer => liftM (finish reader limit writer)

/-- Emit a complete NAR or a diagnostic. No partial result is exposed. -/
def archive (reader : Reader) (path : String) (limit := maxBytes) : IO (Except String ByteArray) :=
  archiveWith reader (fun _ => pure true) path limit

end NixLean.Source
