import Std

/-! Host queries for the two observations that Lean's file metadata lacks,
    permission bits and uninterpreted link targets. -/
namespace NixLean.CLI.Metadata

/-- Run one fixed OS utility and return its standard output. -/
abbrev Query := String → Array String → IO (Except String ByteArray)

/-- Absolute arguments, no shell, and no search through PATH. -/
def direct : Query := fun tool args => do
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

/-! ## Frames

A frame is an eight-byte little-endian length and that many bytes. A request
is the tool and its arguments, joined by NUL. Paths cannot contain NUL. A
reply starts with one status byte. An empty request ends the helper. -/

def helperFlag := "--metadata-helper"
private def banner := "nixlean-metadata-1".toUTF8
private def maxFrame := 16777216

private def frame (body : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (body.size + 8)
  for i in [:8] do out := out.push (body.size >>> (8 * i)).toUInt8
  return out ++ body

private def readExactly (read : USize → IO ByteArray) (n : Nat) : IO ByteArray := do
  let mut out := ByteArray.empty
  for _ in [:n] do
    if out.size ≥ n then break
    let part ← read (n - out.size).toUSize
    if part.isEmpty then break
    out := out ++ part
  if out.size != n then throw (IO.userError "short metadata frame")
  return out

private def readFrame (read : USize → IO ByteArray) : IO ByteArray := do
  let head ← readExactly read 8
  let size := head.foldl (fun (n, i) b => (n + (b.toNat <<< (8 * i)), i + 1)) (0, 0) |>.1
  if size > maxFrame then throw (IO.userError "oversized metadata frame")
  readExactly read size

/-- Serve queries from standard input until an empty request or EOF. Only
    the two metadata tools can be requested. -/
def serve : IO UInt32 := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  output.write (frame banner)
  output.flush
  repeat
    let request ← try readFrame input.read catch _ => return 0
    if request.isEmpty then return 0
    let some text := String.fromUTF8? request | return 1
    let tool :: args := text.splitOn "\x00" | return 1
    unless tool == "stat" || tool == "readlink" do return 1
    let reply ← try direct tool args.toArray
      catch _ => pure (.error s!"source metadata query failed ({tool})")
    output.write <| frame <| match reply with
      | .ok bytes => ⟨#[1]⟩ ++ bytes
      | .error msg => ⟨#[0]⟩ ++ msg.toUTF8
    output.flush
  return 0

/-! ## Client -/

private def config : IO.Process.StdioConfig := { stdin := .piped, stdout := .piped, stderr := .null }

/-- What to do with a reply. -/
private abbrev Receiver := Except String ByteArray → IO Unit

/-- A running helper answers in order. `owed` receives the replies to requests
    that nobody waits for yet, oldest first. -/
private inductive State where
  | waiting (queries : Nat)
  | running (child : IO.Process.Child config) (owed : List Receiver)
  | failed

/-- A process created from the evaluator copies its page tables, which takes
    tens of milliseconds once the heap holds gigabytes. The helper creates
    processes from its own small heap. Starting it takes longer than a few
    direct queries on a small heap, so the first ones run directly. -/
structure Client where
  private mk ::
  private exe : System.FilePath
  private state : IO.Ref State

def Client.new (exe : System.FilePath) (directQueries : Nat := 8) : IO Client :=
  return ⟨exe, ← IO.mkRef (.waiting directQueries)⟩

private def start (exe : System.FilePath) : IO (IO.Process.Child config) := do
  let child ← IO.Process.spawn { config with cmd := exe.toString, args := #[helperFlag] }
  if (← readFrame child.stdout.read) != banner then throw (IO.userError "unexpected metadata helper")
  return child

private def send (child : IO.Process.Child config) (tool : String) (args : Array String) : IO Unit := do
  child.stdin.write (frame ("\x00".intercalate (tool :: args.toList)).toUTF8)
  child.stdin.flush

private def receive (child : IO.Process.Child config) : IO (Except String ByteArray) := do
  let reply ← readFrame child.stdout.read
  let some status := reply[0]? | throw (IO.userError "empty metadata reply")
  let body := reply.extract 1 reply.size
  if status == 1 then return .ok body
  let some msg := String.fromUTF8? body | throw (IO.userError "invalid metadata reply")
  return .error msg

/-- Failures of the helper itself fall back to direct queries for the rest
    of the evaluation. Failures reported by a tool are results. -/
def Client.query (client : Client) : Query := fun tool args => do
  try
    let (child, owed) ← match ← client.state.get with
      | .running child owed => pure (child, owed)
      | .waiting (n + 1) =>
        client.state.set (.waiting n)
        return ← direct tool args
      | .waiting 0 => pure (← start client.exe, [])
      | .failed => return ← direct tool args
    send child tool args
    for receiver in owed do receiver (← receive child)
    client.state.set (.running child [])
    receive child
  catch _ =>
    client.state.set .failed
    direct tool args

/-- Replies to this many requests always fit into a pipe. The helper therefore
    never blocks on its output and always returns to reading its input. -/
private def maxOwed := 3

/-- Ask while the evaluator goes on. The reply is received before that of a
    later query. A reply has at most eight bytes for each of 512 arguments. -/
def Client.post (client : Client) (tool : String) (args : Array String) (receiver : Receiver) : IO Unit := do
  if args.size > 512 then return
  try
    let (child, owed) ← match ← client.state.get with
      | .running child owed => pure (child, owed)
      | .waiting _ => pure (← start client.exe, [])
      | .failed => return
    let owed ← match owed with
      | oldest :: rest =>
        if owed.length < maxOwed then pure owed else
          oldest (← receive child)
          pure rest
      | [] => pure []
    send child tool args
    client.state.set (.running child (owed ++ [receiver]))
  catch _ => client.state.set .failed

/-- End the helper and collect its exit status, so that its CPU time is
    attributed to this process. -/
def Client.close (client : Client) : IO Unit := do
  if let .running child _ ← client.state.get then
    client.state.set .failed
    try
      child.stdin.write (frame ByteArray.empty)
      child.stdin.flush
      discard child.wait
    catch _ => pure ()

end NixLean.CLI.Metadata
