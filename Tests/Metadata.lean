import NixLean.CLI.Files

open NixLean.CLI

/-- Metadata must not depend on whether a helper works. Each fake helper
    fails at a different point of the exchange. -/
private def fakes (banner : String) : List (String × String) := [
  ("exits", "exit 0"),
  ("wrong-banner", "printf '\\003\\000\\000\\000\\000\\000\\000\\000bad'; cat"),
  ("oversized", "printf '\\377\\377\\377\\377\\377\\000\\000\\000'; cat"),
  ("exits-after-banner", banner),
  ("short-reply", banner ++ "; printf '\\005\\000'"),
  ("empty-reply", banner ++ "; printf '\\000\\000\\000\\000\\000\\000\\000\\000'; cat >/dev/null")]

/-- Remembered modes must equal direct ones, stay below the read root and
    survive a failure of the wider request. -/
private def checkModes (dir : System.FilePath) : IO Unit := do
  let root := (← IO.FS.realPath dir) / "root"
  let sources := root / "sources"
  IO.FS.createDirAll sources
  let write (path : System.FilePath) (execution : Bool) : IO String := do
    IO.FS.writeFile path "x"
    IO.setAccessRights path { user := { read := true, write := true, execution } }
    return path.toString
  let mut files := #[]
  for (name, execution) in [("plain", false), ("run", true), ("-dash", true), ("two\nlines", true), ("space d", false)] do
    files := files.push (← write (sources / name) execution)
  let top ← write (root / "top") true
  let _ ← write (root / "unasked") false
  let _ ← write (dir / "outside") false
  let asked ← IO.mkRef (#[] : Array (Array String))
  let limit ← IO.mkRef 1000
  let query : Metadata.Query := fun cmd args => do
    asked.modify (·.push (args.drop 2))
    if args.size > (← limit.get) then return .error "too many paths"
    Metadata.direct cmd args
  let reader (cached : Bool) : IO NixLean.Source.Reader := do
    let modes ← if cached then pure (some (← IO.mkRef {})) else pure none
    return (hostFiles root.toString (query := query) (modes := modes)).sourceReader
  let ask (label : String) (r : NixLean.Source.Reader) (paths : Array String) (expected : Array Bool) : IO Unit := do
    let .ok bits ← r.ownerModes paths | throw (IO.userError s!"{label}: modes failed")
    unless bits == expected do throw (IO.userError s!"{label}: wrong modes {bits}")
  let queries (label : String) (n : Nat) : IO Unit := do
    let count := (← asked.get).size
    unless count == n do throw (IO.userError s!"{label}: {count} queries, expected {n}")
  let expected := #[false, true, true, true, false]
  ask "uncached" (← reader false) files expected
  queries "uncached" 1
  asked.set #[]
  let r ← reader true
  ask "first" r #[files[1]!] #[true]
  ask "siblings" r files expected
  ask "reordered and repeated" r (files.reverse ++ files) (expected.reverse ++ expected)
  queries "siblings" 1
  -- Neither the root nor anything above it is listed.
  ask "file in the root" r #[top] #[true]
  unless (← asked.get).back? == some #[top] do throw (IO.userError "listed the read root")
  let .error _ ← r.ownerModes #[(sources / "absent").toString]
    | throw (IO.userError "accepted a missing file")
  -- The wider request fails here, and the exact one still answers.
  asked.set #[]
  limit.set 3
  ask "fallback" (← reader true) #[files[1]!] #[true]
  queries "fallback" 2
  let single := (hostFiles top (query := query) (modes := some (← IO.mkRef {}))).sourceReader
  asked.set #[]
  ask "root is a file" single #[top] #[true]
  unless (← asked.get) == #[#[top]] do throw (IO.userError "listed the parent of the read root")

/-- Requests that nobody waits for yet are answered in order, also when there
    are more of them than may stay unanswered. A failing helper answers none
    of them wrongly, and later queries still succeed. -/
private def checkPosts (label : String) (exe : System.FilePath) (link : String)
    (complete := false) : IO Unit := do
  let client ← Metadata.Client.new exe 0
  let seen ← IO.mkRef (#[] : Array (Nat × Bool))
  for i in [:6] do
    let path := if i == 4 then link ++ "-absent" else link
    client.post "readlink" #["-n", path] fun reply => do
      let correct := match reply with
        | .ok target => i != 4 && target == "some target".toUTF8
        | .error _ => i == 4
      seen.modify (·.push (i, correct))
  -- At most three replies may be outstanding.
  if complete && (← seen.get).size != 3 then throw (IO.userError s!"{label}: unexpected number of early replies")
  let .ok target ← client.query "readlink" #["-n", link] | throw (IO.userError s!"{label}: query after posts failed")
  unless target == "some target".toUTF8 do throw (IO.userError s!"{label}: wrong reply after posts")
  let replies ← seen.get
  unless replies == (Array.range replies.size).map (·, true) do
    throw (IO.userError s!"{label}: wrong or reordered replies {replies}")
  if complete && replies.size != 6 then throw (IO.userError s!"{label}: missing replies")
  -- Closing with unanswered requests must not wait for them forever.
  for _ in [:3] do client.post "readlink" #["-n", link] fun _ => pure ()
  client.close

def main : IO Unit := IO.FS.withTempDir fun dir => do
  let link := dir / "link"
  let made ← IO.Process.output { cmd := "/bin/sh", args := #["-c", "ln -s 'some target' \"$1\"", "sh", link.toString] }
  unless made.exitCode == 0 do throw (IO.userError "cannot create a symlink")
  let args := #["-n", link.toString]
  let check (label : String) (query : Metadata.Query) : IO Unit := do
    let .ok target ← query "readlink" args | throw (IO.userError s!"{label}: query failed")
    unless target == "some target".toUTF8 do throw (IO.userError s!"{label}: wrong target")
    let .error _ ← query "readlink" #["-n", (dir / "absent").toString]
      | throw (IO.userError s!"{label}: accepted a missing link")
  check "direct" Metadata.direct
  let absent ← Metadata.Client.new (dir / "absent") 0
  check "absent helper" absent.query
  absent.close
  let banner := "printf '\\022\\000\\000\\000\\000\\000\\000\\000nixlean-metadata-1'"
  for (label, body) in fakes banner do
    let exe := dir / label
    IO.FS.writeFile exe s!"#!/bin/sh\n{body}\n"
    IO.setAccessRights exe { user := { read := true, write := true, execution := true } }
    for waiting in [0, 1, 2] do
      let client ← Metadata.Client.new exe waiting
      for _ in [:2] do check label client.query
      client.close
    checkPosts label exe link.toString
  -- A real helper, running the same code as the evaluator's.
  let helper := dir / "helper"
  IO.FS.writeFile helper s!"#!/bin/sh\nexec '{← IO.currentDir}/.lake/build/bin/nixlean' {Metadata.helperFlag}\n"
  IO.setAccessRights helper { user := { read := true, write := true, execution := true } }
  checkPosts "working helper" helper link.toString (complete := true)
  checkPosts "absent helper" (dir / "absent") link.toString
  checkModes dir
  IO.println "Direct metadata and seven helper failures return the same observations"
  IO.println "Requests without a waiting reader are answered in order or not at all"
  IO.println "Remembered modes match direct ones and stay below the read root"
