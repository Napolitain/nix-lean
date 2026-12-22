import NixLean.CLI.Metadata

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
  IO.println "Direct metadata and seven helper failures return the same observations"
