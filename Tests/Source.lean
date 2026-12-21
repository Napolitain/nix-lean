import NixLean.Source.Path
import NixLean.Proofs.SourceArchive
import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson

/-! No ambient filesystem reader. All source objects are provided in memory. -/
open NixLean.Source

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def rejected (reader : Reader) (path : String) (diagnostic : String) : IO Unit := do
  match ← compute reader path with
  | .error msg => require (msg.contains diagnostic) s!"expected {diagnostic}, got {msg}"
  | .ok _ => throw (IO.userError s!"unexpected success for {path}")

private def tests : IO Unit := do
  let calls ← IO.mkRef #[]
  let payload := "abc".toUTF8
  let reader : Reader := Reader.direct fun path budget => do
    calls.modify (·.push path)
    if budget == 0 || budget > maxBytes - Nar.header.size then
      return .error "wrong byte budget"
    return match path with
      | "/payload" => .ok (.regular payload false)
      | "/app" => .ok (.regular payload true)
      | "/empty" => .ok (.directory #[])
      | "/link" => .ok (.symlink "payload".toUTF8)
      | "/tree" => .ok (.directory #["z", "a", "m"])
      | "/tree/a" | "/tree/m" | "/tree/z" => .ok (.regular payload false)
      | _ => .error "denied"
  for path in ["./payload", "/./payload", "/bad/../payload", "/a//payload",
      "/bad\x00/payload", "/" ++ String.ofList (List.replicate 4096 'x') ++ "/payload"] do
    rejected reader path "normalized"
  for path in ["/λ", "/a:b", "/bad name", "/.-foo", "/..-bar",
      "/" ++ String.ofList (List.replicate 212 'x')] do
    rejected reader path "invalid store path name"
  rejected reader "/input.drv" ".drv"
  require (← calls.get).isEmpty "name validation issued a source read"
  for (path, expected) in [
      ("/payload", "/nix/store/159glv31vgjfvwglxxlf9lyxkrxnbh5h-payload"),
      ("/app", "/nix/store/i6lbxls6x3gfaj99h7yii052gv97z7nj-app"),
      ("/empty", "/nix/store/9ljssglw74jabzzsqsl3lim4d5jgh4ya-empty"),
      ("/link", "/nix/store/gqwv48ybwb8y9rpf50qlyjmwvx891pbx-link")] do
    let result ← IO.ofExcept (← compute reader path)
    require (result == expected) s!"unexpected path for {path}"
  require ((← calls.get) == #["/payload", "/app", "/empty", "/link"]) "followed source symlink"
  calls.set #[]
  discard <| IO.ofExcept (← compute reader "/tree")
  require ((← calls.get) == #["/tree", "/tree/a", "/tree/m", "/tree/z"]) "directory ordering"
  rejected reader "/unavailable" "denied"
  rejected (Reader.direct fun _ _ => throw (IO.userError "private details")) "/error" "source reader failed"
  let planned := fun (mode : Bool) => Reader.mk
    (fun path _ => pure (if path == "/tree" then .ok (.directory #["z", "a", "m"])
        else .ok (.pendingMode payload)))
    (fun paths => pure (if paths == #["/tree/a", "/tree/m", "/tree/z"] then
        .ok #[false, mode, true] else .error "wrong mode order"))
  for bit in [false, true] do
    let direct := Reader.direct fun path _ => do
      if path == "/tree" then return .ok (.directory #["m", "z", "a"])
      return .ok (.regular payload (if path == "/tree/m" then bit else path == "/tree/z"))
    let expected ← IO.ofExcept (← archive direct "/tree")
    let actual ← IO.ofExcept (← archive (planned bit) "/tree" expected.size)
    require (expected == actual) "batched permission marker or exact byte limit"
    for cap in [0, Nar.header.size, expected.size - 1, maxAllowedBytes + 1] do
      require (← archive (planned bit) "/tree" cap).toOption.isNone "accepted exceeded limit"
  let invalid := { planned true with ownerModes := fun _ => pure (.ok #[true, false]) }
  rejected invalid "/tree" "metadata count"
  let failing := { planned false with ownerModes := fun _ => throw (IO.userError "sensitive") }
  rejected failing "/tree" "source metadata reader failed"
  let partialReader := { planned true with
    ownerModes := fun paths => pure (if paths == #["/tree/m"] then .ok #[true] else .error "queried excluded path") }
  discard <| IO.ofExcept (← archiveWith partialReader (fun n => pure (n == "/tree/m")) "/tree")
  let fixed := fun node => Reader.direct fun _ _ => pure (.ok node)
  rejected (fixed (.directory #["x", "x"])) "/duplicate" "duplicate"
  rejected (fixed (.directory #["~nix~case~hack~1"])) "/ambiguous" "case-hack"
  rejected (fixed (.directory #["deeper"])) "/long" "depth"
  rejected (fixed (.directory (Array.replicate maxNodes "n"))) "/large" "node limit"
  rejected (fixed (.symlink ByteArray.empty)) "/null" "target"
  rejected (fixed (.symlink "a\x00b".toUTF8)) "/nul" "target"
  for name in ["", ".", "..", "a/b", "a\x00b"] do
    calls.set #[]
    let malicious : Reader := Reader.direct fun path _ => do
      calls.modify (·.push path)
      return .ok (.directory #["a", name])
    rejected malicious "/invalid" "invalid source directory entry"
    require ((← calls.get) == #["/invalid"]) "requested child before name validation"
  require (children #["a", "b"] 1 |>.toOption.isNone) "accepted directory exceeding byte budget"
  for executable in [false, true] do
    let bytes := ByteArray.mk #[255, 0, 1, 0, 2, 128]
    let nar ← IO.ofExcept (← archive (fixed (.regular bytes executable)) "/binary")
    let (observed, next) := Nar.readFields nar 0 (if executable then 9 else 7)
    require (observed == Nar.fileFields bytes executable && next == nar.size) "regular file framing"
    require (Nar.readRegular nar == some (bytes, executable)) "regular file reconstruction"

/-- Test-only interchange format for synthetic objects from Source.py. -/
private structure Entry where
  path : String
  kind : String
  executable : Bool
  bytes : Array Nat
  names : Array String
  deriving Lean.FromJson

private structure Request where
  path : String
  entries : Array Entry
  deriving Lean.FromJson

private def inspect (input : Request) : IO Lean.Json := do
  let reader : Reader := Reader.direct fun path budget => do
    let some entry := input.entries.find? (·.path == path) | return .error "missing fixture"
    if entry.bytes.size > budget || entry.bytes.any (· > 255) then return .error "bad fixture"
    let bytes := ByteArray.mk (entry.bytes.map Nat.toUInt8)
    return match entry.kind with
      | "regular" => .ok (.regular bytes entry.executable)
      | "directory" => .ok (.directory entry.names)
      | "symlink" => .ok (.symlink bytes)
      | _ => .error "bad node kind"
  let nar ← IO.ofExcept (← archive reader input.path)
  let path ← IO.ofExcept (← compute reader input.path)
  return .mkObj [("bytes", Lean.toJson (nar.data.map UInt8.toNat)), ("path", Lean.toJson path)]

def main (args : List String) : IO Unit := do
  tests
  match args with
  | [] => IO.println "source capabilities, diagnostics, archive framing and store paths passed"
  | ["--manifest"] =>
    let json ← IO.ofExcept (Lean.Json.parse (← (← IO.getStdin).readToEnd))
    let inputs : Array Request ← IO.ofExcept (Lean.fromJson? json)
    IO.println (Lean.toJson (← inputs.mapM inspect)).compress
  | _ => throw (IO.userError "expected no arguments or --manifest")
