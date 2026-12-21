import NixLean.Runtime.ReadCache

/-! Native benchmark over private, generated read-only snapshots.
    Only the fixture writer mutates files, between complete captures. -/
open NixLean NixLean.ReadCache

private inductive Edit where
  | unrelated | pool | shadow | dropPool | rate | dropRate
  deriving BEq

private def Edit.name : Edit → String
  | .unrelated => "unrelated"
  | .pool => "pool"
  | .shadow => "shadow"
  | .dropPool => "drop-pool"
  | .rate => "rate"
  | .dropRate => "drop-rate"

private def Edit.percent : Edit → Nat
  | .unrelated => 0
  | .pool | .shadow | .dropPool => 25
  | .rate | .dropRate => 100

private def poolName (i : Nat) := s!"pool{i % 4}"

private def busy (round i : Nat) : Bool := (round / 4 + i % 4) % 2 == 0
private def wide (round : Nat) : Bool := round % 2 == 0

private def loadText (flag : Bool) := if flag then "busy" else "idle"
private def rateText (flag : Bool) := if flag then "wide" else "slim"

private abbrev Manifest := List (String × String)

private def baseline (round : Nat) : Manifest :=
  [("config/rate", rateText (wide round)), ("config/revision", toString round),
   ("features/enabled", "")] ++
    (List.range 4).map (fun i => ("defaults/" ++ poolName i, loadText (busy round i)))

/-- The shadow case inserts an earlier path with identical text. -/
private def Edit.change (round : Nat) : Edit → String × Option String
  | .unrelated => ("config/revision", some (toString (round+1)))
  | .pool => ("defaults/" ++ poolName round, some (loadText (!(busy round round))))
  | .shadow => ("override/" ++ poolName round, some (loadText (busy round round)))
  | .dropPool => ("defaults/" ++ poolName round, none)
  | .rate => ("config/rate", some (rateText (!(wide round))))
  | .dropRate => ("config/rate", none)

private def folders := ["config", "defaults", "features", "override"]

private structure Image where
  files : Manifest
  listings : List (String × Listing)

/-- The generated directories contain only regular UTF-8 files. Capture
    listings in lexical order, and read every byte once per snapshot. -/
private def capture (root : System.FilePath) : IO Image := do
  let mut files := #[]
  let mut listings := #[]
  for folder in folders do
    let entries := (← (root / folder).readDir).qsort (·.fileName < ·.fileName)
    let mut listing := #[]
    for entry in entries do
      unless (← entry.path.metadata).type == .file do
        throw <| IO.userError "unexpected fixture object"
      files := files.push (folder ++ "/" ++ entry.fileName, ← IO.FS.readFile entry.path)
      listing := listing.push (entry.fileName, Kind.regular)
    listings := listings.push (folder, listing.toList)
  return ⟨files.toList, listings.toList⟩

private def policy : Policy :=
  ⟨.pureEval, "/config", ["/override", "/defaults"], some "generated", some "read-only-v1", 1⟩

private def world (image : Image) : World :=
  let objects := image.files.map (fun (path, text) => ("/" ++ path, Object.file text)) ++
    image.listings.map (fun (path, entries) => ("/" ++ path, Object.directory entries))
  { policy
    resolve := fun path => if (objects.lookup path).isSome then .target path else .missing
    read := fun path => (objects.lookup path).getD .unavailable }

/-- Return both strict results before the clock stops, including construction
    of the immutable world used by all three evaluator stages. -/
@[noinline] private def captureWorld (root : System.FilePath) : IO (Image × World) := do
  let image ← capture root
  return (image, world image)

private def checkImage (image : Image) (expected : Manifest) : IO Unit := do
  let sorted := expected.mergeSort (fun a b => decide (a.1 ≤ b.1))
  unless image.files == sorted do throw <| IO.userError "incorrect file contents or names"
  for folder in folders do
    let listing := sorted.filterMap fun (name, _) =>
      if name.startsWith (folder ++ "/") then
        some ((name.drop (folder.length+1)).toString, Kind.regular)
      else none
    unless image.listings.lookup folder = some listing do
      throw <| IO.userError s!"incorrect directory snapshot for {folder}"

private def site (i col : Nat) : Pos := ⟨"service.nix", i+1, col⟩

/-- Each service uses a searched file, a cwd-relative file and one
    directory entry. Repeated references pass through a lexical binder. -/
private def query (i : Nat) : Query :=
  let p := site i 1
  let n := fun x : Nat => Core.Term.literal (.int (Int64.ofNat x))
  let is := fun name text => Core.Term.binary p .eq (.var p name) (.literal (.str text))
  let x := Core.Term.var p "workers"
  let workers := Core.Term.binary p .add (n (i%3)) (.branch p (is "load" "busy") (n 5) (n 2))
  let rate := Core.Term.branch p (is "rate" "wide") (n 48) (n 32)
  let cost := Core.Term.branch p (.binary p .lt x (n 6)) rate (.binary p .add rate (n 16))
  let bonus := Core.Term.branch p (is "feature" "regular") (n 8) (n 0)
  let term := Core.Term.let1 "workers" workers (.binary p .add (.binary p .add (n (32+i)) bonus)
    (.binary p .mul x cost))
  ⟨term, [
    ("load", ⟨.search (poolName i), .readFile, site i 9⟩),
    ("rate", ⟨.direct "rate", .readFile, site i 19⟩),
    ("feature", ⟨.direct "/features", .entryKind "enabled", site i 31⟩)]⟩

/-- An independent arithmetic formula, including exact expected errors.
    It does not evaluate a term or query the snapshot or cache code. -/
private def expected (round i : Nat) (edit : Edit) : Core.Outcome :=
  let changed := i % 4 == round % 4
  if edit == .dropPool && changed then
    .error ⟨"search", s!"file '{poolName i}' was not found in the search path", site i 9⟩
  else if edit == .dropRate then
    .error ⟨"io", "file not found: rate", site i 19⟩
  else
    let workers := (if busy round i != (edit == .pool && changed) then 5 else 2) + (i % 3)
    let rate := if wide round != (edit == .rate) then 48 else 32
    .ok (.int (Int64.ofNat (40 + i + workers * (rate + if workers < 6 then 0 else 16))))

private def reusable (round i : Nat) : Edit → Bool
  | .unrelated => true
  | .pool | .shadow | .dropPool => i % 4 != round % 4
  | .rate | .dropRate => false

private inductive Stage where
  | fresh | start | refreshBatch
  deriving BEq

private def Stage.name : Stage → String
  | .fresh => "fresh"
  | .start => "start"
  | .refreshBatch => "refreshBatch"

private structure Request where
  stage : Stage
  queries : List Query
  prior : List Item
  current : World

private inductive Result where
  | direct (values : List Core.Outcome)
  | cached (items : List Item)

/-- Fetch the request and publish the strict result between clock reads. -/
@[noinline] private def runTimed (src : IO.Ref Request) (dst : IO.Ref (Option Result)) : IO Unit := do
  let q ← src.get
  let result := match q.stage with
    | .fresh => Result.direct (q.queries.map (fresh · q.current))
    | .start => .cached (start q.queries q.current)
    | .refreshBatch => .cached (refreshBatch q.prior q.current)
  dst.set (some result)

private def timeBatch (q : Request) : IO (Nat × Result) := do
  let src ← IO.mkRef q
  let dst ← IO.mkRef (none : Option Result)
  let t ← IO.monoNanosNow
  runTimed src dst
  let ns := (← IO.monoNanosNow) - t
  let some result ← dst.get | throw <| IO.userError "missing timed output"
  return (ns, result)

private def equal : Core.Outcome → Core.Outcome → Bool
  | .ok x, .ok y => decide (x = y)
  | .error a, .error b => a.category == b.category && a.message == b.message && a.pos == b.pos
  | _, _ => false

private def verify (round count : Nat) (edit : Edit) (stage : Stage) (result : Result) :
    IO (String × Nat) := do
  let (values, mask) := match result with
    | .direct xs => (xs, none)
    | .cached items => (answers items, some (hits items))
  unless values.length == count && mask.isNone == (stage == .fresh) do
    throw <| IO.userError "incorrect result shape"
  let mut errors := 0
  for value in values, i in [:count] do
    let want := expected round i edit
    unless equal value want do
      throw <| IO.userError s!"{stage.name} {edit.name} query {i} expected {repr want}, got {repr value}"
    if let .error _ := value then errors := errors+1
  let some flags := mask | return ("", errors)
  unless flags.length == count do throw <| IO.userError "incorrect mask length"
  for flag in flags, i in [:count] do
    unless flag == (stage == .refreshBatch && reusable round i edit) do
      throw <| IO.userError s!"{stage.name} {edit.name} unexpected hit flag at {i}"
  if stage == .refreshBatch && flags.count false * 100 != edit.percent * count then
    throw <| IO.userError "incorrect total invalidation fraction"
  return (toString (flags.count true), errors)

private def write (root : System.FilePath) (name : String) : Option String → IO Unit
  | some text => IO.FS.writeFile (root / name) text
  | none => IO.FS.removeFile (root / name)

private def stages (index : Nat) : List Stage :=
  let rotated := [Stage.fresh, .start, .refreshBatch].rotateLeft (index % 3)
  if index % 6 < 3 then rotated else rotated.reverse

private def runRound (round warmups count : Nat) (qs : List Query) : IO (Array String) :=
  IO.FS.withTempDir fun root => do
    let base := baseline round
    for folder in folders do IO.FS.createDir (root / folder)
    for (name, text) in base do write root name (some text)
    let initial ← capture root
    checkImage initial base
    let prior := start qs (world initial)
    discard <| verify round count .unrelated .start (.cached prior)
    let mut rows := #[]
    let layout := round / 4 + round % 4
    let edits := [Edit.unrelated, .pool, .shadow, .dropPool, .rate, .dropRate]
    for ((edit, offset), trial) in ((edits.zipIdx).rotateLeft (layout % 6)).zipIdx 1 do
      let (name, after) := edit.change round
      let before := base.lookup name
      if before == after then throw <| IO.userError "expected a real file edit"
      let rest := base.filter (·.1 != name)
      let manifest := match after with
        | none => rest
        | some text => (name, text) :: rest
      write root name after
      let t ← IO.monoNanosNow
      let (image, current) ← captureWorld root
      let snapshotNs := (← IO.monoNanosNow) - t
      checkImage image manifest
      for (stage, position) in (stages (layout + offset)).zipIdx 1 do
        let (ns, result) ← timeBatch ⟨stage, qs, prior, current⟩
        let (reused, errors) ← verify round count edit stage result
        if round ≥ warmups then
          let sample := round-warmups+1
          rows := rows.push (s!"{sample},{trial},{position},{edit.name},{name},{edit.percent}," ++
            s!"{count},{stage.name},{reused},{errors},{snapshotNs},{ns}")
      write root name before
      checkImage (← capture root) base
    return rows

def main (args : List String) : IO Unit := do
  let (count, warmups, samples) ← match args with
    | [] => pure (1024, 2, 24)
    | ["--smoke"] => pure (64, 1, 2)
    | _ => throw <| IO.userError "usage: read-cache [--smoke]"
  let qs := (List.range count).map query
  let mut rows := #[]
  for round in [:warmups+samples] do
    rows := rows ++ (← runRound round warmups count qs)
  IO.println ("sample,case_order,stage_order,edit,changed_path,invalidated_pct,terms,stage," ++
    "hits,failures,snapshot_ns,elapsed_ns")
  for row in rows do IO.println row
