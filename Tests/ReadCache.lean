import NixLean.Runtime.ReadCache

open NixLean NixLean.ReadCache

private def p : Pos := ⟨"request.nix", 7, 9⟩

private def policy : Policy :=
  ⟨.pureEval, "/src", ["/first", "/last"], some "fixture", some "v1", 1⟩

private def source (location : Location) (op : Operation := .readFile) : Probe :=
  ⟨location, op, p⟩

private def one (location : Location) (op : Operation := .readFile) : Query :=
  ⟨.var p "x", [("x", source location op)]⟩

private def direct := one (.direct "data")
private def search := one (.search "name")
private def winner := one (.search "name") .resolvedPath
private def existsFile := one (.direct "data") .pathExists
private def directory := one (.direct "/dir") .directorySize
private def feature := one (.direct "/dir") (.entryKind "a")

private def unused : Query :=
  ⟨.branch p (.literal (.bool true)) (.literal (.int 42)) (.var p "x"), direct.bindings⟩

private def hidden : Query :=
  ⟨.let1 "x" (.literal (.int 7)) (.var p "x"), direct.bindings⟩

private def alias : Query :=
  ⟨.var p "x", direct.bindings ++ search.bindings⟩

private def outer : Query :=
  ⟨.let1 "x" (.var p "x") (.var p "x"), direct.bindings⟩

private def combined : Query :=
  ⟨.binary p .add (.var p "first") (.var p "second"),
    [("first", source (.direct "data")), ("second", source (.search "name"))]⟩

private def base : World :=
  { policy
    resolve := fun path => match path with
      | "/src/data" | "/other/data" => .target "/obj/a"
      | "/dir" => .target "/obj/dir"
      | "/last/name" => .target "/obj/b"
      | _ => .missing
    read := fun id => match id with
      | "/obj/a" | "/obj/twin" => .file "λ"
      | "/obj/b" => .file "tail"
      | "/obj/dir" => .directory [("a", .regular), ("b", .symlink)]
      | _ => .unavailable }

private def pathEdit (w : World) (path : String) (resolution : Resolution) : World :=
  { w with resolve := fun candidate => if path == candidate then resolution else w.resolve candidate }

private def objectEdit (w : World) (id : String) (value : Object) : World :=
  { w with read := fun candidate => if id == candidate then value else w.read candidate }

private def altered (config : Policy) : World := {base with policy := config}

private def shadow := pathEdit base "/first/name" (.target "/obj/b")
private def other := objectEdit base "/obj/a" (.file "β")
private def missing := pathEdit base "/src/data" .missing
private def retarget := pathEdit base "/src/data" (.target "/obj/twin")
private def denied := pathEdit base "/first/name" (.failed "denied")
private def unobserved := pathEdit base "/src/data" .unavailable
private def unknownFile := objectEdit base "/obj/a" .unavailable
private def failRead := objectEdit base "/obj/a" (.failed "read denied")
private def noWinner := pathEdit base "/last/name" .missing
private def newKind := objectEdit base "/obj/dir" (.directory [("a", .directory), ("b", .symlink)])
private def renamed := objectEdit base "/obj/dir" (.directory [("a", .regular), ("c", .symlink)])
private def shorter := objectEdit base "/obj/dir" (.directory [("a", .regular)])

private def equal : Core.Outcome → Core.Outcome → Bool
  | .ok x, .ok y => decide (x = y)
  | .error a, .error b => a.category == b.category && a.message == b.message && a.pos == b.pos
  | _, _ => false

private def expect (label : String) (q : Query) (old current : World) (hit : Bool)
    (answer : Core.Outcome) : IO Unit := do
  let entry := create q old
  let actual := refresh q (some entry) current
  unless actual.hit == hit && equal actual.entry.data.answer answer && equal (fresh q current) answer do
    throw <| IO.userError s!"{label}, expected hit={hit} {repr answer}, got {actual.hit} {repr actual.entry.data.answer}"

private def examples : IO Unit := do
  expect "unchanged" direct base base true (.ok (.str "λ"))
  expect "same-size content edit" direct base other false (.ok (.str "β"))
  expect "same text, new target" direct base retarget false (.ok (.str "λ"))
  expect "absolute alias" (one (.direct "/other/data")) base other false (.ok (.str "β"))
  expect "remove" direct base missing false (.error ⟨"io", "file not found: data", p⟩)
  expect "missing reused" direct missing missing true (.error ⟨"io", "file not found: data", p⟩)
  expect "restore" direct missing base false (.ok (.str "λ"))
  expect "exists" existsFile base missing false (.ok (.bool false))
  expect "resolution succeeds, read denied" existsFile base failRead false (.ok (.bool true))
  expect "read denial" direct base failRead false (.error ⟨"io", "read denied", p⟩)
  expect "stable denial" direct failRead failRead true (.error ⟨"io", "read denied", p⟩)
  expect "unavailable file" direct unknownFile unknownFile false
    (.error ⟨"unsupported", "incomplete read-only snapshot", p⟩)
  expect "unavailable path" direct unobserved unobserved false
    (.error ⟨"unsupported", "incomplete read-only snapshot", p⟩)
  expect "NUL" direct base (objectEdit base "/obj/a" (.file "a\x00b")) false
    (.error ⟨"serialization", "Nix strings cannot contain NUL bytes", p⟩)
  expect "earlier missing becomes the winner" search base shadow false (.ok (.str "tail"))
  expect "earlier failure stops search" search base denied false (.error ⟨"io", "denied", p⟩)
  expect "failure reused" search denied denied true (.error ⟨"io", "denied", p⟩)
  expect "no winner" search base noWinner false
    (.error ⟨"search", "file 'name' was not found in the search path", p⟩)
  expect "resolved winner" winner base shadow false (.ok (.str "/obj/b"))
  expect "lower priority path hidden" search shadow (pathEdit shadow "/last/name" .missing)
    true (.ok (.str "tail"))
  expect "lookup order" search base (altered {policy with roots := policy.roots.reverse})
    false (.ok (.str "tail"))
  expect "directory kind only" directory base newKind false (.ok (.int 2))
  expect "directory member type" feature base newKind false (.ok (.str "directory"))
  expect "other name changed" feature base renamed false (.ok (.str "regular"))
  expect "listing shrank" directory base shorter false (.ok (.int 1))
  expect "missing member" (one (.direct "/dir") (.entryKind "c")) renamed base false (.ok .null)
  expect "directory as file" (one (.direct "/dir")) base base true
    (.error ⟨"io", "is a directory: /obj/dir", p⟩)
  expect "file as directory" (one (.direct "data") .directorySize) base base true
    (.error ⟨"io", "not a directory: /obj/a", p⟩)
  expect "dead branch" unused base unobserved false (.ok (.int 42))
  expect "shadowed binder" hidden base other true (.ok (.int 7))
  expect "outer RHS" outer base other false (.ok (.str "β"))
  expect "first binding wins" alias base shadow true (.ok (.str "λ"))
  expect "two inputs" combined base other false (.ok (.str "βtail"))
  for config in [{policy with profile := .explicitInputs}, {policy with provider := some "different"},
      {policy with builtinRevision := some "v2"}, {policy with cwd := "/other"}] do
    expect "policy invalidation" direct base (altered config) false (.ok (.str "λ"))
  for config in [{policy with provider := none}, {policy with provider := some ""},
      {policy with builtinRevision := none}, {policy with builtinRevision := some ""},
      {policy with schema := 2}] do
    expect "unknown provenance" direct (altered config) (altered config) false (.ok (.str "λ"))

private def provenance : IO Unit := do
  let original := create direct base
  let data := original.data
  let saved := data.saved
  let legitimate := refreshCandidate direct (some original) data base
  unless legitimate.hit do throw <| IO.userError "trusted input rejected"
  let unverified := refreshCandidate direct none data base
  unless !unverified.hit && equal unverified.entry.data.answer data.answer do
    throw <| IO.userError "unknown origin reused"
  let stale := refreshCandidate direct (some original) data other
  unless !stale.hit && equal stale.entry.data.answer (.ok (.str "β")) do
    throw <| IO.userError "stale entry reused"
  for alteredData in [
      {data with answer := .ok (.str "other")},
      {data with answer := .error ⟨"io", "denied", p⟩},
      {data with saved := {saved with facts := []}},
      {data with saved := {saved with facts := saved.facts ++ saved.facts}},
      {data with saved := {saved with facts := [("/other/data", .found "/obj/a" (.file "λ"))]}},
      {data with saved := {saved with policy := {policy with schema := 2}}}] do
    let r := refreshCandidate direct (some original) alteredData base
    unless !r.hit && equal r.entry.data.answer data.answer do
      throw <| IO.userError "corrupt record accepted"
  let err := create direct missing
  let changed := {err.data with answer := .error ⟨"io", "file not found: data", {p with column := 10}⟩}
  let r := refreshCandidate direct (some err) changed missing
  unless !r.hit && equal r.entry.data.answer err.data.answer do
    throw <| IO.userError "wrong diagnostic location accepted"

/-- Independent test plan with manually enumerated paths. The matrix
    never asks the cache to predict its own dependency set or hit mask. -/
private inductive Support where
  | direct | search | dir | both | empty

private def paths (w : World) (support : Support) : List String :=
  let exact := [w.policy.cwd ++ "/data"]
  let ordered := w.policy.roots.map (· ++ "/name")
  let tried := match ordered with
    | first :: _ => if w.resolve first = .missing then ordered else [first]
    | [] => []
  match support with
  | .direct => exact
  | .search => tried
  | .both => exact ++ tried
  | .dir => ["/dir"]
  | .empty => []

private def predicted (old new : World) (support : Support) : Bool :=
  let identified := fun (s : Option String) => (s.getD "") != ""
  old.policy.schema == 1 && identified old.policy.provider && identified old.policy.builtinRevision &&
  decide (old.policy = new.policy) && (paths old support).all fun path =>
    match old.resolve path, new.resolve path with
    | .missing, .missing => true
    | .failed a, .failed b => a == b
    | .target a, .target b =>
      a == b && decide (old.read a ≠ .unavailable) && decide (old.read a = new.read b)
    | _, _ => false

private def matrix : IO Nat := do
  let worlds := [base, shadow, other, missing, retarget, denied, unobserved, unknownFile, failRead,
    noWinner, newKind, renamed, shorter, pathEdit shadow "/last/name" .missing,
    pathEdit base "/first/name" (.target "/obj/a"), pathEdit base "/first/name" .unavailable,
    altered {policy with roots := policy.roots.reverse}, altered {policy with cwd := "/other"},
    altered {policy with builtinRevision := some "v2"}, altered {policy with provider := none},
    altered {policy with profile := .explicitInputs}, altered {policy with schema := 0}]
  let plans : List (Query × Support) := [(direct, .direct), (existsFile, .direct), (search, .search),
    (winner, .search), (directory, .dir), (feature, .dir), (combined, .both), (hidden, .empty),
    (unused, .direct), (alias, .direct), (outer, .direct), (⟨.var p "absent", []⟩, .empty)]
  let queries := plans.map Prod.fst
  let mut checked := 0
  for old in worlds do
    let cold := start queries old
    if (hits cold).contains true then throw <| IO.userError "cold hit"
    for current in worlds do
      let warm := refreshBatch cold current
      let values := answers warm
      let mask := hits warm
      unless values.length == plans.length && mask.length == plans.length do
        throw <| IO.userError "batch shape"
      for (q, support) in plans, value in values, hit in mask do
        unless equal value (fresh q current) && hit == predicted old current support do
          throw <| IO.userError s!"ordered transition {checked} failed for {repr q}"
        checked := checked+1
  return checked

def main : IO Unit := do
  examples
  provenance
  IO.println s!"read-only cache examples, provenance checks and {← matrix} ordered transitions passed"
