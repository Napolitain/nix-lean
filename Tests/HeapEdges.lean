import Benchmarks.Retention

open NixLean NixLean.Runtime

private def machine (heap : Array Cell) : Machine :=
  {heap, config := { files := {
    resolve := fun _ _ => pure (.error "unexpected resolution")
    read := fun _ => pure (.error "unexpected read")
    parse := fun _ _ => .error ⟨"internal", "unexpected parse", {}⟩ } }}

private def checkMask (s : Machine) (v : Value) (wanted : List Addr) : IO HeapEdges.Snapshot := do
  let snapshot ← IO.ofExcept (HeapEdges.trace s v)
  let marked := (List.range s.heap.size).filter (fun a => snapshot.marks[a]? == some 1)
  unless marked == wanted && snapshot.withRedirects == wanted.length do
    throw <| IO.userError s!"expected {wanted}, got {marked} with {snapshot.withRedirects} slots"
  return snapshot

/-- Distinguish frame slots from names, sizes, literal integers, set
    identities and coordinates, even when those numbers are valid indices. -/
private def constructors : IO Unit := do
  let env : Env := {
    frames := .param "shadow" 1 (.table (.ofList [("shadow", 2), ("inner", 3)]) .empty .full)
    scopes := [4, 2] }
  let source : Pos := {line := 5, column := 6}
  let cases : List (Cell × List Addr) := [
    (.reserved, []), (.evaluating, []), (.failed ⟨"fixture", "7", source⟩, []),
    (.lookupPath, []), (.unavailable "4", []),
    (.expr env (.int 5), [1,2,3,4]),
    (.namedLambda env (.var "unused") "6", [1,2,3,4]),
    (.call 3 [2,2,4,0], [2,3,4]), (.call1 5 2, [2,5]), (.call2 4 5 2, [2,4,5]),
    (.field 6 "4", [6]),
    (.succeeded (.closure (.simple "x") (.int 6) env source), [1,2,3,4]),
    (.succeeded (.prim "f" 7 [1,3,3]), [1,3]),
    (.succeeded (.attrs (.ofList [("a", 1), ("b", 4)]) (.ofList [("a", source)]) 7), [1,4]),
    (.succeeded (.list #[3,3,5]), [3,5]),
    (.succeeded (.int 7), []), (.succeeded (.float 3.0), []), (.succeeded (.bool true), []),
    (.succeeded .null, []), (.succeeded (.string "5"), []), (.succeeded (.path "/7"), []),
    (.succeeded (.corePath "/6"), [])]
  for (cell, wanted) in cases do
    let h := #[cell] ++ Array.replicate 7 (.succeeded .null)
    let r ← checkMask (machine h) (.list #[0]) (0 :: wanted)
    unless r.fromValue == wanted.length + 1 do throw <| IO.userError "incorrect value roots"

private def stages : IO Unit := do
  let heap : Array Cell := #[
    .succeeded (.list #[1]), .reserved, .succeeded (.attrs (.ofList [("a", 3)])), .field 0 "b",
    .call1 5 5, .succeeded .null, .call2 4 7 3, .expr {scopes := [8]} (.int 0), .lookupPath,
    .reserved, .succeeded (.list #[11,1]), .unavailable "unused", .call1 13 13, .succeeded (.list #[12])]
  let s := {machine heap with
    globals := .ofList [("existing", 2), ("g", 4)]
    imported := .ofList [("existing", 5), ("file", 6)]
    redirects := .ofList [(1,2), (9,10)]}
  let snapshot ← checkMask s (.attrs (.ofList [("x", 0)])) (List.range 12)
  unless [snapshot.fromValue, snapshot.withGlobals, snapshot.withImports, snapshot.withRedirects]
      == [4,6,9,12] do throw <| IO.userError "wrong cumulative root groups"
  let (layout, tags) ← IO.ofExcept (snapshot.scan heap [] fun xs c =>
    (match c with | .call1 .. => "call" | .succeeded _ => "value" | _ => "bad") :: xs)
  unless layout == ⟨1,1,1,2⟩ && tags == ["value", "call"] do
    throw <| IO.userError "outside partition contains the wrong cells"

private def layout : IO Unit := do
  for (n, roots, expected) in ([
      (0, [], ⟨0,0,0,0⟩), (64, [], ⟨0,0,1,64⟩), (64, List.range 64, ⟨1,1,1,0⟩),
      (130, [63,64], ⟨1,2,3,128⟩), (193, [0,1,63,64,65,191,192], ⟨3,4,4,186⟩)]
      : List (Nat × List Addr × HeapEdges.Layout)) do
    let s := machine (Array.replicate n .reserved)
    let snap ← checkMask s (.list roots.toArray) roots
    let (observed, outside) ← IO.ofExcept (snap.scan s.heap 0 fun k _ => k+1)
    unless observed == expected && outside == observed.outside do
      throw <| IO.userError s!"layout at {n} slots gave {repr observed}"

private def failures : IO Unit := do
  let one := machine #[.reserved]
  let bad : List (Machine × Value) := [
    (one, .list #[1]), (machine #[.call1 0 2], .list #[0]),
    ({one with globals := .ofList [("bad", 1)]}, .null),
    ({one with imported := .ofList [("bad", 2)]}, .null),
    ({one with redirects := .ofList [(1,0)]}, .null),
    ({one with redirects := .ofList [(0,3)]}, .list #[0])]
  for (s,v) in bad do
    if let .ok _ := HeapEdges.trace s v then throw <| IO.userError "accepted invalid reachable edge"
  let snap ← checkMask one .null []
  if let .ok _ := snap.scan #[] () (fun _ _ => ()) then throw <| IO.userError "accepted wrong heap size"
  let wrong := {snap with withRedirects := 1}
  if let .ok _ := wrong.scan one.heap () (fun _ _ => ()) then throw <| IO.userError "accepted wrong total"

/-- Independent bounded path enumeration. Every reachable vertex of
    a three-node graph has a simple path of length at most two. -/
private def allSmallGraphs : IO Unit := do
  let vertices := [0,1,2]
  for edges in [:512] do
    let edge := fun i j : Nat => edges.testBit (3*i + j)
    let cells := vertices.map fun i => Cell.succeeded (.list (vertices.filter (edge i)).toArray)
    let s := machine cells.toArray
    for roots in [:8] do
      let starts := vertices.filter roots.testBit
      let wanted := vertices.filter fun j =>
        starts.any fun i => i == j || edge i j || vertices.any fun k => edge i k && edge k j
      discard <| checkMask s (.list starts.toArray) wanted

private def checkHeapEdges : IO Unit := do
  constructors
  stages
  layout
  failures
  allSmallGraphs
  let n := 10000
  let chain := (Array.range n).map fun i => Cell.field ((i+1) % n) "cycle"
  discard <| checkMask (machine chain) (.list #[0]) (List.range n)
  IO.println "heap roots, stored edges, layout, diagnostics, 4096 graph cases and 10000-cycle passed"

#eval checkHeapEdges
