import NixLean.Runtime.Cache

/-! Native in-process measurement of the verified scalar cache API. -/
open NixLean NixLean.Core NixLean.Cache

private def pool (i : Nat) := s!"pool{i % 4}"

private def query (i : Nat) : Term :=
  let p : Pos := ⟨"service-limits.nix", i + 1, 1⟩
  let lit := fun n : Nat => Term.literal (.int (Int64.ofNat n))
  let workers := Term.var p "workers"
  let rate := Term.var p "workerMiB"
  .let1 "workers" (.binary p .add (.var p (pool i)) (lit (i % 3)))
    (.binary p .add (lit (32 + i)) (.binary p .mul workers
      (.branch p (.binary p .lt workers (lit 6)) rate (.binary p .add rate (lit 16)))))

private def inputs (round : Nat) : Inputs :=
  let value := fun n : Nat => Except.ok (ε := Diagnostic) (Scalar.int (Int64.ofNat n))
  [("workerMiB", value (32 + 8 * (round % 4))), ("revision", value round)] ++
    (List.range 4).map fun i => (pool i, value (2 + (round + i) % 5))

private def edit (xs : Inputs) (key : String) : Inputs :=
  xs.map fun (name, value) =>
    match value with
    | .ok (.int n) => (name, .ok (.int (if name == key then n + 1 else n)))
    | _ => (name, value)

private def readInt (xs : Inputs) (name : String) : IO Int64 := do
  let some (.ok (.int n)) := xs.lookup name | throw <| IO.userError s!"bad input {name}"
  return n

/-- Independent scalar formula and reuse mask, with no calls to the
    evaluator, free-variable collector or cache comparison functions. -/
private def expectations (count : Nat) (old current : Inputs) : IO (List (Int64 × Bool)) := do
  let rate ← readInt current "workerMiB"
  let sameRate := rate == (← readInt old "workerMiB")
  (List.range count).mapM fun i => do
    let base ← readInt current (pool i)
    let samePool := base == (← readInt old (pool i))
    let workers := base + Int64.ofNat (i % 3)
    let expected := Int64.ofNat (32 + i) + workers * (if workers < 6 then rate else rate + 16)
    return (expected, sameRate && samePool)

private inductive Stage where
  | fresh | start | refreshBatch
  deriving BEq

private def Stage.name : Stage → String
  | .fresh => "fresh"
  | .start => "start"
  | .refreshBatch => "refreshBatch"

private structure Request where
  stage : Stage
  terms : List Term
  prior : List Item
  current : Inputs

private inductive Output where
  | values (xs : List Outcome)
  | entries (xs : List Item)

/-- The timed call reads its inputs after the first clock sample and
    publishes the entire strict result before the second. -/
@[noinline] private def dispatch (source : IO.Ref Request) (sink : IO.Ref (Option Output)) :
    IO Unit := do
  let q ← source.get
  let output := match q.stage with
    | .fresh =>
      let env := environment q.current
      Output.values (q.terms.map fun t => Core.eval t env)
    | .start => .entries (Cache.start q.terms q.current)
    | .refreshBatch => .entries (Cache.refreshBatch q.prior q.current)
  sink.set (some output)

private def timeBatch (q : Request) : IO (Nat × Output) := do
  let source ← IO.mkRef q
  let sink ← IO.mkRef (none : Option Output)
  let t ← IO.monoNanosNow
  dispatch source sink
  let elapsed := (← IO.monoNanosNow) - t
  let some output ← sink.get | throw <| IO.userError "missing batch"
  return (elapsed, output)

private def verify (stage : Stage) (expected : List (Int64 × Bool)) (output : Output) :
    IO String := do
  let (values, mask) := match output with
    | .values vs => (vs, none)
    | .entries xs => (answers xs, some (hits xs))
  unless values.length == expected.length && mask.isNone == (stage == .fresh) do
    throw <| IO.userError s!"{stage.name} output shape mismatch"
  for actual in values, (want, _) in expected, i in [:expected.length] do
    let .ok (.int n) := actual | throw <| IO.userError s!"{stage.name} unexpected {repr actual} at {i}"
    unless n == want do throw <| IO.userError s!"{stage.name} output {i} expected {want}, got {n}"
  let some flags := mask | return ""
  unless flags.length == expected.length do throw <| IO.userError "mask length mismatch"
  for hit in flags, (_, reuse) in expected, i in [:expected.length] do
    unless hit == (stage == .refreshBatch && reuse) do
      throw <| IO.userError s!"{stage.name} hit mismatch at {i}"
  return toString (flags.count true)

private def order (round : Nat) (a b c : α) : List α :=
  let rotated := [a, b, c].rotateLeft (round % 3)
  if round % 6 < 3 then rotated else rotated.reverse

def main (args : List String) : IO Unit := do
  let (count, warmups, samples) ← match args with
    | [] => pure (1024, 2, 24)
    | ["--smoke"] => pure (64, 1, 2)
    | _ => throw <| IO.userError "usage: incremental [--smoke]"
  let terms := (List.range count).map query
  let mut rows := #[]
  for round in [:warmups + samples] do
    let old := inputs round
    let prior := Cache.start terms old
    discard <| verify .start (← expectations count old old) (.entries prior)
    -- Across 24 rounds each edited pool sees all six stage permutations.
    let layout := round / 4 + round % 4
    let cases := order layout ("revision", 0, 0) (pool round, 25, 1) ("workerMiB", 100, 2)
    for ((symbol, percent, offset), trial) in cases.zipIdx 1 do
      let current := edit old symbol
      unless (← readInt current symbol) == (← readInt old symbol) + 1 do
        throw <| IO.userError s!"failed to edit {symbol}"
      let expected ← expectations count old current
      unless expected.countP (fun item => !item.2) * 100 == percent * count do
        throw <| IO.userError s!"unexpected invalidation fraction for {symbol}"
      let stages : List Stage := order (layout + offset) .fresh .start .refreshBatch
      for (stage, position) in stages.zipIdx 1 do
        let (ns, result) ← timeBatch ⟨stage, terms, prior, current⟩
        let hits ← verify stage expected result
        if round ≥ warmups then
          let sample := round - warmups + 1
          rows := rows.push <|
            s!"{sample},{trial},{position},{symbol},{percent},{count},{stage.name},{hits},{ns}"
  IO.println "sample,case_order,stage_order,edited_symbol,invalidated_pct,terms,stage,hits,elapsed_ns"
  for row in rows do IO.println row
