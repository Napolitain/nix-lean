import NixLean.Runtime.Cache

open NixLean NixLean.Core NixLean.Cache

private def p : Pos := ⟨"input.nix", 3, 5⟩
private def x := Term.var p "x"
private def y := Term.var p "y"
private def z := Term.var p "z"
private def sum := Term.binary p .add x y
private def twice := Term.binary p .add x x
private def shadow := Term.let1 "x" (.literal (.int 40)) (.binary p .add x y)
private def outer := Term.let1 "x" x (.binary p .add x (.literal (.int 1)))
private def conditional := Term.branch p (.var p "choose") x y
private def division := Term.binary p .div (.literal (.int 42)) x

private def int (n : Int64) : Outcome := .ok (.int n)
private def missing (name : String) : Outcome :=
  .error ⟨"undefined", s!"undefined variable '{name}'", p⟩

private def inputs (a b : Int64) : Inputs := [("x", int a), ("y", int b)]

/-- Check expectations separately from the executable cache guard. -/
private def equal : Outcome → Outcome → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a.category == b.category && a.message == b.message && a.pos == b.pos
  | _, _ => false

private def expect (label : String) (term : Term) (prior : Option (Entry term))
    (current : Inputs) (hit : Bool) (answer : Outcome) : IO (Entry term) := do
  let step := refresh term prior current
  let fresh := eval term (environment current)
  unless step.hit == hit && equal step.entry.answer answer && equal step.entry.answer fresh do
    throw <| IO.userError s!"{label}: expected hit={hit} {repr answer}, got hit={step.hit} {repr step.entry.answer}, fresh={repr fresh}"
  return step.entry

private def examples : IO Unit := do
  let old := inputs 20 22
  let initial ← expect "cold" sum none old false (int 42)
  let unrelated : Inputs := [("y", int 22), ("unused", .error ⟨"throw", "unused", p⟩), ("x", int 20)]
  let retained ← expect "unrelated edit and reorder" sum (some initial) unrelated true (int 42)
  let updated ← expect "changed free variable" sum (some retained) (inputs 21 22) false (int 43)
  discard <| expect "updated entry reused" sum (some updated) (inputs 21 22) true (int 43)
  discard <| expect "changed operands, same result" sum (some initial) (inputs 21 21) false (int 42)
  let dup ← expect "first visible x wins" twice none (old ++ [("x", int 1)]) false (int 40)
  unless dup.saved.map Prod.fst == ["x"] do throw <| IO.userError "duplicate dependency"
  discard <| expect "hidden input edit" twice (some dup) (old ++ [("x", int 2)]) true (int 40)
  discard <| expect "visible input changed" twice (some dup) (("x", int 2) :: old) false (int 4)
  let inner := create shadow old
  unless inner.saved.map Prod.fst == ["y"] do throw <| IO.userError "lexical shadowing"
  discard <| expect "bound name edited" shadow (some inner) (inputs 999 22) true (int 62)
  discard <| expect "outer name in RHS" outer (some (create outer old)) (inputs 999 22) false (int 1000)
  let absent ← expect "absent" z none old false (missing "z")
  discard <| expect "still absent" z (some absent) [] true (missing "z")
  let explicit ← expect "explicit same error" z (some absent) [("z", missing "z")] false (missing "z")
  discard <| expect "removed binding" z (some explicit) [] false (missing "z")
  discard <| expect "absent becomes present" z (some absent) [("z", .ok .null)] false (.ok .null)
  let fail : Diagnostic := ⟨"throw", "bad", p⟩
  let bad : Outcome := .error fail
  let cached := create x [("x", bad)]
  discard <| expect "cached failure" x (some cached) [("x", bad)] true bad
  for err in [{fail with category := "abort"}, {fail with message := "changed"},
      {fail with pos := {p with source := "other.nix"}}, {fail with pos := {p with line := 4}},
      {fail with pos := {p with column := 6}}] do
    discard <| expect "edited diagnostic" x (some cached) [("x", .error err)] false (.error err)
  let byZero : Outcome := .error ⟨"division", "division by zero", p⟩
  let failed ← expect "arithmetic failure" division none (inputs 0 2) false byZero
  discard <| expect "stable arithmetic failure" division (some failed) (inputs 0 3) true byZero
  discard <| expect "failure repaired" division (some failed) (inputs 2 3) false (int 21)
  let safe : Inputs := [("choose", .ok (.bool true)), ("x", int 42), ("y", bad)]
  let skipped ← expect "unused failure" conditional none safe false (int 42)
  let edited := ("y", int 99) :: safe
  discard <| expect "conservative dead-arm miss" conditional (some skipped) edited false (int 42)
  let chosen := ("choose", .ok (.bool false)) :: safe
  discard <| expect "changed demand" conditional (some skipped) chosen false bad

private def checkBatch (items : List Item) (mask : List Bool) (expected : List Outcome) : IO Unit := do
  unless hits items == mask && (answers items).length == expected.length &&
      ((answers items).zip expected).all (fun (a, b) => equal a b) do
    throw <| IO.userError s!"batch got {hits items} and {repr (answers items)}"

private def selective : IO Unit := do
  let first := start [sum, twice, y, shadow, z] (inputs 20 22)
  checkBatch first [false, false, false, false, false]
    [int 42, int 40, int 22, int 62, missing "z"]
  let second := refreshBatch first (inputs 21 22)
  checkBatch second [false, false, true, true, true]
    [int 43, int 42, int 22, int 62, missing "z"]
  let present : Inputs := ("z", .ok (.str "λ")) :: inputs 21 22
  let third := refreshBatch second present
  checkBatch third [true, true, true, true, false]
    [int 43, int 42, int 22, int 62, .ok (.str "λ")]
  checkBatch (refreshBatch third present) [true, true, true, true, true] (answers third)

/-- Cross-check all ordered input changes against fresh execution. Derive
    expected hits from Term.free on names in either environment, without
    consulting the cache's computed support or its comparison routine. -/
private def matrix : IO Nat := do
  let worlds : List Inputs := [[], inputs 20 22, inputs 21 22, inputs 20 23, inputs 0 22,
    inputs 1 0, [("x", .ok .null)], [("x", .ok (.str "λ"))], [("x", missing "x")],
    [("x", int 1), ("x", int 0)], ("choose", .ok (.bool true)) :: inputs 20 22,
    ("choose", .ok (.bool false)) :: inputs 20 22]
  let terms := [x, y, z, sum, twice, shadow, outer, conditional, division,
    .literal .null, .fail ⟨"abort", "stopped", p⟩, .unary p .neg x]
  let mut count := 0
  for t in terms do
    for old in worlds do
      let cache := create t old
      for new in worlds do
        let hit := (old ++ new).all fun (name, _) =>
          !t.free name || match old.lookup name, new.lookup name with
            | none, none => true
            | some a, some b => equal a b
            | _, _ => false
        let step := refresh t (some cache) new
        unless step.hit == hit && equal step.entry.answer (eval t (environment new)) do
          throw <| IO.userError s!"matrix discrepancy on {repr t} {repr old} -> {repr new}"
        count := count + 1
  return count

def main : IO Unit := do
  examples
  selective
  IO.println s!"cache checks passed, including four batches and {← matrix} ordered transitions"
