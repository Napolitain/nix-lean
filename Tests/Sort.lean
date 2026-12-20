import NixLean.Eval.Builtins.PeekSort

open NixLean

private abbrev Calls := Array (Nat × Nat)

private def record (x y : Nat) : StateM Calls Bool := do
  modify (·.push (x, y))
  return x < y

private def checkCalls (xs : Array Nat) (expected : Calls) : IO Unit := do
  let (sorted, calls) := (PeekSort.sort record xs).run #[]
  unless sorted.toList == xs.toList.mergeSort do
    throw <| IO.userError s!"bad result {sorted} for {xs}"
  unless calls == expected do
    throw <| IO.userError s!"unexpected comparisons on {xs}: {calls}"

private def reject (x y : Nat) (a b : Nat) : Except String Bool :=
  if a == x && b == y then .error "reached" else .ok (a < b)

def main : IO Unit := do
  checkCalls #[] #[]
  checkCalls #[0] #[]
  checkCalls #[1, 0] #[(0, 1)]
  checkCalls #[1, 2, 3] #[(2, 1), (3, 2)]
  checkCalls #[3, 2, 1] #[(2, 3), (1, 3), (1, 2)]
  let .ok #[1, 2, 3] := PeekSort.sort (reject 3 1) #[1, 2, 3]
    | throw <| IO.userError "forced an unused comparison"
  let .error "reached" := PeekSort.sort (reject 1 3) #[3, 2, 1]
    | throw <| IO.userError "dropped an observable error"

  let adjacent := fun i => (i + 1, i)
  checkCalls (Array.range 16) ((Array.range 15).map adjacent)
  checkCalls (Array.range 17)
    (((Array.range 8).reverse ++ (Array.range 9).map (· + 7)).map adjacent)
  checkCalls (Array.range 17).reverse
    #[(8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (14, 15), (15, 16),
      (8, 9), (7, 8), (6, 7), (5, 6), (4, 5), (3, 4), (2, 3), (1, 2), (0, 1)]
  let runs := #[8, 9, 10, 11, 12, 13, 14, 15, 16] ++ Array.range 8
  checkCalls runs
    #[(16, 15), (15, 14), (14, 13), (13, 12), (12, 11), (11, 10), (10, 9), (9, 8),
      (16, 15), (0, 16), (1, 0), (2, 1), (3, 2), (4, 3), (5, 4), (6, 5), (7, 6),
      (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8)]

  let .error "reached" := PeekSort.sort (reject 0 8) runs
    | throw <| IO.userError "dropped an error during merge"

  -- The original index identifies each element when the comparison keys tie.
  for n in [15, 16, 17, 33, 65, 257] do
    let xs := Array.range n
    let key := fun i : Nat => (i * 13 + 5) % 7
    let stable := (List.range 7).flatMap fun k => xs.toList.filter (fun i => key i == k)
    let ordered := Id.run <| PeekSort.sort (fun a b => pure (decide (key a < key b))) xs
    unless ordered.toList == stable do throw <| IO.userError s!"unstable result for {n} keys"
    let broken := Id.run <| PeekSort.sort (fun a b => pure (key a == key b)) xs
    unless broken.toList.mergeSort == xs.toList do
      throw <| IO.userError s!"lost elements with a reflexive comparator at size {n}"
  IO.println "sort schedules, demand, stability and permutation checks passed"
