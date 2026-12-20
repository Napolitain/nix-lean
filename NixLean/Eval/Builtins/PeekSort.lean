/-!
Monadic PeekSort (Munro and Wild, 2018). The comparison order follows
Nix 2.35.6, including a second probe of the middle pair. See docs/SORT.md.
-/
namespace NixLean.PeekSort

variable {α : Type} {m : Type → Type} [Monad m] (before : α → α → m Bool)

private def small (xs : Array α) : m (Array α) := do
  let mut out := xs
  for i in [1:xs.size] do
    for step in [:i] do
      let j := i - step
      if h : j < out.size then
        unless ← before out[j] out[j - 1] do break
        out := out.swap j (j - 1)
  return out

private def merge (left right : Array α) : m (Array α) := do
  let mut out := Array.emptyWithCapacity (left.size + right.size)
  let mut i := 0
  let mut j := 0
  for _ in [:left.size + right.size] do
    let some a := left[i]? | return out ++ right.extract j right.size
    let some b := right[j]? | return out ++ left.extract i left.size
    if ← before b a then
      out := out.push b
      j := j + 1
    else
      out := out.push a
      i := i + 1
  return out

private def middleRun (xs : Array α) (lo mid hi : Nat) (descending : Bool) :
    m (Nat × Nat) := do
  let mut start := mid - 1
  let mut stop := mid
  for _ in [lo:mid - 1] do
    let some x := xs[start]? | break
    let some y := xs[start - 1]? | break
    unless (← before x y) == descending do break
    start := start - 1
  -- The second scan starts at mid, even though we know the direction.
  for _ in [mid:hi] do
    let some x := xs[stop]? | break
    let some y := xs[stop - 1]? | break
    unless (← before x y) == descending do break
    stop := stop + 1
  return (start, stop)

private def flipRun (xs : Array α) (start stop : Nat) : Array α := Id.run do
  let mut out := xs
  for offset in [:(stop - start) / 2] do
    out := out.swapIfInBounds (start + offset) (stop - 1 - offset)
  return out

/-- In each slice, [0, lo) and [hi, size) are known runs. Recursion
    decreases in slice size independently of comparator answers. -/
private def sortRuns (xs : Array α) (lo hi : Nat) : m (Array α) := do
  let n := xs.size
  if h : lo ≥ n ∨ hi = 0 then return xs
  if h : n ≤ 16 then return ← small before xs
  else
    let mid := n / 2
    if h : mid ≤ lo then
      let right ← sortRuns (xs.extract lo n) 1 (hi - lo)
      return ← merge before (xs.extract 0 lo) right
    if h : hi ≤ mid then
      let left ← sortRuns (xs.extract 0 hi) lo (hi - 1)
      return ← merge before left (xs.extract hi n)
    let descending ← before xs[mid] xs[mid - 1]
    let (start, stop) ← middleRun before xs lo mid hi descending
    let data := if descending then flipRun xs start stop else xs
    let splitLeft := mid - start < stop - mid
    let cut := if splitLeft then start else stop
    -- A boundary cut means the middle run covered the whole slice.
    if h : 0 < cut ∧ cut < n then
      let left ← sortRuns (data.extract 0 cut) lo (if splitLeft then cut - 1 else start)
      let right ← sortRuns (data.extract cut n) (if splitLeft then stop - cut else 1) (hi - cut)
      return ← merge before left right
    return data
termination_by xs.size
decreasing_by
  all_goals rw [Array.size_extract]
  all_goals try dsimp only [cut, splitLeft, mid, n] at h
  all_goals omega

def sort (xs : Array α) : m (Array α) := sortRuns before xs 0 xs.size

end NixLean.PeekSort
