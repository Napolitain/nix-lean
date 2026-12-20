# Observable comparisons in `builtins.sort`

A comparator can force a thunk, emit a trace or throw. Its call sequence can
change the result even when two sorting algorithms agree on ordinary lists.
This expression evaluates to `[ 1 2 3 ]` on Nix 2.35.6.

```nix
builtins.sort (x: y: if x == 3 && y == 1 then throw "extra" else x < y)
  [ 1 2 3 ]
```

The only calls are `(2, 1)` and `(3, 2)`. A bottom-up merge that compares
`(3, 1)` would force the throw. Reversing the input gives a useful negative
test. The calls become `(2, 3)`, `(1, 3)` and `(1, 2)`, so a comparator that
throws on `(1, 3)` must fail at the second comparison.

## Compatibility choices

[NixLean's builtin](../NixLean/Eval/Builtins/Lists.lean) follows
[Nix 2.35.6's argument demand](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/primops.cc#L4090).
An empty list skips the comparator entirely. Otherwise the evaluator checks
the function, then forces each element to weak head normal form in input
order before sorting. The sorter moves heap addresses, preserving sharing.
Comparator calls run in the evaluator and propagate errors immediately.

The [Lean sorter](../NixLean/Eval/Builtins/PeekSort.lean) implements the
[PeekSort algorithm of J. Ian Munro and Sebastian Wild](https://www.wild-inter.net/publications/munro-wild-2018).
The compatibility target is the comparison order of
[Nix 2.35.6's sort.hh](https://github.com/NixOS/nix/blob/2.35.6/src/libutil/include/nix/util/sort.hh),
which credits Sebastian Wild's MIT-licensed reference implementation.
NixLean independently implements this schedule with monadic comparisons,
array slices and a fresh result for each merge.

* A fully known run needs no comparisons. Other slices of at most 16 elements
  use insertion sort, comparing each new element with its predecessor.
* Larger slices reuse known edge runs. For an unknown midpoint, probe the
  middle pair, scan to the left, then begin the right scan by **probing the
  same pair again**. Reverse a strictly descending run. Split at the nearer
  run boundary, choosing the right boundary on a tie.
* Sort the left slice before the right. During a merge compare the right
  head against the left and take the left when the comparator returns false.
  Equal keys retain their original order under a strict weak ordering.

## Checks and limits

```sh
lake build nixlean
lake env lean -DwarningAsError=true --run Tests/Sort.lean
python3 Tests/Sharing.py --strict --case sort.
```

[Direct tests](../Tests/Sort.lean) check exact schedules around the cutoff,
failure demand, stable ordering of tagged elements and a permutation check
with a reflexive comparator. The [differential probes](../Tests/Sharing.py)
compare values, traces and failures against the pinned evaluator.

Lean checks decreasing slice sizes for every recursive call. The loops
are bounded independently of comparator answers. A user comparator can
still diverge or exhaust resources. Stability, permutation preservation and
matching the upstream schedule have executable tests only. A different Nix
version may choose a different order of calls.
