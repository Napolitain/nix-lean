# Exact extraction of reachable derivations

The [Lean proof](../NixLean/Proofs/Graph.lean) covers the production
[`Store.reachable`](../NixLean/Store/Graph.lean) for **every** finite
plan table and root string. The table can include cycles, shared
dependencies, unrelated plans and unresolved references.

## What counts as a dependency

`Reaches plans root path` is an inductive relation independent of the
traversal order. The root is reachable by a path of length zero. From a
reachable plan one may follow any direct reference whose string ends
with `.drv`. There is no requirement that the target exist in the table.
This definition makes a missing root and a missing transitive dependency
observable. Ordinary source paths remain in their parent’s reference set
and do not extend the path.

For example, consider `a.drv → b.drv → c.drv` with plans only for `a.drv`
and `b.drv`. Extraction from `a.drv` must fail even though it has visited
every recorded plan before discovering that `c.drv` is missing. Extraction
from an unrelated complete component can still succeed.

## Guarantees

`GraphProof.reachable_correct` characterizes the result of the executable
function. The following consequences are also kernel checked.

| Theorem | Guarantee |
| --- | --- |
| `success_iff` | Extraction succeeds exactly when every reachable path has a plan. |
| `exact_result`, `lookup_iff` | On success a key returns a given node exactly when it is reachable and the input associates that node with the key. This preserves the entire ATerm string, direct reference set and output map. |
| `failure_iff` | The only possible error is `no read-only plan for a referenced derivation`. It occurs exactly when a reachable path is absent. |
| `never_incomplete` | The fallback error `incomplete derivation graph` is unreachable. |
| `Exact.paths`, `idempotent` | The returned table has the same reachability relation from the root. Repeating extraction from it succeeds and preserves all ordered entries up to `TreeMap.Equiv`. |

## Why the iteration bound suffices

The proof unfolds the actual outer range loop and the inner reference
set traversal. At each outer loop boundary, the seen set is the disjoint
union of the returned keys and a pending list without duplicates. Every
seen path is reachable. The root has been seen and every derivation
reference of a returned node has also been seen. The inner loop extends
this set by exactly the derivation references of the current node.

A successful visit therefore adds one new input key to the result.
The result’s size cannot exceed the input’s size. After at most
`plans.size` successful visits, one additional iteration suffices to
observe an empty list or a missing key. If the list is empty, induction
on paths proves that every reachable path is present in the result.
This bound counts outer iterations only. Reference scanning, tree
operations and string comparisons incur separate costs.

## Checking the result and its scope

```sh
lake build NixLean.Proofs.Graph
lake env lean -DwarningAsError=true Tests/GraphAudit.lean
lake env leanchecker --verbose NixLean.Proofs.Graph
```

The [audit](../Tests/GraphAudit.lean) checks direct examples by kernel
reduction and reports theorem dependencies with `#print axioms`. Examples
include a shared dependency with two cycles, an unrelated invalid plan,
a non-derivation reference, the last-iteration case and an absent root.

The theorem starts at the in-memory table and ends at the returned table
or error. It establishes no properties of how the evaluator captured
plans, validated root contexts, computed paths, serialized JSON or
compared plans with a store. It gives no guarantee that a cyclic input
is a valid Nix derivation graph. See the [upstream comparison](GRAPH.md)
for separate empirical evidence and the
[trusted computing base](../TRUSTED_COMPUTING_BASE.md) for runtime assumptions.
