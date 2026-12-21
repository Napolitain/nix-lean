# Heap addresses after an observation

The read-only x86_64-linux Hello run finished with **730,341 slots** in
the interpreter array. Following the address references in the result,
globals, import cache and redirects reached **99,453 slots (13.6%)**.
The other 630,888 slots included 206,676 pending binary calls and 261,083
string values. The heap array itself still owned every slot.

This is a count of addresses at a specific point in execution. A cell can
share its payload with other cells and with objects outside the array.
The counts cannot predict bytes saved, peak memory, or which cells could
safely be reclaimed during evaluation.

## What was observed

The [native inventory](../Benchmarks/Retention.lean) runs separately from
the timed evaluator. Each row below starts with a fresh interpreter.
`--reachability` first renders the complete answer as JSON, then inspects
the final machine and the original returned Nix value. With `--whnf` it
inspects immediately after evaluating to weak head normal form, without
forcing children. This mode reports the value's kind and omits the JSON
answer. A language error terminates the run without an inventory.

The columns **Value**, **Globals** and **All** are cumulative. Value
starts with addresses held by the returned Nix value. Globals adds the
global frame. All adds cached imports and then both keys and values of
the redirect table. The separate post-import and post-redirect counts
agree in these rows. The [machine-readable results](../Benchmarks/results/heap-reachability.json)
include both counts, cell tags, expression digests and checked JSON
answer digests. The inputs use the public nixpkgs revision
`1e69be93f90631933f1b6cb823bc985c152d2575`.

| Workload and observation | Slots | Value | Globals | All | Outside | Runs | Occupied blocks |
|---|---:|---:|---:|---:|---:|---:|---:|
| Capturing closure, WHNF | 117 | 117 | 117 | 117 | 0 | 1 | 2 / 2 |
| Fold over 10,000 closures | 40,121 | 0 | 116 | 116 | 40,005 | 1 | 2 / 627 |
| Map, filter and fold | 61,624 | 0 | 116 | 116 | 61,508 | 1 | 2 / 963 |
| Mapped list, WHNF | 3,192 | 3,190 | 3,190 | 3,190 | 2 | 3 | 50 / 50 |
| Mapped list, JSON | 3,192 | 1,024 | 1,140 | 1,140 | 2,052 | 2 | 19 / 50 |
| Library modules | 19,104 | 0 | 116 | 1,330 | 17,774 | 33 | 31 / 299 |
| NixOS ids set, WHNF | 1,830 | 1,645 | 1,645 | 1,654 | 176 | 83 | 29 / 29 |
| NixOS ids set, JSON | 10,535 | 408 | 524 | 1,763 | 8,772 | 445 | 45 / 165 |
| NixOS ids via `builtins.toJSON` | 10,536 | 0 | 116 | 1,355 | 9,181 | 37 | 30 / 165 |
| Hello metadata, x86_64-linux | 599,499 | 0 | 116 | 50,414 | 549,085 | 2,203 | 1,362 / 9,368 |
| Hello metadata, aarch64-darwin | 762,103 | 0 | 116 | 50,705 | 711,398 | 2,369 | 1,402 / 11,908 |
| Hello drvPath, x86_64-linux | 730,341 | 0 | 116 | 99,453 | 630,888 | 8,393 | 2,393 / 11,412 |

A **run** is a maximal contiguous interval of reached address indices.
A **block** covers 64 consecutive indices starting at a multiple of 64.
The last block can be shorter. A single reached slot makes its block
occupied. These metrics describe logical allocation order. They do not
measure native object placement, cache lines or memory accesses.

The mapped list illustrates why the observation matters. Forcing all
1,024 elements leaves the same number of slots in the array. Each list
entry now points to a completed integer. The references to the original
arguments and functions have disappeared from those slots.

For NixOS ids, JSON rendering the original set leaves its 408 referenced
slots accessible from that value. Returning a string from `builtins.toJSON`
leaves zero address references in the result. Both complete JSON answers
were checked against the same normalized digest. The metadata and module
benchmarks also call `builtins.toJSON` themselves. The Hello drvPath case
uses the top-level nixpkgs import. It checks the complete returned string
without registering a derivation.

## Graph and validation

The graph has one vertex per array slot. Its roots are explicit stored
addresses. A top-level result held by value has no extra address of its
own. Each constructor supplies its own edges.

- Lists and attribute sets contribute every entry. Closures and pending
  expressions, including named lambdas, contribute all lexical bindings,
  single-parameter frames and dynamic `with` scopes. Shadowed and unused
  bindings count too.
- Partially applied primitives contribute their supplied arguments.
  Suspended calls contribute the function and every argument in any
  encoding. A pending field projection contributes its source.
- Every reached slot contributes its normal edges and its redirect, if
  any. Redirects also form the last conservative root group. Keeping
  both endpoints can retain a reservation even without a frame reference.
- Integers, set identities, positions, paths, string contexts and errors
  contain no evaluator addresses. Interned field-name cells contain
  plain strings. The source caches and derivation plans also contain no
  evaluator addresses.

A byte per slot records discovery. A slot enters the pending stack only
when its byte first changes from zero. Each insertion is justified by
a root or by an edge from an already reached slot. Every popped slot
has all its edges examined. Each slot can be popped at most once, even
on cycles. An empty stack therefore implies closure under the listed
edges. Each stage reuses the marks from the preceding one. Any
out-of-bounds address encountered or incomplete traversal fails the
inventory. Disconnected cells are classified without following their
edges. This is a correctness argument and a tested implementation. There
is no kernel proof of the census.

The [Lean tests](../Tests/HeapEdges.lean) check edge kinds, shadowed
slots, overlapping root groups, disconnected cycles, invalid references
and block boundaries. They also compare every three-vertex directed graph
and root subset against independent path enumeration, covering 4,096
cases. A 10,000-address cycle exercises the iterative worklist.

## Reproduction

Run in the pinned development shell from the repository root.

```sh
lake build retention
lake env lean -DwarningAsError=true Tests/HeapEdges.lean
.lake/build/bin/retention --reachability --whnf 'let bad = throw "unused"; in x: x + bad'
python3 Tests/Retention.py
python3 Tests/Retention.py --nixpkgs "$NIXLEAN_NIXPKGS" --full > .lake/reachability.json
cmp Benchmarks/results/heap-reachability.json .lake/reachability.json
```

The [runner](../Tests/Retention.py) uses the existing sandbox, checks
the nixpkgs NAR against `flake.lock` and verifies the JSON observations
with the benchmark suite's typed answer checks. WHNF cases check the
outer kind and graph invariants only. Without `--nixpkgs` the runner
uses just the synthetic workloads. The optional `--full` case enables
`--read-only --nixpkgs-compat` together, with the same 5,000,000 cells,
9,000,000 steps and depth 2,048 as the full Hello workload. This
observer uses the current directory as its filesystem root.

At these observation boundaries the evaluator's earlier call stacks
are gone. Studying peak demand or collection during execution would
require accounting for in-flight work, pending updates, caller-held
addresses, alias identity and cache policies at earlier points.
