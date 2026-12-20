# Measuring selective refresh

The [native benchmark](../Benchmarks/Incremental.lean) measures the cost of
reusing results through the [verified scalar cache API](CACHE.md). It asks
when checking dependencies pays off compared with evaluating every query or
rebuilding the cache from scratch. Run from the repository root.

```sh
nix develop
lake build incremental
.lake/build/bin/incremental --smoke
.lake/build/bin/incremental > /tmp/nixlean-incremental.csv
```

## Workload

Each of 1,024 synthetic services requests memory based on its worker pool.
Service `i` has a fixed [scalar term](../NixLean/Semantics/Scalar.lean) and
source position on line `i + 1` of the imaginary file `service-limits.nix`.
The terms stay in order and retain their exact keys throughout the run.
Each query binds a local worker count, then reads it twice.

```text
workers = pool[i mod 4] + (i mod 3)
MiB = 32 + i + workers * (workerMiB + (if workers < 6 then 0 else 16))
```

Each round starts with six materialized integer inputs and a checked baseline
cache. The inputs vary across rounds. Each trial independently increments
one symbol by one from the same baseline.

| Edited symbol | Affected queries | Invalidated | Expected refresh hits |
| --- | --- | ---: | ---: |
| `revision` | None | 0% | 1,024 |
| One of `pool0` through `pool3`, rotating by round | One worker pool | 25% | 768 |
| `workerMiB` | Every service | 100% | 0 |

## Timed work

All three stages use identical edited inputs and produce all results in order.

* `fresh` builds one environment and maps `Core.eval` over the terms.
* `start` builds a complete cache, including dependency snapshots.
* `refreshBatch` validates the baseline entries, reuses hits and rebuilds misses.

The [cache implementation](../NixLean/Runtime/Cache.lean) constructs an
environment per new entry. That cost is included. Each timed call reads
its request from an `IO.Ref` and stores its entire result in another between
two `IO.monoNanosNow` reads. This keeps the work inside the timed interval
even when successive inputs agree. The timer includes dispatch, allocations
and those reference operations. Setup, extracting answers and hits, checking
results and writing CSV happen outside the interval.

An independent bounded integer formula checks every answer. A separate
comparison of the selected pool and shared rate checks each reuse flag,
without consulting the evaluator or the cache's dependency analysis.
The benchmark checks the baseline, the requested edit and the invalidation
fraction too. A mismatch fails the run before it emits CSV.

## Reading the CSV

Two warm-up rounds precede 24 measured rounds, yielding 216 data rows.
Case and stage order rotate and reverse to cover all six permutations for
each edited pool. The smoke check uses 64 terms, one warm-up and two
measured rounds for 18 rows. Use the full run for timing comparisons.

`sample`, `case_order` and `stage_order` start at one. `invalidated_pct`
describes the edit relative to the baseline across all stages. `hits` is
blank for direct evaluation and zero for a fresh cache. Compare medians
and interquartile ranges of `elapsed_ns` per whole batch by stage and
invalidation percentage. Pair trials by sample and edited symbol.

## Results on Apple M4

The [published samples](../Benchmarks/results/incremental.csv) show a
median of 41 µs to refresh all 1,024 results when every entry was reusable.
Fresh evaluation took 218 µs. With one pool changed, reuse of 768 results
reduced the median from 221 µs to 169 µs. When every query depended on the
edited input, refresh took 568 µs, compared with 218 µs for direct evaluation
and 529 µs for rebuilding the cache. See the [quartiles and sample
counts](../Benchmarks/results/observations.md).

Building a cache has an initial cost, and checking all dependencies adds
work to every miss. Reuse paid off here with a pre-existing cache and
mostly unchanged inputs. A large change could cost more than a fresh run.

This is a warm, in-process measurement of fixed scalar terms. It excludes
process startup, parsing, compilation, the VM, the production interpreter,
input discovery, file changes and persistence. Results cannot establish
speedups for NixOS evaluation or reuse across CLI invocations.
