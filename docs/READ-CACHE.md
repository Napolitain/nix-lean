# Read-only cache validity

[Issue 13](https://github.com/Napolitain/nix-lean/issues/13) extends the
[scalar cache experiment](CACHE.md) to explicit file observations. The
prototype runs in memory. It has no persistent storage and is disconnected
from CLI evaluation, derivation generation and the Nix store.

## What can be cached

The [fresh specification](../NixLean/Semantics/ReadCache.lean) pairs a
terminating scalar term with a fixed list of named probes. The first
binding of a name wins. A probe reads text, checks existence, returns
a resolved path, counts directory entries or selects one entry's kind.
It can use an absolute path, an explicit working directory or a name in
ordered local search roots. This small API models scalar observations.
It does not parse imported Nix expressions or implement the full file
builtins.

Each request supplies one immutable world. Resolution maps a requested
path to a canonical target, known absence, a failure or an unavailable
observation. Reading a target yields UTF-8 text, a complete directory
listing, a failure or unavailable data. Two paths resolving to the same
target see the same object. Only known absence advances a search. A
resolution failure stops it, and an unavailable observation must never
masquerade as a missing file.

For example, consider roots `/first` and `/last`. Initially only
`/last/name` exists. The following edits are independent.

| Edit | Search for `name` | Read `/last/name` directly |
|---|---|---|
| Change the winning file's text | Miss | Miss |
| Create `/first/name` with identical text | Miss | Hit |
| Retarget `/last/name` to an equal file | Miss | Miss |
| Change an unrelated file | Hit | Hit |
| Reverse the configured roots | Miss | Miss |

Once `/first/name` exists, changing only the lower-priority file leaves
the search entry reusable. A failed search records every attempted path.

## Snapshot and provenance contract

The [runtime](../NixLean/Runtime/ReadCache.lean) indexes each entry by the
entire query, including the term, binding order and source positions.
Changing this key requires a new entry. The cache uses the proven scalar
free-variable analysis to select probes, then records each attempted
path and its full observation through the first decisive result. It
compares complete strings and directory name/type lists. It does not rely
on timestamps, sizes or fingerprints.

* The policy records the evaluation profile, working directory, ordered
  roots, provider identity, builtin revision and schema. Any change
  invalidates the entry. Only schema 1 with nonempty provider and builtin
  identifiers is eligible for reuse. The supplier must change identifiers
  when the provider or builtin contract changes.
* Missing files and observed failures can be reused. Unavailable data
  cannot. An explicit `unknown` directory entry kind is a known label.
  An incomplete listing must instead be marked unavailable.
* Dependency collection is conservative. A reference in an unchosen arm
  counts even though fresh evaluation can skip that probe. Asking for an
  entry kind depends on the complete directory. An existence check also
  depends on the resolved object's content.
* The supplier must provide a coherent, fresh snapshot for the duration
  of a request. Canonicalization, access control, complete listings and
  detection of concurrent changes belong to that supplier. The semantics
  models deterministic functions and cannot detect a supplier returning
  stale or inconsistent host data. A provider unable to establish a
  complete observation must report unavailability.
* An entry contains erased evidence that **one earlier world** produced
  both the saved observations and the complete outcome. The optional
  `refreshCandidate` API also checks proposed raw data against a trusted
  in-memory entry for the requested query. Missing provenance, altered
  observations and any changed answer or diagnostic all force fresh work.
  Raw data alone cannot create a trusted entry. This check provides no
  persistence, disk authentication or cross-process provenance.

## Verified guarantees

The [main theorem](../NixLean/Proofs/ReadCache.lean) has no assumption
that the new world resembles the previous one, or that evaluation succeeds.

```lean
theorem refresh_correct (q : Query) (prior : Option (Entry q)) (w : World) :
    (refresh q prior w).entry.data.answer = fresh q w
```

`trace_transfer` shows that agreement on the recorded prefix determines
both the new search result and its trace. `fresh_eq_of_agree` then applies
scalar congruence to the first visible binding of each free name.
`hit_exact` characterizes all reuse decisions, including earlier negative
lookups. `candidate_hit_exact` additionally requires a trusted witness and
exact payload equality. `batch_correct` preserves query order and proves
that every returned answer is fresh and every resulting entry has valid
provenance for the new world.

Run inside `nix develop` from the repository root.

```sh
lake build NixLean.Proofs.ReadCache read-cache
lake env lean -DwarningAsError=true Tests/ReadCacheAudit.lean
lake env lean -DwarningAsError=true --run Tests/ReadCache.lean
.lake/build/bin/read-cache --smoke
.lake/build/bin/read-cache > /tmp/nixlean-read-cache.csv
```

The [audit](../Tests/ReadCacheAudit.lean) checks 22 statements against
Lean's standard dependencies. It includes a kernel-reduced selective edit
and a rejected fabricated result. The [executable suite](../Tests/ReadCache.lean)
checks specific outputs and corruption cases, then compares 5,808 ordered
transitions across 22 worlds and 12 queries. The expected hit masks use
manually specified paths, independently of the cache's dependency collector.

## Native single-file edit benchmark

[The benchmark](../Benchmarks/ReadCache.lean) creates a temporary fixture
with four worker pools, a rate file, a revision and a feature flag. It
checks the full manifest and directory listings after each edit, restores
the original and checks it again. Each of 1,024 services reads one pool
through ordered roots, the relative rate file and the feature directory.
The benchmark validates every result against an independent arithmetic
formula or the exact expected positioned error, plus every individual
reuse decision. It emits CSV only after all checks pass.

| Edit | Expected refresh hits | Expected errors |
|---|---:|---:|
| Unused revision | 1,024 | 0 |
| One pool's content | 768 | 0 |
| Earlier pool file with identical content | 768 | 0 |
| Remove one pool | 768 | 256 |
| Shared rate | 0 | 0 |
| Remove shared rate | 0 | 1,024 |

Each trial captures one immutable image from the generated files.
`snapshot_ns` includes directory enumeration, metadata checks, text reads
and world construction. The three stage rows **repeat the same capture
measurement**. `elapsed_ns` separately measures each complete batch.

* `fresh` evaluates all queries directly.
* `start` builds a new cache, including every dependency snapshot.
* `refreshBatch` rechecks the baseline entries, retains hits and rebuilds
  misses.

The timer encloses reading a request and publishing the strict output
through references. File edits, setup, validation and CSV output occur
outside those timings. The full run has two warm-up rounds and 24 measured
rounds, six edits and three stages per round, for 432 data rows. Each
edited pool sees all six stage permutations. The smoke run uses 64 queries
and two measured rounds for 36 rows. Compare medians and quartiles by
edit and stage, pairing the same sample and edit. To include snapshot
collection, add its cost once to the relevant stage. This warm-process
experiment excludes parsing, CLI startup and production evaluator costs.

## Measured result

[Raw samples](../Benchmarks/results/read-cache.csv) were recorded on an
Apple M4, 10 CPUs, 16 GiB, macOS 27.3 (26C62), arm64. Lake used the
flake's Lean 4.35.0 and Clang 21.1.8 at `-O3 -ffp-contract=off` with
stack-clash protection, function/data sections and hidden visibility.
The native process peaked at 8,617,984 bytes of RSS across all rounds.
The process was warm and filesystem caches were left intact. No other
benchmark ran concurrently. This was an ordinary workstation with
background activity, without core pinning or frequency controls.

Each timing is the median in milliseconds followed by the inclusive
quartiles. The final column takes the median of paired time ratios after
adding the shared snapshot duration once to each side. Lower is better.

<!-- read-cache-results -->
| Edit | Snapshot | Fresh | Start | Refresh | Paired refresh / fresh |
|---|---:|---:|---:|---:|---:|
| unrelated | 0.144 [0.142, 0.147] | 0.984 [0.972, 0.999] | 1.774 [1.766, 1.792] | 0.293 [0.290, 0.298] | 0.39× |
| pool | 0.144 [0.140, 0.147] | 0.994 [0.984, 1.015] | 1.774 [1.750, 1.804] | 0.715 [0.705, 0.736] | 0.76× |
| shadow | 0.158 [0.153, 0.166] | 0.983 [0.977, 0.995] | 1.778 [1.757, 1.800] | 0.712 [0.696, 0.724] | 0.76× |
| drop-pool | 0.127 [0.123, 0.134] | 0.857 [0.847, 0.871] | 1.616 [1.601, 1.652] | 0.554 [0.549, 0.563] | 0.69× |
| rate | 0.143 [0.140, 0.150] | 0.982 [0.973, 0.994] | 1.764 [1.753, 1.789] | 2.106 [2.066, 2.122] | 1.98× |
| drop-rate | 0.126 [0.124, 0.131] | 0.906 [0.899, 0.917] | 1.682 [1.661, 1.707] | 1.971 [1.954, 1.998] | 2.03× |
<!-- end-read-cache-results -->

Refreshing after an unrelated edit took 39% of fresh time, including
the scan. Replacing a shared input invalidated every entry and made
refresh about twice as expensive as fresh evaluation. Creating the
initial cache also cost more than evaluating once. A practical cache
would need repeated use and sufficiently local changes to pay for itself.
The experiment provides no speed estimate for real NixOS rebuilds.

```sh
nix develop
lake build read-cache
.lake/build/bin/read-cache > /tmp/nixlean-read-cache.csv
python3 scripts/read_cache_report.py --input /tmp/nixlean-read-cache.csv
python3 scripts/read_cache_report.py --check
```

The last command checks the committed CSV, including all invalidation,
hit and failure counts, and compares its derived table to this document.
