# Where the interpreter spends cycles

The [aggregate tables](../Benchmarks/results/planner-profile.md) cover
17,947 user-mode samples from 15 process executions of the release build at
`31593db`. Each column has a different workload. Each workload used three
separate captures on logical CPU 2 of a four-core Intel Core i3-9100T.
[Counts and provenance](../Benchmarks/results/planner-profile.json) include
the toolchain, hardware, sampling periods and binary hashes. The
[graph checks](GRAPH-PROVENANCE.md) bind that same binary to independent
Hello derivation and registration evidence for all three targets.

## What to try next

| Workload | Allocation and reference counting at the sampled instruction | Nearby project code on the sampled stack | Experiment |
|---|---:|---|---|
| 10,000 closures | 53.94% | Application, dispatch, lookup and force | Reduce wrapper allocations, specialize one-argument frames |
| Map and filter | 51.63% | Force and evaluation | Store pending unary calls directly and append them in order |
| NixOS identifiers | 33.80% | Lexer and parser combined 52.67% | Share scans and use static punctuation strings |
| Hello, nine fields | 33.83% | Lexer and parser 34.90%, bindings 8.87% | Reduce scanning and symbol-table copying on import |
| Hello, complete derivation path | 31.72% | SHA-256 28.96%, lexer and parser 22.48% | Compare a verified change in state layout with the pinned provider |

The [release-by-release study](PIPELINE.md) measures what the
resulting changes saved.

The full path measurement evaluates
`(import ./. { system = "x86_64-linux"; config = {}; overlays = []; }).hello.drvPath`
against the locked package tree in read-only mode. Every execution checks
the expected output. The package metadata case excludes path planning.
Neither case builds a package.

## How to read the profile

The [collector](../scripts/feature_profile.py) keeps a two-dimensional
count for every capture.

* **Leaf** describes the sampled symbol. An allocator sample can occur in
  the parser, interpreter or store planner.
* **Nearest project frame** is the first recognized NixLean or provider
  symbol starting at the leaf. The third table restricts the denominator
  to leaves classified as allocation or reference counting. For example,
  24.71% of those leaves on the full Hello workload have a provider frame
  closest to the sampled instruction.

The two dimensions overlap. Adding their percentages double counts work.
The categories use symbol-name patterns and ignore Lean specialization
suffixes after `___at___`. A shared implementation may carry the name of
one particular caller. Inlining, tail calls and a 4 KiB stack snapshot can
hide frames. The collector keeps unknown samples and helper processes in
the denominator. The 851 closure samples give limited precision. These
are hypotheses about cycle cost. A change still needs equivalent results
and a separate interleaved timing and counter comparison.

## Reproduce

Use the Linux [measurement environment](FEATURE-BENCHMARKS.md) with
user-mode `perf` events available. The process needs access only to its
own children. Use a fresh directory. Pick a permitted logical CPU and
record its topology when comparing results.

```sh
export PERF_TOOL="$(command -v perf)" CPU=2
nix develop
set -eu
d="$(mktemp -d)"
mkdir "$d/runner" "$d/planner"
git archive 780c2b3 | tar -xf - -C "$d/runner"
git archive 31593db | tar -xf - -C "$d/planner"
(cd "$d/planner" && LEAN_NUM_THREADS=2 lake build nixlean)
cp scripts/feature_profile.py scripts/feature_bench.py scripts/feature_cases.py \
  scripts/linux_counters.py scripts/linux_profile.py "$d/runner/scripts/"
python3 "$d/runner/scripts/feature_profile.py" --current "$d/planner" \
  --cpu "$CPU" --rounds 3 --perf "$PERF_TOOL" --out "$d/profile.json"
python3 scripts/profile_report.py --prefix "$d/profile" --revision 31593db
python3 scripts/profile_report.py --prefix Benchmarks/results/planner-profile \
  --revision 31593db --check
python3 scripts/profile_test.py -v
```

The collector uses `cycles:u`, user call chains and DWARF unwinding.
The period is 2,100,001 cycles on the Hello workloads and 510,001
elsewhere. Each event header starts a new sample even if unwinding fails.
For each capture the number parsed from `perf script` must match
`perf report` with no losses. Temporary stack data is deleted. Only
category counts and public workload metadata are retained.
The [checker](../scripts/profile_report.py) verifies the inputs, source
revisions, category names, counts, periods and rendered tables.
