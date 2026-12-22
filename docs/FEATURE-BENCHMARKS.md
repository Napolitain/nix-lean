# Linux feature scaling and pass costs

The [48 workloads](../scripts/feature_cases.py) separate a cheap process
launch from the work that grows with a program. Each has a predicted effect,
an event to examine, explicit units and an independently calculated answer.
Some predictions concern changes still to be tested. The suite samples core
features. It is neither exhaustive nor weighted like a production evaluation.
The [36 additional workloads](EXTRA-CASES.md) extend coverage for the next
study and leave the original measurements unchanged.

**Startup changed substantially.** The standalone JSON implementation in
`a52bf2f` removed the Lean compiler dependency from the executable. The
Linux binary fell from 143,121,984 to 8,282,856 bytes relative to `b4f00ed`.
The literal command fell from 47.67 to 5.77 ms and from 83.23 to 15.78 MiB
peak RSS. The median instruction reduction across the 48 workloads was
185.44 million at both sizes. All 96 whole-command medians improved.

**Evaluation still has a large cost per item.** In this suite the interpreter
finished ahead of Nix in 32 of 48 wall-time medians at the first size,
and in 17 at the larger size. Against Lix the counts were 28 and 18.
One of 47 growing cases had a smaller increase in instructions than Nix.
This was `deep-seq`, which deliberately hits and catches an exception for
every element. It does not characterize successful deep traversal.

## Samples

| Experiment | Measurements | Distributions | Raw data and metadata |
|---|---|---|---|
| Baseline size | [5,572](../Benchmarks/results/micro-json.md) | [CSV](../Benchmarks/results/micro-json.summary.csv) | [gzip JSON](../Benchmarks/results/micro-json.json.gz) |
| Larger inputs | [5,572](../Benchmarks/results/micro-double.md) | [CSV](../Benchmarks/results/micro-double.summary.csv) | [gzip JSON](../Benchmarks/results/micro-double.json.gz) |
| Repeated execution and pass switches | [756](../Benchmarks/results/micro-switches.md) | [CSV](../Benchmarks/results/micro-switches.summary.csv) | [gzip JSON](../Benchmarks/results/micro-switches.json.gz) |
| Package and module metadata | [448](../Benchmarks/results/metadata-json.md) | [CSV](../Benchmarks/results/metadata-json.summary.csv) | [gzip JSON](../Benchmarks/results/metadata-json.json.gz) |

The two sizes compare both native interpreter releases, Nix 2.35.6, Lix
2.95.4 and, on seven eligible inputs, the NixLean VM from `a52bf2f`.
The VM supports a restricted fragment. The switch experiment compares
variants of this same executable. All four reports use seven randomized
rounds after a discarded warmup. They include quartiles and the 95th
percentile. Seven points are too few to estimate tails precisely.

| Workload | NixLean ms at sizes 1 / 2 | Nix ms at sizes 1 / 2 | Extra M instructions in NixLean | Extra M instructions in Nix |
|---|---:|---:|---:|---:|
| Closures | 49.92 / 93.99 | 29.43 / 33.88 | 312.33 | 17.98 |
| Map and filter | 94.07 / 186.61 | 34.24 / 41.82 | 667.74 | 48.19 |
| List of attribute sets | 18.74 / 33.12 | 29.89 / 32.41 | 99.79 | 12.99 |
| Deep forcing with caught errors | 81.30 / 160.15 | 151.13 / 285.48 | 433.67 | 908.81 |

The [cross-size CSV](../Benchmarks/results/micro-scaling.csv) gives both
medians, their difference and the difference per added unit. The literal
control stays fixed. Many workloads double a loop bound. For fixed numeric
fixtures the second program adds two copies of the first program. Source
bytes and branch counts also change. The differences include parsing and
output effects and can be noisy or negative. They do not measure an
isolated opcode or exactly subtract startup.

### Applying the same change to library and package inputs

| Workload | Previous → current ms | Nix / Lix ms | Previous → current peak MiB | Nix / Lix peak MiB |
|---|---:|---:|---:|---:|
| NixOS IDs | 132.95 → 84.64 | 48.78 / 43.03 | 91.21 → 28.73 | 54.88 / 30.82 |
| Library modules | 165.87 → 108.22 | 40.83 / 46.91 | 91.21 → 28.73 | 55.22 / 31.20 |
| Hello x86-64 Linux | 1,164.00 → 1,095.35 | 267.24 / 239.61 | 165.22 → 106.80 | 94.00 / 81.89 |
| Hello arm64 Darwin | 1,864.88 → 1,743.48 | 407.99 / 345.62 | 205.27 → 141.75 | 119.11 / 109.88 |

These Hello tests force nine fields. The complete derivation path is a
separate workload. In the Linux case the change saved 186 million
instructions out of 4.36 billion, close to the fixed saving on the literal.
Nix retired 595 million and Lix 530 million. The two NixLean wall-time
interquartile ranges overlap on each Hello target. This machine was
busy and all four cores saw at least 99% utilization in the metadata run.
Comparisons between releases use interleaved measurements within one
run. The [earlier run](LINUX-PERF.md) had different competing load.

### Interpreting cache locality

At the first size, NixLean's map/filter run retired 2.27 instructions per
cycle versus 1.62 for Nix. The count of retired instructions was 680.60
million versus 116.63 million. It is possible to achieve high instruction
throughput while doing much more work. For an additional 16,000 input
items, median LLC load misses increased by 112,041 versus 11,190.
For 10,000 more closures, the increases were 47,290 and 21,341.
Compare absolute counts as well as misses per thousand instructions.
These PMU events describe this processor. They cannot identify a
particular Lean value as the cause of a miss.

### Repeating one parsed input

`--repeat` parses once. The VM also compiles once. The interpreter gets a
fresh evaluation heap for each iteration. Wall times include one launch,
the repeated evaluations and final output. No outer loop reuses a completed
Nix result. Each switch is compared to the same repetition count in the same
executable. The disabled variant appears first below.

| Input and change | Repeats | Disabled → enabled, M instructions | Disabled → enabled, ms |
|---|---:|---:|---:|
| Literal, reuse initial globals | 20,000 | 7,663.58 → 172.38 | 1,044.52 → 29.83 |
| Integer expressions, VM folding | 1,000 | 1,053.02 → 58.42 | 149.01 → 12.16 |
| Dead branches, VM pruning | 1,000 | 338.73 → 49.40 | 45.88 → 11.03 |
| Map/filter, shared dispatch | 3 | 3,268.08 → 2,022.04 | 484.21 → 338.38 |
| Zipped fields, linear index | 3 | 647.62 → 615.49 | 115.03 → 126.09 |

Results include counterexamples to simple predictions. For zipped
fields, work fell but wall time rose on a busy machine. Compact fields
increased measured LLC load misses for the suspended map from 52 thousand
to 75 thousand and for reused keys from 286 thousand to 296 thousand.
On `functions`, the VM with optimization retired slightly more branches.
Both settings use lexical slots and the optimizer finds no eligible body
rewrite. The switch includes compilation. On `scalar-strings`, the
[measured optimizer](https://github.com/Napolitain/nix-lean/blob/a52bf2f/NixLean/Compiler/Optimizer.lean)
can remove the left operand type check on a literal. String concatenation
and equality still run on each repetition. The predicted reduction in
comparison work therefore remains untested. These measurements alone
cannot justify enabling any new default.

## Method

The host had four Intel Core i3-9100T cores and no sibling hardware threads.
CPU 2 has 32 KiB of L1 data, 256 KiB of L2 and a shared 6 MiB last-level
cache, with 64-byte cache lines. Software versions were Linux 7.3.7,
perf 7.3.9, GNU Time 1.10, Lean 4.35.0 and GCC 16.2.0. Both builds used
Lake's release configuration with `-O3 -DNDEBUG`. The runner pins itself
before launching each engine and rechecks the affinity and frequency
policy on every round. Turbo remained enabled under `intel_pstate`.
No governor change, elevated privilege, core reservation or cache flush
was used. The filesystem cache was warm. Other cores were 69–73% busy
in the first run, 91–95% in the second and 98–99% during the switch run.
Work on the same core can still preempt a pinned process.

Each combination has four separate observations per round.

* A fresh uninstrumented process gives monotonic wall time and child
  user and system CPU time.
* A small GNU time parent reports maximum resident memory in KiB. This
  avoids the [earlier Python launcher floor](LINUX-PERF.md). The report
  rejects a dominant repeated RSS value.
* A user-mode perf group records cycles, instructions, branches and
  branch misses.
* A separate user-mode group records L1 data and last-level cache loads
  and load misses. Both groups must run for at least 99.5% of the event
  interval. Misses per thousand instructions use a ratio of medians
  across processes.

The [driver](../scripts/feature_bench.py) checks every output. It gathers
`--stats` in a separate invocation, including parsing, validation,
compilation and evaluation times. These single diagnostic readings are
outside the distributions. The [validator](../scripts/feature_report.py)
replays the schedule and verifies sources, expected answers, versions,
demand, switches and counter groups. A recorded hash identifies a binary
but cannot prove that the claimed binary produced a measurement.

## Reproduction

Use an unprivileged Linux account with user-mode hardware counters,
GNU time and an allowed CPU. The following commands build both releases,
use the historical helper scripts from `780c2b3` and add the feature
driver from this checkout. Use the same command directory throughout.

```sh
export PERF_TOOL="$(command -v perf)" CPU=2
nix develop
set -eu
d="$(mktemp -d)"
timer="$(nix build --no-link --print-out-paths -f "$NIXLEAN_NIXPKGS" time)/bin/time"
for pair in previous:b4f00ed current:a52bf2f runner:780c2b3; do
  name="$(printf %s "$pair" | cut -d: -f1)"
  rev="$(printf %s "$pair" | cut -d: -f2)"
  mkdir "$d/$name"
  git archive "$rev" | tar -xf - -C "$d/$name"
  if test "$name" != runner; then
    (cd "$d/$name" && LEAN_NUM_THREADS=2 lake build nixlean)
  fi
done
cp scripts/feature_bench.py scripts/feature_cases.py scripts/linux_counters.py "$d/runner/scripts/"
measure_linux_features() {
  python3 "$d/runner/scripts/feature_bench.py" --current "$d/current" \
    --cpu "$CPU" --trials 7 --perf "$PERF_TOOL" --time "$timer" "$@"
}
measure_linux_features --suite micro --previous "$d/previous" --out "$d/micro-json.json.gz"
measure_linux_features --suite micro --scale 2 --previous "$d/previous" --out "$d/micro-double.json.gz"
measure_linux_features --suite switches --out "$d/micro-switches.json.gz"
measure_linux_features --suite metadata --previous "$d/previous" --out "$d/metadata-json.json.gz"
for name in micro-json micro-double micro-switches metadata-json; do
  python3 scripts/feature_report.py --prefix "$d/$name" --check-revisions
  python3 scripts/feature_report.py --prefix "Benchmarks/results/$name" --check --check-revisions
done
python3 scripts/feature_scaling.py --dir "$d"
python3 scripts/feature_scaling.py --check
python3 scripts/feature_report_test.py -v
lake build nixlean
FEATURE_BINARY="$PWD/.lake/build/bin/nixlean" python3 scripts/feature_test.py -v
```

The output path for each new run must be unused. On a platform without
Lix add `--no-lix` to the `feature_bench.py` call inside the function for
all four runs. Leave `LIX` unset in the execution test. Report that reduced
coverage separately. Never include a private input in a published benchmark
archive.

The four `parse-*` workloads deliberately demand only list length. The
[untimed checks](../scripts/feature_test.py) strip that outer operation and
check every element at both sizes, including all escaping, interpolations
and fields. Mutation tests corrupt an interior element while preserving
length. Grouped counter checks also reject different event runtimes,
inconsistent multiplexing and branch misses exceeding retired branches.
