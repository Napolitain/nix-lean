# Field allocation and dispatch on Linux

This experiment tests the same two releases as the [Apple silicon study](FIELD-BENCHMARKS.md).
It predates the standalone JSON encoder. It covers three real imports and five small
programs. The Hello cases force nine metadata fields for two target systems.
The host stays x86-64 Linux throughout. No derivation is instantiated by this suite.

[All 32 comparisons](../Benchmarks/results/linux.md) ·
[Distributions](../Benchmarks/results/linux.summary.csv) ·
[Raw counts and environment](../Benchmarks/results/linux.json) ·
[Exclusive samples](../Benchmarks/results/linux-profile.json)

## Hypotheses and evidence

Sharing the interpreter's operation family should reduce instructions spent setting
up callbacks. Building mapped fields in order should reduce repeated map operations.
Compact suspended calls should reduce allocation pressure. These releases combine
the three changes. See the [proof boundaries](FIELD-INDEX.md) and the separate
[switch comparisons](FIELD-BENCHMARKS.md) for what can be attributed individually.

| Whole command, median ms | Before, 1f2d496 | After, b4f00ed | Nix 2.35.6 |
|---|---:|---:|---:|
| Literal | 49.19 | 51.20 | 26.73 |
| 10,000 closures | 109.27 | 91.95 | 29.92 |
| 2,048 mapped fields | 78.36 | 72.03 | 29.58 |
| 2,048 zipped fields | 94.39 | 81.97 | 29.55 |
| Hello metadata for Linux | 976.54 | 815.03 | 164.59 |
| Hello metadata for Darwin | 1512.31 | 1373.40 | 235.73 |

For Linux Hello the measured interquartile wall-time ranges were 888.06–1016.56,
788.73–845.33 and 163.92–167.64 ms respectively. The newer release's 95th
percentile reached 1075.32 ms. Its median CPU time was 810.75 ms. The host was
busy and nine repetitions give a coarse picture of the tail.

* **Work per observation.** Linux Hello dropped from 5.77 to 4.36 billion
  retired user-mode instructions. Upstream used 595 million. The newer release
  retired 1.70 instructions per cycle and upstream 1.52. Instruction volume
  explains more of the gap than low instruction throughput on this program.
* **Locality.** The field changes did little for last-level cache load misses
  on that workload. The two medians were 3.98 and 4.01 million, with overlapping
  interquartile ranges. Nix recorded 244 thousand. Normalizing by instruction
  count gives 0.92 misses per thousand instructions for the newer release and
  0.41 for Nix. The newer release also had fewer L1 data load misses per
  thousand instructions than upstream. A single cache ratio can be misleading.
* **Next experiments.** In exclusive cycle samples for Linux Hello, allocation
  received 18.25%, map symbols 17.22%, reference counting 14.90% and lexer
  symbols 10.54%. A literal spent 13.12% in recognizable compiler initialization
  symbols alone. This motivated the standalone JSON encoder. Profile symbols
  cannot establish how much work a particular code change will remove.
* **Startup.** Neither release beat upstream on any of these eight complete
  commands. The small-program Apple silicon results did not transfer to this
  host. Do not compare the two machines' absolute times as a language effect.

## Method and limitations

Intel Core i3-9100T, four logical CPUs. CPU 2 has a 32 KiB L1 data cache,
256 KiB private L2 and a shared 6 MiB last-level cache. Lines are 64 bytes.
Linux 7.3.7, perf 7.3.9, Lean 4.35.0, GCC 16.2.0, Lake's `-O3 -DNDEBUG`
release configuration, pinned Nix 2.35.6 and Lix 2.95.4. The raw metadata
records binary identities, compiler flags, source digests and the pinned
nixpkgs revision and NAR hash. The archive checker reconstructs each build
digest from the corresponding Git commit.

The driver sampled per-CPU activity for two seconds and selected CPU 2.
It checked its affinity before and after the experiment. Children inherit
that affinity. There was no exclusive reservation, forced frequency, cache
flush, governor change, elevated privilege or system-wide tracing. The other
three cores were 68–71% busy during the run. Turbo was enabled with
`intel_pstate` in powersave mode.

One discarded warmup and nine shuffled rounds ran each engine, program and
measurement group in a new process. The filesystem cache was warm. Every
invocation had to return the same typed JSON observation. Timings use
`wait4` and a monotonic wall clock. **The original RSS observations are
unusable.** Exactly 254 of 288 timings reported 170,954,752 bytes, consistent
with the launcher imposing a memory floor. RSS remains in the raw evidence
for auditing and is omitted from all summaries of this run.

Each simultaneous user-mode event group gets its own execution. We reject
missing, duplicate or uncounted events and counter running time below 99.5%.
IPC and branch miss ratios are calculated per process. LLC and L1 data misses
per thousand instructions use ratios of group medians. These perf events
reflect this processor's event mapping. Do not interpret counts as exact
bytes moved or cycles stalled. The separate profiles sample user cycles
every 150,001 events and report only exclusive symbol buckets. They exclude
kernel time and reject any lost samples.

## Reproduction

Use an unprivileged x86-64 Linux account with access to hardware events.
Choose an allowed core and keep that ID across runs. With a full checkout and
the host's perf command, the following rebuilds the two evaluator releases
and uses the original workload definitions.

```sh
export PERF_TOOL="$(command -v perf)"
export CPU=2
nix develop
set -eu
d="$(mktemp -d)"
for pair in previous:1f2d496 current:b4f00ed; do
  name="${pair%:*}"
  mkdir "$d/$name"
  git archive "${pair#*:}" | tar -xf - -C "$d/$name"
  (cd "$d/$name" && LEAN_NUM_THREADS=2 lake build nixlean)
done
python3 scripts/linux_counters.py --previous "$d/previous" --current "$d/current" \
  --cpu "$CPU" --trials 9 --perf "$PERF_TOOL" --out "$d/linux.json"
python3 scripts/linux_profile.py --binary "$d/current/.lake/build/bin/nixlean" \
  --cpu "$CPU" --rounds 3 --perf "$PERF_TOOL" --out "$d/linux-profile.json"
python3 scripts/linux_report.py --prefix "$d/linux"
python3 scripts/linux_report.py --check --check-revisions
python3 scripts/linux_test.py -v
```

The last two commands validate the published run. The profile script retains
aggregate counts only. Raw perf recordings and temporary paths stay local.
