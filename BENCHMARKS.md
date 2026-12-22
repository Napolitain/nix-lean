# NixLean benchmarks

[PoC findings](REPORT.md) · [Early interpreter checkpoint](Benchmarks/Checkpoint.md) ·
[Workloads](scripts/bench_cases.py) · [Runner](scripts/benchmark.py) ·
[Tables](Benchmarks/results/observations.md) · [Summary](Benchmarks/results/final.summary.csv) · [Raw samples](Benchmarks/results/final.csv) ·
[Environment and counters](Benchmarks/results/final.json)

## Linux feature costs

The [48-case study](docs/FEATURE-BENCHMARKS.md) separates startup,
two workload sizes, repeated execution, optimizer switches and library
metadata. It includes 12,348 checked observations on a single logical CPU,
with separate timing, peak RSS and two groups of user-mode hardware counters.

Removing the compiler dependency reduced the median literal command from
47.67 to 5.77 ms. On the first scale NixLean finished ahead of Nix in 32 of
48 cases. On the second scale it did so in 17. The instruction counts
explain why the lead often disappeared. Adding 10,000 closures cost
312 million more instructions in NixLean and 18 million in Nix. The
[scaling table](Benchmarks/results/micro-scaling.csv) includes per-unit
changes for time, memory, instructions and cache events.

### Call stacks for the read-only planner

The [release-by-release study](docs/PIPELINE.md) attributes instruction
savings to six consecutive source states.
The [cycle profiles](docs/HOTSPOTS.md) trace interpreter costs to the
nearest recognizable project frame. Of 10,755 samples on the complete
Hello path, 28.96% led to the SHA-256 provider and 22.48% to scanning
or parsing. The distribution differs substantially on closures and
map/filter, where allocator and reference-counting symbols together
accounted for over half of the samples.

### Retained heap slots

The [reachability study](docs/HEAP-REACHABILITY.md) counts addresses in
the final machine. Of 730,341 slots present after the x86-64 Linux Hello
path was rendered, 99,453 were reachable from the result, globals, imports
or redirects. The table separates weak head evaluation from JSON traversal
and includes a structural test for cycles. These counts do not estimate
peak resident bytes or safe collection points.

## Interpreter follow-up

The [dispatch and field report](docs/FIELD-BENCHMARKS.md) compares clean
release builds of `1f2d496` and `b4f00ed` across 1,269 checked observations
on an Apple M4. The Linux Hello metadata process fell from 392.18 to
329.29 ms and peak RSS from 137.44 to 120.27 MiB. Upstream took 104.40 ms.
For the Darwin target the corresponding times were 608.91, 530.48 and
138.83 ms. Both builds performed identical logical demand.

The interpreter beat the Nix command in five of eleven process comparisons,
including the 10,000-closure case. Startup contributes substantially to
these wins. In the repeated, parsed-input measurements, dispatch sharing
made the largest difference on closure-heavy programs. The linear index
helped Hello more than compact keys alone. Compact fields primarily reduce
resident memory. Repeated literal time regressed from 0.496 to 0.603 µs.
The grouped switch measurements and the two separate commits have different
code layouts. Treat small differences cautiously.

The census found 599,501 heap entries in the Linux Hello batch. The separate
pure run had 206,863 pending compact calls. Sampled stacks frequently included
parsing, maps, reference counting and system calls. A stack containing a
function does not measure that function's exclusive time. The machine has
128-byte cache lines, a 16 MiB L2 shared by four performance cores and a
4 MiB L2 shared by six efficiency cores. Placement and cache misses were
unobserved on this host.

The [Linux hardware follow-up](docs/LINUX-PERF.md) pinned the same releases
and two upstream commands to a single core. Over nine rounds, x86-64 Hello
metadata fell from 976.54 to 815.03 ms. Nix took 164.59 ms. The newer
release retired 24% fewer instructions than its predecessor, with little
change in last-level cache load misses. [All 864 samples and 15 profiles](Benchmarks/results/linux.md)
are checked separately from the Apple silicon results.

## Reproduction

Run from the repository root. The locked development shell supplies Lean,
Lake, Python, the upstream Nix oracle, Lix and the pinned nixpkgs sources.

```sh
nix develop
lake build nixlean
python3 scripts/bench_test.py -v
python3 scripts/benchmark.py --smoke
python3 scripts/benchmark.py --trials 9 --output .work/benchmarks/local
python3 scripts/bench_report.py --check .work/benchmarks/local
```

For the four-way run, first [build the pinned Snix CLI](docs/DIFFERENTIAL.md#reproducing-the-snix-comparison).
The benchmark harness checks the clean Snix checkout and logs an independent
executable digest. The runner trusts the operator to build that binary from
the checkout.

```sh
python3 scripts/benchmark.py --snix .work/snix-target/release/snix-eval \
  --trials 9 --shuffle 7321 --output .work/benchmarks/four
python3 scripts/bench_report.py --check .work/benchmarks/four
lake build incremental
.lake/build/bin/incremental > .work/benchmarks/incremental.csv
python3 scripts/bench_report.py --check Benchmarks/results/final
python3 scripts/performance_report.py --check
```

The last two commands check the published measurements offline. To produce
a new local report, use `--output .work/benchmarks/final` on the four-way
run, then `python3 scripts/performance_report.py --dir .work/benchmarks`.
The report checks the shuffled job order, input and expected output hashes,
all trial counts, edit adjacency, VM and interpreter switches, stage orders
and refresh hit counts. Keep timing revisions and machine details together.

`--case NAME` restricts the run and can be repeated. Inspect the literal input
with `python3 scripts/bench_cases.py NAME`. The edit pair always runs together.
`--smoke` runs one short trial and exercises both optimization switches. It
provides no evidence of a speed increase. Python 3.9+ on macOS and Linux
supports the runner's POSIX accounting. No third-party Python packages are needed.

## Rebuild the measured executables

On Apple silicon macOS, run `bash scripts/reproduce-native.sh` from a
clone containing [the measured commit](https://github.com/Napolitain/nix-lean/tree/44de6762bfc5b0fa0f98083a674c9f51a7d0c7f6).
The [script](scripts/reproduce-native.sh) exports that revision into a
fresh temporary directory, builds with an empty environment and compares
both programs with the [recorded SHA-256 digests](Benchmarks/results/native.sha256).
It leaves the working tree and the local Lake cache alone.

To retain the programs for a new comparison, start in a fresh checkout of
that revision, outside a development shell, and run

```sh
pkgs=$(nix eval --raw .#devShells.aarch64-darwin.default.NIXLEAN_NIXPKGS)
nix shell --ignore-env --set-env-var HOME "$PWD" "$pkgs#lean4" "$pkgs#stdenv.cc" \
  --command lake build nixlean incremental
shasum -a 256 .lake/build/bin/nixlean .lake/build/bin/incremental
nix develop
```

The timing harness ran in the development shell with previously built
objects. On the measurement host, a clean `nix develop` build generated
the same Lean object files and C source, but different native objects.
The shell adds compiler wrapper settings. The command above reproduced
both measured executables byte for byte. The flake package has a separate
build and fixup phase. Its own `nix build --rebuild --no-link .#default`
check also passed on this host. Compare digests within each build mode.

## Build and host

The reference environment is an Apple M4 with 10 logical CPUs and 16 GiB RAM,
macOS 27.3 (26C62), arm64. Lake uses Lean 4.35.0 and Clang 21.1.8 in the
development shell. Native release compilation uses `-O3 -DNDEBUG` and
`-ffp-contract=off`. The runner reads the non-path compiler switches from
Lake's generated `Main` trace. The metadata includes the executable digests,
Lean source digest, Python version, script hashes and measured host details.

The two prebuilt binaries come from the locked nixpkgs revision. The
[Nix 2.35.6 recipe](https://github.com/NixOS/nixpkgs/blob/1e69be93f90631933f1b6cb823bc985c152d2575/pkgs/tools/package-management/nix/modular/packaging/components.nix#L112-L135)
selects Meson release and LTO on this platform. The
[Lix 2.95.4 recipe](https://github.com/NixOS/nixpkgs/blob/1e69be93f90631933f1b6cb823bc985c152d2575/pkgs/tools/package-management/lix/common-lix.nix#L386-L399)
selects `debugoptimized` and disables LTO on Darwin. The Snix comparison
uses revision `a05e4a25ebd76e6995d4fe43f204157c63e114f4`, rustc
1.99.1 and Cargo 1.99.0, `--release --locked --no-default-features --features mimalloc`.

## What was forced

The same expression goes to each selected evaluator. Every invocation must
succeed and produce its own independently specified answer. JSON comparison
checks types, duplicate keys and every list element. Nix, Lix and NixLean
use `eval --json`. At the pinned revision Snix `--no-warnings --raw` prints
integers directly and still quotes strings. For `serialize`, `lib-mix`, `lib-modules`,
`nixos-ids` and the two `hello-` workloads,
**all** engines evaluate `builtins.toJSON` in the workload. The runner
decodes the outer string and verifies the entire structured result.
Serialization and printing remain inside process timings.

| Workload | Demand |
| --- | --- |
| `literal` | Evaluate and print 42 |
| `arithmetic` | Sum 512 multiply/subtract expressions in a balanced tree |
| `dead-arms` | Sum 256 constant branches, each with a dormant throw |
| `functions` | Apply 256 immediate lambdas with value-dependent branches |
| `forward-refs` | Follow a chain of 193 let bindings, then use its first value twice |
| `closures-2500`, `closures-5000`, `closures-10000` | Generate capturing functions, apply each to 7, sum all results |
| `selection` | Select a deeply nested attribute 10,000 times and sum it |
| `merge` | Make 10,000 right-biased updates and read the overriding field |
| `recursion` | Recursively sum 1 through 150 |
| `map-filter` | Double 16,000 integers, keep values over 5,000, sum the survivors |
| `thunks` | Sum 10,000 pairs of references to one local computation per pair. Its unused neighbor throws |
| `interpolate` | Render 4,000 integers inside strings, join and measure byte length |
| `sparse-intersection` | Intersect a three-key mask with 8,192 fields 128 times, reading the selected value and folding it into a sum |
| `serialize` | Force both fields in all 1,024 generated sets and encode the list |
| `parse-list` | Parse 59,239 bytes, then ask for the length of a list of 2,048 sets. Elements stay lazy |
| `lib-range` | Import pinned `./lib`, generate 1 through 8,000 and strictly fold the sum |
| `lib-mix` | Force `lib.fix`, `lib.pipe` via a second import and `lib.filterAttrs` with an excluded throw |
| [`lib-modules`](Benchmarks/modules.nix) | Run `lib.evalModules` on 256 generated modules, a declaration and a limit override. Check every element of the merged list in descending order |
| [`nixos-ids`](Benchmarks/nixos-ids.nix) | Evaluate the unchanged NixOS IDs module via `evalModules`. Check the normalized full result against a pre-recorded digest covering all 194 UID and 212 GID entries |
| [`hello-x86_64-linux`, `hello-aarch64-darwin`](Benchmarks/hello.nix) | Force nine GNU Hello 2.12.3 metadata fields from the pinned package set with a fixed target, empty overlays and empty configuration |
| `before-edit`, `after-edit` | Import `seed.nix`, sum 4,096 shifted integers, change one byte in the file from `10` to `11` and run again |

The library cases use the `flake.lock` tree after checking its NAR hash.
Only the import workloads pass `--impure` to Nix, Lix and NixLean. Every edit pair
uses the same path and checks that the result changes by 4,096. Writing
the file is outside the timer. These fresh runs provide a baseline for
future incremental evaluation. No evaluator result cache persists between
NixLean processes. The [in-memory refresh experiment](docs/INCREMENTAL-BENCH.md)
times a separate, verified scalar API with controlled changes to inputs.

The Hello experiments load the pinned `pkgs/top-level/impure.nix` directly,
bypassing the public feature check. They force package metadata and leave
the strict derivation operation suspended. [Derivation generation and
registration](docs/STORE.md) remain unavailable. No timed workload asks the
system daemon to build, fetch or activate anything.

The module example uses two synthetic options. A fixed point determines
which definitions survive `mkIf` and `mkOrder` specifies merge order. The
declaration sets a default limit of 64 and a separate module overrides it
to 128. To see the output, pass the expression from the root of nixpkgs
so `./lib` resolves to the same pinned library.

```sh
expr=$(python3 scripts/bench_cases.py lib-modules)
exe="$PWD/.lake/build/bin/nixlean"
(cd "$NIXLEAN_NIXPKGS" && "$exe" eval --raw --expr "$expr")
```

## Optimization comparisons

The two interpreter changes keep independent fallback paths. Use
`--no-globals-cache` to rebuild the immutable global frame. The batch
comparison uses `literal` and `recursion`. Use `--no-fast-intersect` to
scan the complete right-hand attribute set. A sample of the interpreter
while reading Hello metadata showed time spent filtering large maps in
`intersectAttrs`. The current path takes the smaller map into account
and preserves the right-hand values and source sites. Compare the synthetic
`sparse-intersection` and both Hello workloads, including overhead in a
realistic call. [The proof](NixLean/Proofs/Intersection.lean) covers each
field and definition site. The profile guided this choice and supplies
no speed estimate by itself.

The VM switches are `--no-fold`, `--no-prune` and `--no-opt`. Compare the
same five source inputs under all four configurations. The batch result
for a fully folded expression measures executing an already simplified
program. Full process results include the work of obtaining that program.

## Measurement protocol

The runner uses a clean temporary home and configuration, an empty Nix
search path and fixed locale. Nix and Lix use `--offline --store dummy://`
and `--no-eval-cache`. Snix runs its default in-memory stores. Only fixed,
reviewable programs run here. Use the separate
[sandboxed differential harness](docs/DIFFERENTIAL.md) for fuzzing.

Each engine gets an untimed version and evaluation preflight. Nine rounds
shuffle independent jobs with a fixed seed, keeping the edit pairs adjacent.
Each sample starts a new process. No OS page-cache flushing, CPU pinning
or thermal control. This is a cold evaluator with typically warm filesystem
pages. The matrix omits unsupported VM work by construction. A nonzero
exit, timeout, malformed timing record, wrong version or different answer
aborts the run.

| Phase | Boundary |
| --- | --- |
| `launch` | `--version` per binary as an approximate startup cost. No subtraction from measured times |
| `process` | Full invocation through exit, including source, evaluation and output. No diagnostic timing switches |
| `stages` | Separate NixLean run with `--stats --repeat 1` to inspect first evaluation |
| `batch` | One parse and compilation per process, then repeated evaluation. Fresh heaps and import maps, shared pure initial globals, preserved AST or VM program |
| `parse` | NixLean `parse --quiet --stats` on the same `parse-list` expression, with validation timed separately |

Wall time runs from just before `Popen` through `wait4`. Output goes to
temporary files created before the timer. Child CPU sums user and system
time. Peak RSS uses `ru_maxrss` in Darwin bytes or Linux KiB and is stored
in bytes. These figures include CLI and runtime initialization. Small
process-time differences can reflect the launcher, dynamic loader and timer
resolution. No result here isolates the other implementations' evaluator
internals.

NixLean stage timers use a monotonic clock. `parseNs` covers the outer
source. `validateNs` measures static checking. `compileNs` covers VM
lowering, optimization, bytecode emission and the resource check.
`evalNs` includes all loop iterations, imported file work, JSON rendering
and counters, excluding the final stdout write. For repeated runs the CLI
checks for errors on every iteration and emits only the last answer, which
the harness verifies. Dividing by `runs` yields each batch mean, including
the first iteration. The summary gives medians and inclusive 25th and 75th
percentiles across processes. For a batch, CPU, RSS and wall time apply
to the whole process. Only `evalUsPerRun` divides by the iteration count.

A successful single run exits without freeing its evaluator state, so neither
its diagnostic time nor its process time includes that work. Repeated runs
free each state inside the timed loop.

Interpreter statistics describe the last iteration. `cells` counts logical
heap entries including initial globals. `forced` counts transitions out of
suspension. `readyReads` also counts already evaluated constants.
`applications` includes primitive and partial applications. Import hit rate
is `importHits / (imports + importHits)` when the denominator is positive.
Separate preflight runs use `NIX_SHOW_STATS=1` for Nix and Lix. Their
`nrThunks` counts thunk creation. The JSON preserves their own allocation
and call counters separately, with no conversion to Lean heap cells.
Allocator-level counts for Lean and Snix are unavailable here.
