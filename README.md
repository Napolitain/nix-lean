# NixLean

[![CI](https://github.com/Napolitain/nix-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/Napolitain/nix-lean/actions/workflows/ci.yml)
[PoC results](REPORT.md) · [Compatibility](COMPATIBILITY.md) · [Verification](VERIFICATION.md) · [Benchmarks](BENCHMARKS.md) · [Roadmap](ROADMAP.md)

NixLean is an experimental native evaluator for Nix expressions written
in **Lean 4**. Its compatibility target is **Nix 2.35.6**. The executable
runs independently of Nix, Lix, Snix and the Nix daemon.

The **interpreter** implements lazy recursive bindings, lexical closures,
attribute patterns, lists, sets, strings, paths, local imports and
[97 fully or partially supported builtins](builtins.json). The **VM**
compiles a smaller scalar language to stack bytecode. It handles lexical
slots, immediate lambda applications, acyclic binding groups, branches and
errors. Unsupported VM input is rejected explicitly.

Lean checks [semantic preservation](docs/COMPILER.md) for all successfully
lowered expressions against an independent surface specification, including
constant folding and branch pruning. More restricted proofs connect the
[actual interpreter](docs/INTERPRETER-PROOF.md) and [printed source](docs/ROUNDTRIP.md)
to the VM. Full interpreter correctness and general agreement with Nix
remain open.

The interpreter can compute a **read-only GNU Hello derivation graph**
from the standard pinned nixpkgs entry. [Three package targets](docs/GRAPH.md)
matched the upstream oracle on 1,398 derivation observations and 4,265,310
literal bytes, including direct references and output paths. NixLean writes
nothing to a store. A [separate test](docs/REGISTRATION.md) passed
these plans to Nix for registration and verified their contents in
disposable stores. These are compatibility tests. The
[graph proof](docs/GRAPH-PROOF.md) establishes reachability for the supplied
plans and leaves the correctness of their contents open.

The [original PoC report](REPORT.md) covers 1,727 comparisons and 1,980
timing samples. See the [subsequent measurements](BENCHMARKS.md) and
[Linux hardware counters](docs/LINUX-PERF.md) for costs by release. The
[feature benchmarks](docs/FEATURE-BENCHMARKS.md) show how these costs
change when input size increases.

## Try it

With Nix and flakes enabled, run from a checkout.

```sh
nix run . -- eval --expr 'let double = x: x * 2; in double 21'
nix run . -- eval --json --file examples/answer.nix
nix run . -- eval --engine vm --expr 'if true then 42 else throw "bad"'
```

These commands print `42`, `{"answer":42}` and `42`. The default engine
is the interpreter. The [flake](flake.nix) targets Apple silicon macOS,
x86-64 Linux and arm64 Linux. The CI jobs build on the first two.

For local development, `nix develop` supplies pinned Lean 4.35.0, Lake,
Python and both Nix and Lix. To build just the executable, the pinned
Lean distribution and its native toolchain suffice.

```sh
nix develop
lake build
export PATH="$PWD/.lake/build/bin:$PATH"
nixlean eval --expr 'let f = x: y: x + y; in f 20 22'
nixlean eval --json --expr 'builtins.map (x: x * x) [ 1 2 3 ]'
nixlean eval --raw --expr '"answer = ${toString (20 + 22)}"'
nixlean eval --stats --file examples/answer.nix
nixlean parse examples/answer.nix
nixlean compile --dump-bytecode --expr 'let x = 20; in x + 22'
nixlean --help
```

`nixlean session` stays running and answers again after each edit, reusing
unchanged work. On a small NixOS server, six typical edits took 5 to 350 ms. A
new Nix process took 1.8 s. [How it works and what it costs](docs/REUSE.md).

Run a real library expression from the locked nixpkgs input.

```sh
nixlean eval --json --root "$NIXLEAN_NIXPKGS" -I "nixpkgs=$NIXLEAN_NIXPKGS" \
  --expr 'let lib = import <nixpkgs/lib>; in lib.range 1 5'
```

The expected output is `[1,2,3,4,5]`. The [larger experiments](BENCHMARKS.md)
also force a NixOS module's complete user and group ID tables and nine
GNU Hello metadata fields through a direct package entry. To request
a full derivation name through the standard entry, use the explicit
[compatibility and read-only profiles](docs/PROFILES.md).

```sh
nixlean eval --nixpkgs-compat --impure --read-only --raw \
  --max-cells 5000000 --fuel 9000000 --max-depth 2048 \
  --root "$NIXLEAN_NIXPKGS" -I "nixpkgs=$NIXLEAN_NIXPKGS" \
  --expr '(import <nixpkgs> { system = "x86_64-linux"; config = {}; overlays = []; }).hello.drvPath'
```

The pinned result is `/nix/store/224sbami7hh556i3wf4rli2y8jk7ws29-hello-2.12.3.drv`.
Use [`describe --paths`](docs/DESCRIPTION.md) on strict derivation inputs
and [`graph`](docs/GRAPH.md) on a derivation set to see how a name was
computed. The compatibility flag advertises a distinct NixLean version.
Store registration, flake resolution, builds and activation remain
[outside the executable](docs/STORE.md).

**Use a stable, trusted source tree.** Imports default to the source file's
directory or the working directory for `--expr`. Set `--root DIR` to
choose a different read root. `--impure` exposes the CLI's process
environment including any secrets and enables [home-relative paths](docs/PARSER.md#home-relative-paths).
For untrusted inputs use external
process isolation. See the [host and trust contract](TRUSTED_COMPUTING_BASE.md).

## Reproduce the checks

```sh
nix flake check --print-build-logs
nix develop
bash scripts/check.sh
python3 scripts/test_differential.py -v
python3 Tests/Contexts.py
python3 Tests/Sharing.py
python3 Tests/Projection.py
python3 Tests/Incremental.py --cases 200
python3 Tests/Profiles.py
python3 Tests/Description.py
python3 Tests/Source.py
python3 Tests/SourceView.py
python3 Tests/Warnings.py
python3 Tests/Toml.py --generated --nixpkgs "$NIXLEAN_NIXPKGS"
python3 Tests/Graph.py --nixpkgs "$NIXLEAN_NIXPKGS"
python3 scripts/differential.py --vm --passes --extended --regressions --primitives \
  --nixpkgs "$NIXLEAN_NIXPKGS" --fuzz 96 --seed 42 --timeout 20
```

The [comparison harness](docs/DIFFERENTIAL.md) checks normalized values,
error categories, ordered traces and exit status under resource limits.
It requires a working OS sandbox. The ordinary build and proof checks run
independently. The [compatibility matrix](COMPATIBILITY.md) includes
external fixture exclusions and known discrepancies. The
[benchmark protocol](BENCHMARKS.md) separates startup, fresh processes,
repeated evaluation, optimization switches and in-memory cache experiments.

## Read the project

* [Project brief](PROJECT.md), [shared policies](AGENTS.md),
  [NixLean instructions](NixLean/AGENTS.md),
  [research notes](docs/RESEARCH.md) and [public issues](https://github.com/Napolitain/nix-lean/issues)
* [Architecture](ARCHITECTURE.md), [semantics](SEMANTICS.md), [parser](docs/PARSER.md)
  and [builtin inventory](docs/BUILTINS.md)
* [Independent compiler review](docs/REVIEW.md), [VM safety](docs/BYTECODE-SAFETY.md),
  [sharing probes](docs/SHARING.md), [function projections](docs/PROJECTION.md),
  [cache soundness](docs/CACHE.md) and [reuse between evaluations](docs/REUSE.md)
* [Early interpreter measurements](Benchmarks/Checkpoint.md) and
  [current results](Benchmarks/results/observations.md)
