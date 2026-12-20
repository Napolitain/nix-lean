# NixLean

[![CI](https://github.com/Napolitain/nix-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/Napolitain/nix-lean/actions/workflows/ci.yml)

NixLean is an experimental, native Nix expression evaluator written in Lean 4.
It targets **Nix 2.35.6**. The interpreter supports lazy recursive bindings,
closures, attribute patterns, lists, sets, strings, paths, local imports and
a growing set of primitives. It runs without a Nix executable or daemon.

A second engine compiles a smaller scalar language to stack bytecode. Its
[semantic preservation proof](NixLean/Proofs/Surface.lean) covers lexical
bindings, branches, immediate function applications, errors and two optional
optimizations. The wider interpreter has differential tests and proofs of
selected runtime operations. Its full correctness remains open.

## Try it

With Nix and flakes enabled, run from a checkout.

```sh
nix run . -- eval --expr 'let double = x: x * 2; in double 21'
nix run . -- eval --json --expr '{ a = 42; unused = [ ]; }'
nix run . -- eval --engine vm --expr 'if true then 42 else throw "bad"'
```

The development shell pins Lean 4.35.0, Lake, Nix, Lix and Python. Lean and
Lake alone suffice for the native executable.

```sh
nix develop
lake build
export PATH="$PWD/.lake/build/bin:$PATH"
nixlean eval --expr 'let f = x: y: x + y; in f 20 22'
nixlean eval --json --expr 'builtins.map (x: x * x) [ 1 2 3 ]'
nixlean eval --raw --expr '"answer = ${toString (20 + 22)}"'
nixlean eval --stats --file examples/answer.nix
nixlean parse --expr 'rec { x = 20; y = x + 22; }'
nixlean compile --dump-bytecode --expr 'let x = 20; in x + 22'
nixlean --help
```

Run a real library expression from the locked nixpkgs input.

```sh
nixlean eval --json --root "$NIXLEAN_NIXPKGS" -I "nixpkgs=$NIXLEAN_NIXPKGS" \
  --expr 'let lib = import <nixpkgs/lib>; in lib.range 1 5'
```

The file interface reads a stable, trusted tree. The default read root for
imports is the source directory, or the working directory for `--expr`.
Use `--root DIR` to choose another tree. Run untrusted expressions in an
OS sandbox. There is no derivation registration, build, flake resolution
or system activation. A nixpkgs library call is a much smaller workload
than evaluating a package or a NixOS configuration.

## Verify the build

```sh
nix flake check --print-build-logs
nix develop
bash scripts/check.sh
python3 scripts/test_differential.py -v
python3 scripts/differential.py --vm --passes --extended --regressions --primitives \
  --nixpkgs "$NIXLEAN_NIXPKGS" --fuzz 96 --seed 42 --timeout 20
```

The [differential runner](docs/DIFFERENTIAL.md) checks normalized values,
error categories, traces and exit status under resource limits. It requires
an OS sandbox. The ordinary build and proof checks run independently.
See the [initial measurements](Benchmarks/Checkpoint.md) for what the early
closure and sharing tests cost. Performance depends on workload and the
amount forced.

## Project notes

* Read the [brief](PROJECT.md), [contributor instructions](AGENTS.md),
  [research notes](docs/RESEARCH.md) and [milestones](https://github.com/Napolitain/nix-lean/issues).
* Explore the [parser](docs/PARSER.md), [compiler](docs/COMPILER.md)
  and [independent review](docs/REVIEW.md).
* Inspect the [frozen compatibility corpus](Tests/corpus.jsonl)
  and [real library workloads](Tests/corpus.nixpkgs.jsonl).
