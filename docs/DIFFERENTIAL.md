# Differential testing

[Nix 2.35.6](https://github.com/NixOS/nix/tree/2.35.6/src/libexpr) is the
compatibility target. Use the development shell in this repository. The
runner uses Python 3.9 or newer and the standard library. The interpreter and
the virtual machine run as separate native processes.

```sh
nix develop
lake build nixlean
python3 scripts/test_differential.py -v
python3 scripts/differential.py
python3 scripts/differential.py --vm --passes --extended --regressions --primitives \
  --nixpkgs "$NIXLEAN_NIXPKGS" --lix "$LIX" --fuzz 1024 --seed 42 --timeout 20 \
  --report .work/compatibility.json
```

The first command after building tests the harness, verifies that fixture
reads work and out-of-scope reads fail, and checks explicit unsupported
diagnostics. The default differential command selects the frozen core.
The last command expands the comparison. Each invocation snapshots the
executable before evaluating it, allowing Lake to relink during a run.
The optional report includes the snapshot SHA-256, oracle versions, selected
seed, timeout, per-suite counts and observed discrepancies.

## Reproducing the full reports

After following the [Snix setup](#reproducing-the-snix-comparison) and
obtaining the pinned Nix source, run these commands inside `nix develop`.

```sh
nix build --out-link .work/nix-src .#nix-source
bash scripts/compare.sh
python3 scripts/evidence.py --check
```

[The full script](../scripts/compare.sh) runs the four-way harness,
[sharing](SHARING.md), [contexts](CONTEXTS.md), external fixtures and
focused suites. It creates a new local directory under `.work`. Its
[export step](../scripts/evidence.py) checks for the same executable,
oracle and platform across reports, verifies denominators, and retains
case IDs and differences in category, value or trace without copying raw
process logs. The last command checks the [committed reports](results).
It works offline and needs no Snix executable. An export check validates
record structure and consistency, independently of rerunning the oracle.

## Inputs and denominators

| Selection | Inputs | Purpose |
| --- | ---: | --- |
| [Core](../Tests/corpus.jsonl) | 256 | Frozen before the first NixLean comparison. Includes 184 JSON results and 72 classified errors. |
| [Extended](../Tests/corpus.extended.jsonl) | 165 | Builtin coverage, strictness, error propagation, context-free strings, Unicode and file operations. Includes 113 JSON results and 52 classified errors. |
| [Regressions](../Tests/corpus.regressions.jsonl) | 60 | Nested function identity, symbol ordering, trace effects, demand order, JSON escaping and numeric boundaries. |
| [Primitives](../Tests/corpus.primitives.jsonl) | 206 | Version parsing and comparison, signed bitwise operations, genericClosure, zipAttrsWith, evaluation profiles, file metadata, scoped imports, lookup paths, regex, lazy derivation metadata, attribute positions and recursive overrides. Includes 142 values and 64 errors. |
| [nixpkgs](../Tests/corpus.nixpkgs.jsonl) | 16 | 13 library expressions, including a module fixed point, plus GNU Hello metadata for three targets via the locked top-level package entry. |
| [Unsupported](../Tests/corpus.unsupported.jsonl) | 11 | Separate NixLean-only checks for exit 2 with a located unsupported diagnostic. Excluded from all compatibility counts. |

Each frozen record contains the original expression and a recorded
observation from the pinned evaluator. On every run the live oracle must
agree with the recording. Every selected target then receives the same
source and is compared to the live oracle. An oracle failure fails the
run and prevents comparisons against an unknown reference result.
`--oracle-only` audits the reference without running NixLean.

`--vm` adds optimized and unoptimized VM execution for records tagged
`"vm": true`. The tag is assigned by language fragment before running the VM.
There are 86 such records in core and 10 in extended. `--passes` additionally
disables each optimization independently. `--vm-only` selects just
VM-eligible records and omits the interpreter. Use `--case PREFIX` to
focus a run, for example `--case lazy.`. Use `--only` to select a single
suite such as `--only regressions` or `--only generated --fuzz 96`.
Empty selections are errors.

The optional nixpkgs run verifies the complete source tree's SHA-256 NAR
hash against [flake.lock](../flake.lock). Each selected function is called
through the public library entry point. This covers real imports, recursive
sets and higher-order functions. The `nixpkgs.evalModules` probe mirrors
[the synthetic module benchmark](../Benchmarks/modules.nix). It overrides a
default integer option and merges ordered, conditional list contributions
from 256 generated modules. All 128 integers must match in descending order.
This checks the library's module machinery in isolation. The other three
cases enter the package set through its pinned `pkgs/top-level/impure.nix`
source with explicit inputs. They force nine GNU Hello metadata fields.
They stop short of forcing the derivation or its outputs.

The file tests require a checkout that preserves the symlinks in
[Tests/fixtures](../Tests/fixtures). The `dangling.txt` link is deliberately
broken. The version probes in the unsupported suite check that NixLean
declines to claim an evaluator or language version.

## Observations

* JSON objects compare without field order. Arrays retain order. Boolean,
  integer, floating-point, string and null results remain distinct. Floating
  values compare after binary64 JSON decoding with no tolerance. Duplicate
  JSON keys, malformed output and non-finite numeric tokens fail the test.
  The result of `builtins.toJSON` itself is a string and compares byte-for-byte
  after decoding the outer JSON.
* The runner compares exit codes, normalized language error categories and
  ordered one-line traces. Nix diagnostics come from `--log-format internal-json`
  with `--show-trace`. The classifier uses raw diagnostics and structured
  trace frames. For instance, `throw "division by zero"` must be a throw,
  while `throw (1 / 0)` must be a division error. The diagnostic wording and
  traces are version-sensitive. A missing lookup-path entry has category
  `search`, which is catchable by `tryEval`. An ordinary missing-file read
  has category `io` and escapes `tryEval`. Unknown diagnostics fail closed.
* Contextual probes apply closures, compare shared functions in lists and
  sets, select finite portions of recursive values, inspect `tryEval`, and
  count traces during successful and failed forcing. The [read-only suite](CONTEXTS.md)
  also observes nonempty contexts via `getContext`, `hasContext` and
  `appendContext`. These probes
  cover individual observers. They cannot establish contextual equivalence.
* A timeout, resource error, signal, invalid output, unsupported result or
  oracle drift is visible in the report. None establishes divergence or
  counts as a successful language-error match. Differential results are
  empirical and contribute no proof obligations to the Lean kernel.

## Other evaluators

Use `--lix "$LIX"` to run [Lix](https://git.lix.systems/lix-project/lix)
as a secondary evaluator. The runner compares Lix using the same mode,
resource limits and expression as upstream Nix. The pinned development
shell supplies Lix 2.95.4. Differences in semantics are reported separately
and become fatal with `--strict-lix`. Infrastructure failures are always fatal.

The optional `--snix /path/to/snix-eval` adapter targets
[Snix a05e4a25](https://git.snix.dev/snix/snix/src/commit/a05e4a25ebd76e6995d4fe43f204157c63e114f4/snix/cli/eval).
It uses the original expression inside `builtins.toJSON (…)`. The
`--raw` option at this revision still renders a quoted Nix string, so the
adapter decodes that outer string before parsing the inner JSON. It runs
only successful, pure and trace-free reference values. The selection rule
is independent of Snix results, yielding 169 eligible core records,
95 extended records, 29 regressions and 92 primitives. Skips are reported as impure, error
or trace in that order. Snix value differences are informational. The report records its
CLI version and executable digest, and does not infer a Git revision from
the binary. The [timing runner](../BENCHMARKS.md) uses a separate protocol with identical workload sources.

### Reproducing the Snix comparison

The comparison build used rustc 1.99.1 and Cargo 1.99.0 from the locked nixpkgs
source, a native compiler and `protoc` 36.2. On Apple silicon use the command
line developer tools for the SDK and linker. Cloning and Cargo dependency
resolution need network access during setup. The evaluator runs offline.

```sh
mkdir -p .work
git clone --filter=blob:none https://git.snix.dev/snix/snix.git .work/snix
git -C .work/snix checkout --detach a05e4a25ebd76e6995d4fe43f204157c63e114f4
(
  export CARGO_TARGET_DIR="$PWD/.work/snix-target"
  export CARGO_HOME="$PWD/.work/snix-cargo"
  if [ "$(uname -s)" = Darwin ]; then
    export SDKROOT="$(xcrun --show-sdk-path)"
    export CC=/usr/bin/clang CXX=/usr/bin/clang++
    export CARGO_TARGET_AARCH64_APPLE_DARWIN_LINKER=/usr/bin/clang
  fi
  cd .work/snix/snix
  nix shell "$NIXLEAN_NIXPKGS#rustc" "$NIXLEAN_NIXPKGS#cargo" \
    "$NIXLEAN_NIXPKGS#protobuf" --command \
    cargo build --release --jobs 4 --locked -p snix-cli-eval \
      --no-default-features --features mimalloc
)
python3 scripts/differential.py --oracle-only \
  --snix .work/snix-target/release/snix-eval --extended --regressions --primitives \
  --fuzz 1024 --seed 42 --timeout 20 --report .work/snix-observations.json
```

On macOS this build matched 169/169 eligible core, 85/95 extended,
15/29 regression, 71/92 primitive and 762/762 generated reference values.
The differences included nested function identity, strictness on empty
lists, numeric conversions and JSON decoding. The Snix CLI also exposes
the harness environment for `getEnv`, while pure Nix redacts it. These samples overlap in subject matter
and are too selective to estimate compatibility with arbitrary programs.

## Optional upstream fixture sweep

The [external sweep](../scripts/upstream_sweep.py) compares NixLean with
live Nix 2.35.6 on files from two pinned projects. The repositories retain
their licenses and sources. Snix contributes fixtures here. Only the
earlier comparison invokes its evaluator.

```sh
mkdir -p .work
nix build --out-link .work/nix-src .#nix-source
# Use the Snix checkout above or omit --snix-source.
python3 scripts/upstream_sweep.py --nix-source .work/nix-src \
  --snix-source .work/snix --timeout 15 --report .work/upstream.json
python3 scripts/upstream_sweep.py --nix-source .work/nix-src \
  --case parse- --strict
```

The runner validates NAR hashes of
[Nix's language directory](https://github.com/NixOS/nix/tree/2.35.6/tests/functional/lang)
and [Snix's evaluator tests](https://git.snix.dev/snix/snix/src/commit/a05e4a25ebd76e6995d4fe43f204157c63e114f4/snix/eval/src/tests).
It enumerates the `.nix` files, including Snix's `notyetpassing` subdirectories.
The `nix_tests` tree in Snix derives from
[Nix 2.3.16](https://github.com/NixOS/nix/tree/2.3.16/tests/lang)
and overlaps with current Nix. Treat the populations separately.

Each `eval-*` or `identity-*` file runs through `eval --json --file` with
its suite directory exposed read-only and Nix in impure mode. The comparison
covers JSON values, one-line traces and classified errors. For `parse-*`
files the runner compares acceptance by `nix-instantiate --parse` and
`nixlean parse` independently of evaluation. This omits printed syntax,
source positions, exact diagnostics and Snix's expression rendering.
The optional `--details` flag prints local excerpts for triage. The JSON
report contains filenames, categories, counts and an `unsupported_features`
breakdown. That breakdown includes the first unsupported diagnostic from
each file, even when the reference observation could not be classified.
By default the command is an exploratory report. Use `--strict` to fail on any attempted case
outside a matching status.

### External sweep results

The [file-level report](results/upstream.json) records the source hashes,
native binary digest, case classifications and unsupported features.
The comparison used the default evaluator profile from `31593db` on
macOS with a 15-second wall limit per process. The optional derivation
and source features have [separate compatibility checks](GRAPH.md).

| Fixture source | Files | Matching JSON values | Matching errors | Parse decisions only | Different | Unsupported | Reference unavailable | Skipped |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Nix language | 483 | 110 | 215 | 54 | 1 | 28 | 34 | 41 |
| Snix native | 251 | 218 | 14 | 0 | 0 | 4 | 8 | 7 |
| Snix Nix 2.3 | 106 | 54 | 7 | 25 | 0 | 3 | 2 | 15 |
| Total | 840 | 382 | 236 | 79 | 1 | 35 | 44 | 63 |

* The 79 parse decisions comprised 24 acceptances and 55 rejections.
* Skips include helper files, disabled tests, XML output, tests requiring
  flags or shell postprocessing, and a non-UTF-8 input. No sidecar scripts
  run. The harness does not install mock derivations or upstream test
  environment variables.
* Unavailable references include five non-JSON values, five outputs over
  the diagnostic limit, three results that disagree with the file's
  success/failure designation, and 31 unclassified diagnostics. This
  status takes precedence over an unsupported NixLean outcome.
* [The differing path fixture](https://github.com/NixOS/nix/blob/2.35.6/tests/functional/lang/eval-okay-pathexists.nix)
  asks about the parent of the test directory and the store root. Nix
  returns true. NixLean reports a read-root violation. Repeating the
  trusted fixture locally with the broader `--root /nix/store` returned
  true. The report retains the original difference.

## Generated tests and reproductions

[The bounded generator](../scripts/nix_fuzz.py) uses a private random stream
for each seed and zero-based index. It cycles through 16 grammar families
covering typed arithmetic and booleans, dynamic type failures, Int64 boundaries,
shadowing, lazy branches, nested closures, recursion, deep attribute paths,
patterns, lists, sharing, interpolation, Unicode escapes and malformed syntax.
Each full cycle contributes eight VM-eligible cases. The grammar generates
no imports, environment queries, fetchers or arbitrary paths.

Each discrepancy produces a private JSON file under
`.work/differential/run-*/`. It includes the source, seed, original processes'
output, typed observations and relevant metadata. Use the same engine
options with `--replay PATH` to rerun the original expression. When a
generated NixLean mismatch is semantic, the runner tries up to 16 reductions
by default. It accepts a smaller expression only after rerunning both
evaluators and retaining the exit categories, result shapes and kind of
mismatch. A successful reduction is saved separately as `reduced`. Set
`--minimize 0` to disable shrinking. Do not publish raw process logs, which
can contain local paths. Promote small reviewed expressions to the regression
corpus with expectations measured on the pinned oracle. Never regenerate
the frozen core from the implementation under test.

## Isolation and limits

The runner requires an OS sandbox for every evaluator, including the oracle.
macOS uses `sandbox-exec` with a default deny profile, Apple's loader rules,
read access to the exact executable, the read-only Nix store and the fixture
inputs. Lix also needs permission to fork during startup. Network access
is denied. Linux requires bubblewrap with user namespaces enabled. It
creates isolated network, process and other namespaces, mounts system
libraries, the store, evaluator and fixture paths read-only, and gives
the process a private temporary filesystem. Unsupported platforms and
unavailable sandboxes cause a failure. No weaker automatic fallback exists.

Processes start with a small fixed environment, an empty Nix search path,
and a controlled working directory. Upstream and Lix use offline
evaluation, a dummy store, and a disabled evaluation cache. Only marked
file and library cases request impure evaluation. The harness is designed
for these bounded programs and trusted evaluator binaries. The Nix store
and system loader files are readable, so this is unsuitable as an execution
service for arbitrary untrusted inputs.

The default wall timeout is four seconds per evaluator. Expiry kills its
process group. CPU time is bounded just above the wall timeout, each output
stream is limited to 1 MiB and the descriptor limit is 256. Linux also
sets a 2 GiB address-space limit for every engine. The data limit is
1 GiB for external evaluators. It is 2 GiB for the NixLean snapshot
because Linux charges an additional 1 GiB runtime stack reservation to
this limit before user code executes. Under the original pair of limits,
even `nixlean --version` failed to start. The
[Lean 4.35 thread implementation](https://github.com/leanprover/lean4/blob/v4.35.0/src/runtime/thread.cpp#L21-L26)
defaults to a 1 GiB stack on 64-bit platforms.
The Linux test environment sets `LEAN_STACK_SIZE_KB=65536` for
[the main function](https://github.com/leanprover/lean4/blob/v4.35.0/src/runtime/thread.cpp#L160-L185)
and `MIMALLOC_ARENA_RESERVE=32768` for the allocator. Every engine sees
the same environment. The earlier runtime stack remains part of the
unchanged address-space limit. These limits cover virtual mappings
and do not guarantee identical usable heap sizes.

macOS rejects those limits, so the runner samples resident memory
roughly every 100 ms and kills an evaluator observed above 1 GiB.
The parent reads the child's resident bytes through
[proc_pidinfo](https://github.com/apple-oss-distributions/xnu/blob/main/libsyscall/wrappers/libproc/libproc.h)
and checks the [task record size](https://github.com/apple-oss-distributions/xnu/blob/main/bsd/sys/proc_info.h).
This works inside a Darwin package sandbox where `/bin/ps` is unavailable.
Failure to sample a live process aborts that attempt. The
[monitor tests](../scripts/test_child_limits.py) run in the package checks.
Fast memory spikes can escape sampling. The once-per-run NAR hash
check has a separate 120-second limit.
