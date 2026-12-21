# Nix 2.35.6 compatibility

The authoritative oracle is the native Nix executable pinned by
[flake.lock](flake.lock). Lix 2.95.4 and Snix
[`a05e4a25`](https://git.snix.dev/snix/snix/src/commit/a05e4a25ebd76e6995d4fe43f204157c63e114f4)
are secondary comparisons. The [research notes](docs/RESEARCH.md) explain
where the implementations differ. [Verification](VERIFICATION.md) uses
independent Lean specifications with narrower domains.

## Language surface

| Area | Native interpreter | Scalar VM |
|---|---|---|
| Atoms and operators | Signed 64-bit checked integers, binary64 floats, Boolean logic, null, comparisons, short circuiting and operator precedence | Integers, booleans, null, plain strings and specified scalar operations |
| Scope and evaluation | Lazy recursive `let`, lexical closures, curried applications, shadowing, defaults, argument aliases and ellipsis, `with`, `if`, `assert` | Acyclic simultaneous bindings, immediate simple lambda calls, branches, assertions, `throw` and `abort` |
| Collections | Lazy lists, concatenation, recursive sets, dotted and dynamic fields, both forms of `inherit`, `?`, selection, `or`, `//` and recursive overrides | Unsupported |
| Text | Quoted and indented strings, escapes, interpolation, coercion, context transformations and [bounded regular expressions](docs/REGEX.md) | Context-free string literals, addition, equality and ordering |
| Paths and files | Absolute, relative, [interpolated](docs/PATH-INTERPOLATION.md) and impure home-relative paths, explicit lookup paths, directory metadata, local imports and scoped imports within a trusted tree | Unsupported |
| Store and packages | Lazy derivation metadata. Opt-in [descriptions and path calculations](docs/DESCRIPTION.md), [graph inspection](docs/GRAPH.md) and [source encoding](docs/SOURCE-PATHS.md) | Unsupported |
| Flake inputs, fetching, builds, activation | Unsupported | Unsupported |

Both engines use the same [frontend](docs/PARSER.md) and check lexical scope
before evaluation. The VM accepts a [strict subset](docs/COMPILER.md). For
example, `let x = x; in 42` returns 42 on the interpreter. The VM rejects
the cycle during lowering even though the body ignores it. There is no
fallback between engines.

The [machine-readable builtin matrix](builtins.json) covers all **116**
pure namespace entries. Of these, 63 are implemented in the documented
domain, 34 are limited and 19 are unavailable. All 36 [initial priorities](docs/BUILTINS.md)
have executable examples, including seven with restrictions. Presence in
`builtins` does not imply availability. Demanding an unavailable entry
returns an explicit diagnostic. The impure profile adds `currentTime` and
`currentSystem`.

## Reproduced observations

The [comparison report](docs/results/comparison.json) records the binary
digest, seed, source hashes and separate counts for each engine. The
recorded build used evaluator sources at `31593db`. Tests ran
on arm64 macOS in a sandbox with the pinned inputs. Values, error
categories, traces and exit status are compared where applicable. A
matching expected language error counts as a match. Timeouts, unclassified
diagnostics and unsupported operations do not.

| Input family | Interpreter matches | Values | Errors | Eligible VM cases per setting |
|---|---:|---:|---:|---:|
| [Frozen core](Tests/corpus.jsonl) | 256 / 256 | 184 | 72 | 86 |
| [Extended](Tests/corpus.extended.jsonl) | 165 / 165 | 113 | 52 | 10 |
| [Regressions](Tests/corpus.regressions.jsonl) | 60 / 60 | 44 | 16 | 0 |
| [Primitives](Tests/corpus.primitives.jsonl) | 206 / 206 | 142 | 64 | 0 |
| [Pinned nixpkgs](Tests/corpus.nixpkgs.jsonl) | 16 / 16 | 16 | 0 | 0 |
| [Grammar generator](scripts/nix_fuzz.py), seed 42 | 1,024 / 1,024 | 826 | 198 | 512 |
| **Total** | **1,727 / 1,727** | **1,325** | **402** | **608** |

The VM agreed on all 608 eligible inputs under each of four optimizer
settings. Those four repetitions use the same programs. An independent
[operator and error matrix](docs/REVIEW.md) checked another 1,102 VM
observations. The [unsupported probes](Tests/corpus.unsupported.jsonl)
are separate NixLean-only rejections.

Lix matched 1,689 of 1,727 attempts. Differences include function
identity, retrying failures, order of evaluation, JSON numbers and the
default restriction on recursive overrides. Snix matched 1,102 of 1,147
attempts. Only successful pure, trace-free reference results enter its
adapter. The other 580 are skipped. Differences include strictness, nested
identity, duplicate keys, version ordering and environment access. These
suites deliberately exercise known differences, so the percentages do
not estimate compatibility with arbitrary Nix source.

### Checks beyond the selected corpus

* The [external sweep](docs/DIFFERENTIAL.md#external-sweep-results) covers
  840 files from Nix and Snix. There were 382 matching values, 236 matching
  errors, 79 matching parse decisions, **one difference** under the default
  read root, 35 unsupported observations, 44 unavailable references and
  63 skips. See the [complete file list](docs/results/upstream.json).
* The [syntax sweep](docs/PARSER.md) accepted all 45,956 regular `.nix` files
  in the locked tree with a fixed synthetic home for `~/` expansion.
  Parsing a file alone cannot establish its meaning or evaluability.
* The [parser display comparison](docs/PARSE-VIEW.md) matched 1,325 displayed
  trees including 13 upstream fixtures, plus 54 distinct rejections. Display
  conventions can hide differences in the underlying trees.
* [Exact JSON numerals](docs/JSON-NUMBERS.md) matched for 10,237 finite
  samples and 14 fixed cases. The suite also checks twelve derivations.
* [Sharing and strictness tests](docs/results/sharing.json) matched 274
  observations. The [suite](docs/SHARING.md) includes aliases, nested
  function identity, failing assertions, [sort comparisons](docs/SORT.md)
  and non-forcing traces.
* [Context tests](docs/results/contexts.json) matched 182 read-only
  observations and recorded three separate boundaries. The [symbol-order](docs/PARSER.md),
  [version](docs/VERSIONS.md), [builtin](docs/BUILTINS.md) and
  [regex](docs/REGEX.md) suites exercise focused cases. Suites can overlap.
* The [nixpkgs probes](Tests/corpus.nixpkgs.jsonl) include thirteen library
  observations and nine metadata fields of GNU Hello for each of three
  systems. The [module benchmark](Benchmarks/nixos-ids.nix) also forces a
  real NixOS module's complete user and group ID tables.

The package experiments import the unmodified top-level package source
directly with an explicit system, empty overlays and empty configuration.
The public entry also works with the experimental [version gate](docs/PROFILES.md).
With read-only planning the [graph comparison](docs/GRAPH.md) matched the
three pinned Hello targets on all 1,398 derivation observations, 10,326
direct references and 2,002 output paths. [Source projection tests](Tests/SourceView.py)
compare imports against actual copies in a disposable upstream store.
Only the oracle writes to its isolated scratch store. No NixLean plan has
been registered or built. See the [store study](docs/STORE.md).

## Operational differences

* The CLI accepts `eval`, `parse`, `compile`, `describe` and `graph`. `parse` includes scope
  checking and prints a Lean tree. `compile` prints structured instructions.
  Bare flake references, attribute installables, interactive evaluation,
  user configuration and upstream global command options are outside scope.
* `--expr` resolves relative paths against the working directory. `--file`
  accepts a local file or a directory with `default.nix`. Imports use
  `--root` and explicit `-I` entries. The default profile can read local
  files in that tree, independent of upstream Nix's pure-path policy.
  `--impure` exposes environment values, a clock and the host system.
  Home-relative paths require this flag and an absolute `HOME`.
  These options provide no process isolation. See [the host contract](TRUSTED_COMPUTING_BASE.md).
* Printed Nix text, lambda placeholders, cycle markers, formatting and
  diagnostic wording can differ. The JSON observer forces the requested
  structure. Use finite projections on recursive data and apply functions
  before comparing them. `--raw` uses string coercion. No store copying
  is performed. Text is UTF-8. Operations requiring an invalid UTF-8
  fragment are outside the domain.
* `--read-only` allows [path calculations](docs/DESCRIPTION.md) and syntactic
  context checks on store-shaped names. The default profile rejects
  operations requiring a copy. `--source-view` can project a local archive
  during the same evaluation. `--nixpkgs-compat` identifies this dialect
  explicitly, which may affect version-dependent expressions.
  It cannot check store existence. Names of dynamic outputs containing
  `!` can be rejected earlier than upstream. See [context boundaries](docs/CONTEXTS.md).
* Exit 0 means success, 1 a language or I/O error, 2 unsupported input or
  command usage, 3 a resource limit and 4 an internal error. Diagnostics
  include a category and source location where available. `--stats`
  writes one JSON record to stderr on success. Traces can share that stream.
* Default limits include 2,000,000 expression visits, 1,024 levels of
  evaluation depth and 1,000,000 heap cells. VM budgets instead check
  instruction count and block nesting. There are also bounds for source
  files, assembled strings, lists, numeric input, regex and parser depth.
  See [resource observations](SEMANTICS.md#resource-observations).
