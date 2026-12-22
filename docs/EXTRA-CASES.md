# Additional feature controls

The supplemental manifest covers 36 inputs at two sizes. Its predictions
are hypotheses. These checks collect no performance results. Keep this
grid separate from the historical 48 cases and retain both sample sizes
when reporting changes.

## Cases

| Group | Cases | What the result observes |
|---|---:|---|
| calls | 6 | Three-argument application, partial reuse, a functor, explicit and defaulted parameters with an alias and a captured binding, and signature reflection |
| demand | 6 | Shallow and successful deep traversal, a productive cycle, caught assertions and throws, and duplicate removal in a transitive closure |
| attrs | 6 | Dynamic lookup, missing keys, removal, dense intersection, optional collection and first-wins handling of duplicates |
| lists | 4 | Ordered partition, four string keys, expansion into pairs and early termination before a throwing element |
| numbers | 4 | Signed floor and ceiling, decimal formatting, near-boundary division and a live constant product beside a dormant overflow |
| strings | 4 | UTF-8 byte slicing, list coercion, package names and regex splits with optional captures |
| data | 2 | The same nested records from a JSON array and TOML array of tables |
| digest | 2 | Complete SHA-256 text digests of indexed short and long messages, checked with Python's standard library |
| contexts | 2 | Text and dependency maps after slicing a retained or discarded string context |

Each input doubles its work units at the larger size. The unit counts
refer to the input or requested result. They do not estimate internal VM
instructions. All observations use typed JSON, including entire arrays,
attribute sets, numeric values and nullable regex captures. A success with
an altered item, even at the same array length, fails the independent
answer check.

The first five call cases request identical typed arrays. Other matched
answers include successful shallow, deep and cyclic forcing, caught
assertions versus throws, removal versus dense intersection and JSON
versus TOML. Catching exactly three failures per four attempts exercises
error handling without timing a failed process. These are whole-expression
controls. Outputs also cost time to serialize, especially for dependency
maps. Successful `deepSeq` returns the same integer as `seq`. An untimed witness
injects a throw first into the inner list, then into the nested field.
In both variants only the deep traversal should fail. Pair these checks
with separate force counters when interpreting measurements.

## Reproduce the checks

Use the project's pinned development shell, a release binary and the
existing differential sandbox. Run these checks from the project root.

```sh
python3 -B scripts/extra_cases_test.py Integrity -v
FEATURE_BINARY="$PWD/.lake/build/bin/nixlean" python3 -B scripts/extra_cases_test.py -v
```

Set `FEATURE_CANDIDATE` to a second executable to compare two releases
in the same invocation. Set `LIX` to the Lix `nix` executable to include
it. Each absent optional binary is reported. The execution test checks
versions and stable executable hashes, runs sequentially in the sandbox
and checks every answer with `benchmark.check`. The two context cases
pass `--read-only` on all engines. Their all-zero key exercises syntax
only. No store lookup, registration, build or source file is needed.
Upstream evaluations run offline against the dummy store.

The full four-binary run includes 288 common interpreter observations,
16 extra VM observations across the four VM modes and 12 interpreter
switch checks. Only the integer guard lies in the scalar VM domain.
The remaining cases need unsupported VM features such as compound
values, builtins or indirect calls. The four optimization controls cover
shared dispatch for curried and partial applications, the intersection
algorithm and folding the live product. The compatibility checks run each
variant once. A repeated switch experiment requires matching repetition
counts on the compared variants.

## Adapter and scope

`extra_cases.examples(scale)` returns the same pair of case and metadata
dictionaries as `feature_bench.examples("micro", scale)`. The first
component of each name identifies its group. The adapter exposes
`workloads(scale)` and `metadata(scale)` separately too. A future collector
should use a distinct suite identifier and include this module's digest in
its provenance. The existing historical runner and reports stay unchanged.

A separate compatibility witness evaluates the following expression.

```nix
let a = { f = x: x; };
in [ (a.f == a.f) ([a.f] == [a.f]) ([a] == [a]) ]
```

Nix 2.35.6 and both checked NixLean builds return
`[false,false,true]`. Lix 2.95.4 returns `[true,true,true]`.
Each binary must match its recorded observation. This example has no
common answer and is excluded from the comparable grid. Real file reads,
imports, registration, builds, malformed programs, uncaught failures and
Snix-specific output adaptation also lie outside this suite. Keep those
as separate compatibility or integration experiments.
