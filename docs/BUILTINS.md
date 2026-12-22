# Builtin compatibility

[The machine-readable matrix](../builtins.json) lists all 116 names exposed
by the pure Nix 2.35.6 evaluator with `nix-command` and `flakes` enabled.
[The Lean catalogue](../NixLean/Builtins.lean) supplies the runtime
registrations. `__curPos` is a lexical name outside the builtin attribute set.

| Population | Implemented | Limited | Unavailable |
| --- | ---: | ---: | ---: |
| Pure inventory | 63 | 34 | 19 |
| [Initial priorities](../PROJECT.md#phase-e--builtins) | 29 | 7 | 0 |

An **implemented** operation has working behavior and checked examples in
the documented interpreter domain. A **limited** operation has a specific
restriction described in its row. **Unavailable** names remain visible
in the namespace. Forcing one produces exit 2 with a located
`error[unsupported]` diagnostic. An unused reference can stay suspended.

These classifications describe the reference interpreter. They provide
empirical evidence only. They do not establish full compatibility or
extend the subset accepted by the bytecode compiler.

The classifications describe default availability. Additional modes can
enable entries otherwise reserved for compatibility, including
`derivationStrict`, `toFile`, `path` and `filterSource` in read-only
evaluation and the two dialect labels in the [nixpkgs profile](PROFILES.md).
The [TOML reader](TOML.md), SHA-256 operations, placeholders and
ordered warning observations are also tested independently.

The matrix covers the default namespace. The interpreter's `--impure` flag
adds `currentTime` and `currentSystem`, exposed as `__currentTime` and
`__currentSystem` in lexical scope. All 118 entries appear in that mode.
Time is sampled once per invocation. The system string comes from Lean's
OS query on the three flake platforms. Nix settings that override
the host system are outside this model. The same opt-in allows `getEnv`
to read the process environment, which can include secrets. Use a sanitized
environment for untrusted input. The differential harness supplies only
its [controlled variables](../scripts/nix_oracle.py).

`storeDir` identifies the fixed `/nix/store` namespace used by the
[context validator](../NixLean/Eval/Builtins/Context.lean). This value
grants no filesystem or daemon privileges. The read root still applies.

## Reading the matrix

Each entry records the attribute `name`, lexical `global`, upstream argument
count `arity` (zero for a value), `status`, an `initial` priority flag,
a short `scope` description and executable `tests`. Upstream arity remains
visible even where Lean reserves the name with `none`.

The first example for each available operation demonstrates a value,
except for `abort` and `throw`, which demonstrate their respective errors.
Follow a test ID into the [core](../Tests/corpus.jsonl),
[extended](../Tests/corpus.extended.jsonl),
[regression](../Tests/corpus.regressions.jsonl) or
[primitive](../Tests/corpus.primitives.jsonl) suites, or the
[supplementary examples](../Tests/builtin-examples.jsonl).
For unavailable entries, `unavailable.NAME` identifies the checker's
generated rejection probes for both ways of naming the builtin.
The separate [unsupported cases](../Tests/corpus.unsupported.jsonl)
also exercise restrictions within available operations.

[Entry selection in `listToAttrs`](NAME-WINNERS.md) covers duplicates, error
order and source positions.
[Read-only context cases](CONTEXTS.md) use the same explicit flag on Nix
and NixLean. The matrix runner selects this mode for examples marked
`"readOnly": true`. The two evaluators can attach named dependencies
without querying a store. These tests make no claim that the objects exist.

The priority operations with narrower scope are `import`, `readFile`,
`pathExists`, `trace`, `toString`, `toJSON` and `fromJSON`. Local reads
stay within the configured root. Coercions such as `builtins.toJSON ./text.txt`
require explicit [source encoding](SOURCE-PATHS.md). The `derivation`
constructor exposes lazy metadata by default. Forcing `drvPath` or
`outPath` requires [read-only planning](DESCRIPTION.md). The
[CLI tests](../scripts/test_cli.py) cover file-backed source positions
in addition to the matrix's expression-level `unsafeGetAttrPos` cases.

## Checking the inventory

Run these commands from the repository root with Python 3.9 or newer.

```sh
python3 scripts/builtin_matrix.py
lake build nixlean
python3 scripts/builtin_matrix.py --check
python3 scripts/builtin_matrix.py --oracle
```

The first command validates structure, catalogue membership and
registration, priorities and example references. The `--check` option
adds native execution. It uses the standard library, trusted repository
inputs and the compiled CLI, with no external evaluator or network
dependency. Use `--binary PATH` to select another NixLean executable.

* The checker observes `builtins.attrNames builtins`, checks both names for
  every registered value or function and checks the types of partial
  applications up to the declared arity.
* It executes 224 distinct linked examples. For each of the 97 available
  entries it also swaps the first example's selected reference between
  its namespace and lexical spelling. A trace marker must appear when the
  replacement is forced. The original observation and ordered traces must
  otherwise agree. The reference substitution is a targeted textual edit
  of these selected examples.
* For every unavailable entry, both direct references must fail with a
  diagnostic naming that builtin and empty standard output. Counting a
  list of all such references checks that unforced elements stay lazy.

The optional `--oracle` runs the native checks and the equivalent example
and inventory probes in the [differential sandbox](DIFFERENTIAL.md).
It requires the pinned Nix executable and a working OS sandbox. The
oracle determines membership by evaluating the pure namespace. Its
`__dump-language` metadata includes additional impure and experimental
operations, so the checker uses that output only to verify arities.
The pinned source supplies the four omitted arities for
[`appendContext`](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/primops/context.cc#L327),
[`derivation`](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/primops/derivation.nix),
[`derivationStrict`](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/primops.cc#L1887)
and [`fetchMercurial`](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/primops/fetchMercurial.cc#L100).
