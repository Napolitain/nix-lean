# String dependencies in read-only evaluation

A Nix string can carry store dependencies independently of its text.
Serializing that text to JSON loses the distinction. [The context
suite](../Tests/Contexts.py) observes the text, `builtins.hasContext` and
`builtins.getContext` inside Nix before serialization. It also checks
operations that reject contextual strings, ordered traces, error categories
and exit status.

## Reproduce

Run from the repository root with the [differential sandbox](DIFFERENTIAL.md).
Each expression gets a new process and a five-second timeout. The script
requires Nix 2.35.6 and either macOS `sandbox-exec` or Linux Bubblewrap.

```sh
nix develop
lake build nixlean
python3 Tests/Contexts.py --report .work/contexts.json
python3 Tests/Contexts.py --oracle-only
python3 Tests/Contexts.py --case order. --case type.
python3 Tests/Contexts.py --show order.failure-0
```

The report includes the oracle version, system platform, native executable
digest, counts and any failures by case ID. Use `--show ID` to print the
exact expression. The oracle-only run checks outcome categories and
independent expected results for all eight combinations of the three
context fields. It skips the one NixLean-only default-mode check.

The harness starts Nix with `--store dummy:// --offline` and passes
`--read-only` to both evaluators for context comparisons. In [upstream
appendContext](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/primops/context.cc#L259-L327)
this skips checking that the store contains each path. The test keys have
dummy hashes and serve only as syntax samples. The suite never creates,
registers, fetches or realizes their targets. The
[NixLean implementation](../NixLean/Eval/Builtins/Context.lean) checks a
fixed `/nix/store` prefix in interpreter mode. The flag itself provides no
process isolation. The harness independently blocks networking and limits
filesystem visibility.

## Observations

The Darwin run against Nix 2.35.6 matched **182 of 182** primary cases.
The oracle produced 92 values, 40 context errors, 38 type errors, 8 throws
and 4 aborts. These are differential tests of a bounded set of inputs.
They establish neither store validity nor a proof of evaluator correctness.

| Case prefix | Cases | What the suite observes |
| --- | ---: | --- |
| `kinds.` | 16 | Opaque paths, all derivation outputs, named outputs, combinations, duplicates and unusual output names |
| `key.`, `invalid.` | 37 | Normalization, store alphabet, name length and malformed keys |
| `transform.` | 54 | Addition and removal of dependencies, interpolation, coercion, equality, string operations, JSON, regex and aliases |
| `context.`, `type.` | 50 | Invalid context operations, contextual names and arguments, multiline diagnostics and `tryEval` |
| `demand.`, `order.` | 25 | Partial application, unused values, repeated forcing, traversal order and competing errors |

Several details affect compatibility.

- `path = true` retains an opaque dependency on the normalized key. A true
  `allOutputs` or a nonempty `outputs` list additionally requires the
  original spelling of the key to end in `.drv`.
- `addDrvOutputDependencies` accepts a single opaque derivation path or an
  existing all-outputs dependency. Even a single named output fails.
  `unsafeDiscardOutputDependency` converts all-outputs dependencies to opaque
  paths while retaining named outputs.
- A zero-length substring retains context. `concatStringsSep` includes the
  separator's dependencies even for an empty list. `replaceStrings` retains
  dependencies of the subject and used replacements.
- `toJSON` carries contexts into the result. `fromJSON` requires context-free
  input. Regex captures lose context, while an unmatched `split` returns the
  original contextual string in a singleton list.
- Attribute traversal can follow symbol creation order. An earlier unused
  binding can therefore change which error surfaces in `appendContext`.
  The `order.` probes avoid a shared prelude that would preallocate the keys.

## Representation and cost

A context is a [list without repeats](../NixLean/Runtime/StringContext.lean)
that stands for a set. Combining two contexts adds the missing entries of
the shorter one to the longer one, which stays shared. Up to eight new
entries are compared directly. Larger operands use a hash table.

Earlier versions concatenated both lists and compared all pairs of entries
on every append. Building a string from `n` contextual pieces then took
cubic time. On an M-series Mac, appending 2,000 strings that each carry one
derivation fell from 13.2 to 0.13 seconds for the whole command, including
the 2,000 derivations.

[`mem_merge`, `mem_gather` and `mem_distinct`](../NixLean/Proofs/StringContext.lean)
prove that each operation keeps exactly the dependencies of its operands.
The `nodup` theorems prove that no operation introduces a repeat. The order
of entries can differ from earlier versions. `getContext` sorts its keys and
derivation inputs use ordered sets, so it is not observable.

## Three explicit boundaries

These probes are reported separately and excluded from the match count.
Without `--read-only`, NixLean rejects a nonempty `appendContext` argument
with exit 2 and `unsupported`. The two other probes use the output name
`a!b`. Upstream's [context encoding](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/value/context.cc)
uses `!` for dynamic derivations. In this example Nix can force the string
with `seq` and reports the disabled experimental feature when `getContext`
decodes it. NixLean rejects the output name during construction in both
probes. The difference in forcing behavior is intentional and observable.
