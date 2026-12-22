# Observable sharing

Nix programs can observe a change in sharing even when both evaluations
produce functions with identical behavior. [Nix 2.35.6
equality](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/eval.cc#L2928-L3003)
forces both operands and recognizes identical value locations before
descending into their contents. An immediate function comparison is false,
but two lists containing the same function binding can compare equal.

The [sharing suite](../Tests/Sharing.py) runs each expression in a fresh
process under the [differential sandbox](DIFFERENTIAL.md), with the network
disabled and a five-second timeout. It compares JSON values, ordered traces,
error categories and exit status. Functions remain inside Nix. The tests
make no assumptions about heap addresses in the Lean implementation.

```sh
nix develop
lake build nixlean
python3 Tests/Sharing.py --report .work/sharing.json
python3 Tests/Sharing.py --case matrix.closure --case repeated.
python3 Tests/Sharing.py --show matrix.list-map.function
```

## What the tests demand

The matrix runs 70 transformations under three observers. Every transformation
produces a singleton list `xs` when its input `f` is a plain integer. The
observers replace that integer with more revealing inputs.

- **Function** compares `xs` to `[ f ]`, tests `builtins.elem f xs`, adds a
  second list layer and checks `xs == xs`.
- **Failure** makes `f` throw. Separate calls to `tryEval` observe the list
  itself, its length, nested equality, direct equality, its head and `f`.
- **Descendant** makes `f` a set with a throwing field. Equality can skip
  that field for a shared element. `deepSeq` reaches the field even when
  the equality succeeded.

A trace on the input must fire exactly once. The descendant test also
requires exactly one trace from the field. The pinned oracle illustrates
why a single equality test cannot characterize laziness.

| Expression for `xs` | `xs == [ f ]` with a function | Can force `xs` when `f` throws? | Can compare to `[ f ]` without forcing the throwing field? |
| --- | --- | --- | --- |
| `(v: [ v ]) f` | true | yes | yes |
| `[ ((v: v) f) ]` | false | yes | no |
| `map (v: v) [ f ]` | false | yes | no |
| `builtins.concatLists (map (v: [ v ]) [ f ])` | true | yes | yes |
| `builtins.filter (_: true) [ f ]` | true | yes | yes |
| `builtins.sort (_: _: false) [ f ]` | true | no | yes |

## Results and limitations

On Darwin, the rebuilt interpreter matched all 274 cases against Nix
2.35.6, including exact trace text for the rendering probes.

| Group | Matched | Scope |
| --- | ---: | --- |
| `matrix.` | 210/210 | Aliases, lexical closures, defaults, projections, list and attribute operations |
| `repeated.` | 12/12 | Repeated failed demands through separate projections, with distinct failures as a control |
| `assert.` | 8/8 | Diagnostic evaluation of failed equalities and preservation of shared operands |
| `sort.` | 14/14 | Comparator calls on ascending, descending and mixed inputs of lengths 3, 16, 17 and 34, plus two conditional throws |
| `render.` | 30/30 | Trace rendering of repeated values, active and completed cycles, constants, floats, functions and failures |

Two probes are useful when debugging changes to evaluation order.
A [failed equality assertion](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/eval.cc#L1878-L1899)
reevaluates the syntactic comparison to build its diagnostic. In
`assert.memoized` the trace is `outer, shared, outer`. The middle binding
stays memoized. In `sort.unused`, comparing 3 against 1 would throw, but
[Nix's sort](https://github.com/NixOS/nix/blob/2.35.6/src/libutil/include/nix/util/sort.hh#L215-L296)
never makes that comparison on the already ordered list `[ 1 2 3 ]`.

In `render.lambda` the binding name and definition site survive forcing.
In `render.copied-set` the identity function returns a set whose second
appearance prints as `«repeated»`. The corresponding list case prints
the list twice. The cases for `x // {}` and `{} // x` preserve the
original set identity. Removing no fields via `removeAttrs x []` creates
a distinct set. All these cases must agree with the live oracle.

Use `--oracle-only` to check only Nix and the suite's expected outcome
shapes. These results are empirical and cover only the listed probes.

[Function projections](PROJECTION.md) covers comparisons between selected
fields and what happens when a failed value is demanded again.
