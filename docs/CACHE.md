# Incremental evaluation of pure scalar terms

[The prototype](../NixLean/Runtime/Cache.lean) reuses the result of a fixed
[`Core.Term`](../NixLean/Semantics/Scalar.lean) when its free inputs still
match. A batch can retain some results while recomputing others. This is
a pure Lean API for in-memory experiments. The CLI does not use it.

## What changes trigger work?

Inputs are a finite list of names paired with **already materialized**
scalar outcomes. The first occurrence of each name wins. An outcome is a
scalar or a complete diagnostic. The caller must supply a fresh input list
when an external value changes.

For example, consider five independent queries with `x = 20`, `y = 22` and
no binding for `z`. The table follows [the executable example](../Tests/Cache.lean).

| Query | Initial answer | Change x to 21 | Then add z = "λ" |
| --- | --- | --- | --- |
| `x + y` | 42 | Recompute 43 | Reuse 43 |
| `x + x` | 40 | Recompute 42 | Reuse 42 |
| `y` | 22 | Reuse 22 | Reuse 22 |
| `let x = 40; in x + y` | 62 | Reuse 62 | Reuse 62 |
| `z` | Undefined | Reuse error | Recompute "λ" |

`start terms inputs` evaluates each term once. Use `refreshBatch items newInputs`
to obtain a new list of entries. `hits` gives one Boolean per query and
`answers` returns the ordered outcomes. The two edits above give
`[false, false, true, true, true]` and `[true, true, true, true, false]`.

## Cache identity and validation

* `Entry term` is indexed by the exact term, including all positions stored
  in that term. Lean's type checker prevents supplying that entry for a
  different key. Editing a term requires a fresh entry. The batch API
  packages each key with its own correctly typed result.
* A miss records the first visible input for each syntactically free name.
  Repetitions are deduplicated. A lexical binder removes its name from the
  body dependencies. Its right-hand side still refers to the outer scope
  in the nonrecursive `Core.Term.let1` representation.
* A missing input is stored as absent. It differs from a present input
  that returned an error, even when both would produce identical messages
  at one use site. Diagnostics compare category, message, source, line and
  column. Scalar values compare by type and exact content.
* The guard reads only saved names. On a hit, `refresh` returns the existing
  entry. It does not evaluate the term or rebuild its environment. A miss
  recomputes from the new inputs and records a replacement snapshot.
* The snapshot is conservative. A reference in an unchosen branch counts
  as a dependency. An edit there can cause an unnecessary miss, even when
  the resulting scalar happens to be unchanged.

## Formal guarantee

The [main theorem](../NixLean/Proofs/Cache.lean) quantifies over every
terminating scalar term, any previous entry or a cold start, and an arbitrary
new input list.

```lean
theorem refresh_correct (term : Term) (prior : Option (Entry term)) (new : Inputs) :
    (refresh term prior new).entry.answer = eval term (environment new)
```

Each entry carries a proof in `Prop` that **some earlier input list** produced
both the stored snapshot and its answer. Lean erases this evidence at runtime.
The old environment can be forgotten. The invariant imposes no relationship
between previous inputs and the next request.

`dependencies_exact` shows that membership in the saved name list is equivalent
to the independently defined `Term.free` test. `same_exact` proves that the
executable comparison is exact. `matches_snapshot` characterizes a match
by agreement on all free names. The proof transfers that agreement to
[the scalar semantic congruence theorem](../NixLean/Proofs/Scalar.lean)
and derives equality of complete observations, including failures.
`guard_exact` then relates the guard to validity under the new environment.

`refresh_valid` proves that the updated entry satisfies its invariant for
the current inputs. `hit_exact` characterizes hits after arbitrary valid
prior updates. `repeat_hit` proves that a second request with identical
inputs reuses the entry. `batch_correct` proves preservation of the key
sequence, agreement with fresh results in order and validity of every
refreshed entry.

## Reproduce

Run from the repository root in `nix develop`.

```sh
lake build NixLean.Proofs.Cache
lake env lean -DwarningAsError=true Tests/CacheAudit.lean
lake env lean -DwarningAsError=true --run Tests/Cache.lean
```

The [dependency audit](../Tests/CacheAudit.lean) includes kernel-reduced
witnesses for selective reuse and absence becoming an explicit failure.
It uses only Lean's standard `propext`, `Quot.sound` and `Classical.choice`
axioms. The executable suite exercises four batches, focused edge cases
and 1,728 ordered transitions over 12 terms and 12 possible input lists.

## Limits

The prototype uses list lookups and a static dependency set. A separate
[native benchmark](INCREMENTAL-BENCH.md) measures reuse after a single edit.
The proofs establish no cost bounds for large expressions.
The formal guarantee assumes a fixed scalar semantics and the supplied
materialized inputs. It does not cover recursive heaps, closures, imports,
filesystem state, store paths, string contexts, flake inputs, configuration
changes or dynamic effects. There is no serialization, persistence, daemon
or cross-process cache. A disk-backed implementation would need its own
trusted entry validation, versioning and invalidation model before using
external entries. A stored result and a list of names alone cannot establish
the provenance invariant.
