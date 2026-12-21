# Recursive bindings and forcing histories

This part of [#11](https://github.com/Napolitain/nix-lean/issues/11) proves
properties of the Lean interpreter on a recursive group with one fresh
slot. The parsed group can contain a later direct alias to that slot.
The examples show the shape of the input AST.

| Input | Observation proved |
| --- | --- |
| `let x = x; in 42` | Returns the integer with the original suspension intact. Any signed 64-bit literal works. |
| `let x = x; y = x; in y` | Detects active reentry at the first right-hand side and memoizes that diagnostic. |
| `let x = [ x ]; y = x; in y` | Returns a singleton pointing back to its own address. Any finite number of head projections has the same result. |
| `let f = a: f; g = f; in g` | Returns a labeled closure. Any finite number of applications returns that closure without demanding its argument. |

## What the proof connects

The [binder theorem](../NixLean/Proofs/RecursiveBinder.lean) reduces
`Runtime.bindings` itself. The first declaration reserves a new address
even when an outer binding has the same name. The alias shares that address
before the suspension is installed. Both lookups resolve to the fresh
address. `enter` proves the handoff to an arbitrary body, and `unused`
proves the integer case to completion.

[Demand](../NixLean/Proofs/RecursiveDemand.lean) covers a suspended or
already memoized slot at any valid address. The proof follows the real
`force`, `runWork` and nested evaluation through success, recursion and
resource failures. It derives that the active slot remains live during
its body. `Protects` combines a legal `Heap.History` with preservation of
every enclosing active slot. Every other cell stays unchanged. After an
adequate demand, `settle` proves that every later legal heap gives the same
result when the slot is read again, including a cached recursion error.

[Histories](../NixLean/Proofs/RecursiveHistory.lean) prove `run_schedule` for
any finite list of depth allowances. A test client installs the group,
looks up the selected name and catches each actual demand's diagnostic,
retaining the returned machine. The [independent specification](../NixLean/Semantics/Recursive.lean)
predicts the whole sequence and final machine, including counters.

* Depth zero refuses the request, even for a cached result.
* Positive depth suffices for a cache hit. Starting a suspension at depth
  one leaves too little depth to enter the body.
* With body depth available, the cumulative expression limit is checked.
  At depth two a direct self reference can enter the body but cannot
  inspect the active slot. This attempt consumes an expression step.
* A resource failure restores the suspension without refunding consumed
  steps. With sufficient depth and one remaining step the demand settles.

The `term` theorem also proves the first demand through the actual `let`
expression, accounting for two additional visits to the syntax tree.
[Finite observations](../NixLean/Proofs/RecursiveObserve.lean) consume
each preceding result via `elemAt` at index zero or the actual `apply`.
They require one free cell, initial depth at least five, observation depth
at least three, and three expression steps plus one per application.
For `n` projections the machine records one force and `n` hits.

[Agreement](../NixLean/Proofs/RecursiveRelation.lean) with the independent
[small-step calculus](../NixLean/Semantics/Lazy.lean) covers ignored and
demanded self references and the recursive function. `unused_refines`
derives an empty demand log. `refines` derives a log containing just the
recursive slot and relates the final error or closure to the interpreter.
Each abstract application suspends a fresh failing argument. The concrete
observer supplies an arbitrary argument address. Neither machine demands
those arguments. Lists use the separate `Observe` relation because the
small-step calculus has no lists.

## Interleaving independent groups

The [schedule model](../NixLean/Semantics/RecursiveInterleave.lean) tracks
one cache bit per group and a shared count of starts, hits and expression
visits. Requests specify a group index and depth. The
[interpreter client](../NixLean/Proofs/RecursiveInterleave.lean) calls the
actual binder for each group and uses the address returned by the resulting
frame. Each group can have its own outer environment and a direct alias.
Different groups may reuse the same names.

`Interleave.exact_run` proves the results and exact reconstructed machine
for every finite schedule on any finite family that fits. Every demand
preserves all other groups, including suspensions restored after resource
failures. `Interleave.short_run` covers insufficient space. It gives the
exact heap with the successfully installed prefix and no started demands.
Both prove `Protects`.

The audit checks two permutations of the same six requests on a loop, a
list and a closure with only three expression steps available. In one
order the loop retries and memoizes a recursion error. In the other,
the closure finishes first and the loop stays suspended. Both orders
preserve a preexisting active cell. A third witness checks partial
installation. These are separate calls to the binder. Cross-references
between right-hand sides remain outside the fragment.

## Boundaries and checks

The theorems allow arbitrary outer environments, earlier cells, source
positions, primitives and file interfaces. They require empty redirects,
ordinary variable references other than `__curPos`, and distinct formal and
recursive names for the closure observation. The [kernel witnesses](../Tests/RecursiveAudit.lean)
include counterexamples to dropping the name conditions, a shadowed loop
with an enclosing active slot, heap and step exhaustion, retries at depths
`[0, 1, 2, 3, 1]`, and both productive cases for arbitrary observation counts.

These AST proofs leave parsing, forward aliases, general mutually recursive
groups, redirected overrides, arbitrary intervening jobs, host exceptions
and general divergence open. Active reentry is a finite language failure.
Exhausting a budget provides no evidence of divergence. The proofs use the
Lean definitions of arrays, maps and the evaluator's state and error
transformers. Execution still trusts [the compiler, runtime and host](../TRUSTED_COMPUTING_BASE.md).
The covered paths never invoke the file or primitive callbacks.

```sh
lake build NixLean.Proofs.RecursiveRelation NixLean.Proofs.RecursiveInterleave
lake env lean -DwarningAsError=true Tests/RecursiveAudit.lean
```

The dependency reports use `#print axioms`. The [sharing suite](SHARING.md)
independently tests observable aliases, equality, failure and trace order
against the pinned upstream executable.
