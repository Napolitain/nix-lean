# Named attribute paths and shallow updates

The [Lean proofs](../NixLean/Proofs/Selection.lean) cover the actions used by
the [reference evaluator](../NixLean/Eval/Interpreter.lean). A key question
is whether looking up a name forces its value. This matters when an otherwise
unneeded field throws or refers back to itself.

## What gets forced

`named` proves that [Runtime.select](../NixLean/Eval/Bindings.lean) agrees
with a recursive specification for **every list of static names**. It
quantifies over the environment, position, base expression, fallback, mode
and recursive operations. The conclusion is equality of Lean actions,
including state changes and errors. It requires no successful base lookup
or cached heap. `eval_path` connects this to both surface operations when
one expression step remains for entry.

The specification evaluates the base once. At each set, a successful lookup
passes a deferred force of the selected address to the remaining path.

| Observation | `s.a.b` | `s.a.b or e` | `s ? a.b` |
|---|---|---|---|
| Both names exist | Force `b` | Force `b` | Return true without forcing `b` |
| A name is missing | Missing attribute | Evaluate `e` | Return false |
| A lookup needs a set and gets a different type | Type error | Evaluate `e` | Return false |
| Evaluating `s` or forcing `a` fails | Propagate | Propagate | Propagate |

The fallback runs in the original environment with the state reached at the
miss. A failure from an existing final field bypasses the fallback.
`present`, `missing` and `intermediate_error` specialize these rules to
specific return states. In these corollaries and `cached_path`, each
premise supplying an action result requires equality to a pure IO return.
The machine may change, but this excludes externally effectful base runs.

`cached_path` gives an exact cost in heap hits after a successful base action.
For a path of length `n ≥ 1` with all names present and intermediate sets
already cached, the test adds exactly `n - 1` hits and leaves the rest of the
machine unchanged. Selection then invokes the actual final force with that
state. The theorem imposes no condition on the terminal cell. Other cells
may include suspended work, failures or cycles.

## Which binding wins

`merge` and `merged_selection` cover the [actual update operation](../NixLean/Eval/Operators.lean).
The operands must return sets with specified post-states through pure IO
returns. The right side runs first and the left starts from its resulting
state. For every name the right address wins when present,
otherwise the left address is used. Neither field is forced by the merge.
The identity counter advances once if both tables are nonempty. The theorem
includes empty operands and allows arbitrary paths after the selected name.
`merge_error` shows that a failed right operand bypasses the left.

Separately, `site_override` proves that the position merge helper cannot
resurrect an old binding location when the replacement lacks one.

## Reproduce

```sh
lake build NixLean.Proofs.Selection
lake env lean -DwarningAsError=true Tests/SelectionAudit.lean
```

The [kernel witnesses](../Tests/SelectionAudit.lean) parse five expressions
and run the actual interpreter on explicit lexical frames and heaps. They
check `s ? a.b` for an arbitrary leaf cell, propagation of an arbitrary cached
error through both `s.a.b or 42` and `s ? a.b.c`, the missing-key result of
`s.x or 42`, and `(l // r).a or 99` with a right value of 42 and an arbitrary
shadowed cell. All 18 dependency reports use only Lean's standard
`propext`, `Classical.choice` and `Quot.sound`.

The proofs leave recursive operations as parameters or use the existing
cached-force theorem. They establish no general parser theorem, correctness
of dynamic names, creation of recursive sets, termination of arbitrary
thunks or equivalence to an external Nix implementation.
