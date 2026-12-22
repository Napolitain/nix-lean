# Simple lambda frames

The interpreter represents a lexical scope as a chain. A table node holds
an ordered attribute map and its parent. A parameter node holds a name,
the existing argument address and its parent. A match on a parameter
returns that address directly. A miss continues at the parent. The chain
ends before the separate list of dynamic `with` scopes.

Only a simple formal in [`bindArg`](../NixLean/Eval/Bindings.lean) creates
a parameter node. Patterns, aliases, defaults, recursive bindings, imports
and globals keep their existing tables. The direct node avoids constructing
and querying a singleton tree. Lookup remains linear in the number of
frames visited. This is a representation change to the internal Lean
`Env.frames` field. Nix source syntax is unchanged.

A table made by a pattern, `let` or recursive set also carries a
[64-bit mask](../NixLean/Runtime/NameMask.lean) with one bit for each of its
names. The bit follows from the length and three bytes of a name. Most tables
do not bind the name that a lookup asks for, and a missing bit then replaces
the string comparisons in that table. The mask contains a proof that it covers
every name of its table. `Frames.lookup` itself does not mention masks, and
`Frames.lookup_eq_fast` proves that the compiled scan returns the same address.

## Comparison

```sh
lake build nixlean retention
expr='let f = (x: _: x) (builtins.trace "once" 21); in f 1 + f 2'
.lake/build/bin/nixlean eval --stats --expr "$expr"
.lake/build/bin/nixlean eval --stats --no-direct-frames --expr "$expr"
```

Each command prints `42` and emits a single `trace: once` line. The second selects a
singleton table on each simple application. The interpreter reports
`directFrames` in its statistics. Both modes use the chain traversal, so
a comparison against the former list traversal needs the earlier revision.
The historical CSV adapter accepts older records without this key and
requires the default when the key is present. The retention tool counts
one logical frame and field for each captured parameter in either mode.
Object sizes and performance require separate measurement.

## Proofs and checks

[`Frames.lookup_tables`](../NixLean/Proofs/Frames.lean) proves that every
key in every mixed chain returns the same optional address as the previous
list-of-tables search. The proof model reconstructs a singleton table for
each direct parameter. `lookup_frames` relates the complete lookup actions
when the reconstructed tables and dynamic scope chains agree.
`delay_table_alias` preserves an ordinary bound name's address after
redirects without evaluating it.

`apply_variable_tables` relates actual simple-lambda application with a
variable body to evaluating that body in the table-only environment after
charging the application. This covers arbitrary names, heaps, labels,
dynamic scopes and expression budgets. The [sharing proof](LEXICAL.md)
still covers both parameter modes. General equivalence of arbitrary
closure-valued results and all subsequent observations remains open.

[Kernel witnesses](../Tests/FramesAudit.lean) exercise both layouts,
aliasing, recursive reentry and a read through a dynamic scope. CLI cases
check results, traces, demand counts and diagnostics across the frame and
dispatch choices.

```sh
lake build NixLean.Proofs.Frames
lake env lean -DwarningAsError=true Tests/FramesAudit.lean
python3 scripts/test_cli.py CLI.test_direct_frames CLI.test_frame_census
python3 scripts/bench_test.py Integrity.test_frame_switch_schema
python3 scripts/audit.py
```
