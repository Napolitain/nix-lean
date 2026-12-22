# Assigning field addresses in key order

[`Runtime.fieldIndex`](../NixLean/Runtime/FieldIndex.lean) accepts a
`Std.TreeMap String α`, a starting address and a stride. It returns a
`Std.TreeMap String Nat`. At zero-based rank `k` in the input's
`toList`, the result maps that key to `start + stride * k`.

Suppose the next free address is 11 and an ordered traversal appends two
cells per key, a name and a delayed application. `fieldIndex fields 12 2`
selects the second cell of each pair. A three-cell layout with the delayed
application last would use `fieldIndex fields 13 3`.

| Ascending key | Rank | Two-cell layout | Three-cell layout |
| --- | ---: | ---: | ---: |
| `a` | 0 | 12 | 13 |
| `b` | 1 | 14 | 16 |
| `c` | 2 | 16 | 19 |

## Algorithm

At a node, the cached size of its left subtree gives the number of earlier
keys in this subtree. Compute `here = start + stride * left.size`. The
left subtree starts at `start`, the right one at `here + stride`. Keep the
key, children in the same positions and cached size. The input values are
never inspected. The implementation uses Lean's internal
`Std.DTreeMap.Internal.Impl` API to preserve the shape of the tree. Changes
to that API may require updating this module when upgrading Lean.

Each node receives one visit. This gives linear work for machine-sized
indices and stack depth proportional to the tree height. Larger `Nat`
values have additional arithmetic costs. The index builder performs no
key comparisons, sorting or insertions. An allocation fold and index
construction together can still require two traversals. Timing the full
operation is a separate empirical question.

## Verified properties

The [proofs](../NixLean/Proofs/FieldIndex.lean) apply to all input tree maps,
starts and strides unless a condition is specified.

* `fieldIndex_sameKeys` provides the library's structural `SameKeys`
  relation. This also establishes the output's tree invariants. The keys
  and size agree with the input.
* `fieldIndex_toList` identifies the result with `List.mapIdx` over the
  ordered input. `fieldIndex_lookup` characterizes successful lookups in
  both directions, and `fieldIndex_missing` covers absent keys.
* `fieldIndex_equiv_insertAll` proves agreement with a sorted fold that
  starts from the empty map, inserts entries and advances its counter.
  `TreeMap.Equiv` includes equality of all lookups and ordered entries.
  Insertion may produce a different tree shape.
* `fieldIndex_equiv_collect` proves that separating index construction
  from an ordered fold preserves the final state and all field addresses.
  The pure update may inspect the state, key and payload. It must advance
  the next address by the same stride on every step, independently of the
  result map.
* Positive stride gives distinct addresses for distinct keys.
  `fieldIndex_offset` puts every selected cell in the allocated interval
  `[base, base + stride * fields.size)` when `start = base + offset`
  and `offset < stride`. Stride zero maps every key to `start`.

## Interpreter integration

The [batch proofs](../NixLean/Proofs/FieldIndexBatch.lean) specialize
the traversal to the actual [runtime functions](../NixLean/Runtime/MappedFields.lean).
For every old heap, a successful batch preserves all old cells, follows
the legal heap protocol and finishes within the configured allocation
limit. Its result has the same addresses as a loop inserting after each
append. Every name cell contains the correct string with an empty context.
The application cell is suspended. In the three-cell case the middle
cell holds the grouped addresses in reverse of the accumulator order.
The compact binary call runs exactly the same `runWork` action as its
two-element argument list representation.

The [loop proofs](../NixLean/Proofs/FieldIndexLoops.lean) compare the
production [`mapAttrs` and `zipAttrsWith`](../NixLean/Eval/Builtins/Attrs.lean)
to the checked implementations that allocate one cell at a time.
`mapAttrs_equiv_checked` and `zipAttrsWith_equiv_checked` quantify over
all recursive operations, argument addresses and source positions. They
prove equality in `EvalM` for every initial machine and budget. The
observation records the returned field map as its sorted entries. It keeps
source positions, set identity, the complete machine including the heap
and name table, and diagnostics unchanged. Both sides use the same
configuration and recursive callbacks. The comparison removes just the
batch shortcut from each builtin.

The kernel checks the connection to the production code by definitional
equality. With room for the whole batch, induction on the ordered entries
shows each checked allocation succeeds and yields the specified cells.
With the switch off or insufficient capacity the batch returns `none`
without changing state. Both paths then run the same checked loop,
including any successful prefix before an allocation error.

The [context proof](../NixLean/Proofs/FieldIndexContext.lean) gives an
elimination rule for that observation. `bind_equiv` proves exact equality
after any consumer that gives the same action for `TreeMap.Equiv` field
tables with equal positions and identity. The consumer may force thunks
and change the machine. An instance covers every nonempty named path
through [the interpreter's selection loop](SELECTION.md), including
existence checks and defaults. An empty path can return the original
table and therefore does not meet the same structural equality condition.

The `zipAttrsWith` proof uses the library theorem for sorted map iteration.
Its required monad laws are proved locally from Lean's `EST` definition
of `IO`. Execution on a real host still relies on the
[trusted components](../TRUSTED_COMPUTING_BASE.md). This comparison does
not prove the shared grouping algorithm against upstream Nix, the
correctness of user callbacks, or equivalence under arbitrary consumers
that inspect tree structure.

The [audit](../Tests/FieldIndexAudit.lean) includes arbitrary array folds
appending pairs and triples, an empty tree, out-of-order inserts,
replacement, a missing key and zero stride. The builtin witnesses test both
`linearFields` settings with exactly enough room and with one cell missing.
They check the retained heap on failure and use active input slots to
detect premature forcing. The zip witness checks the order of two
different addresses grouped under the same name. The selection witnesses
check an unused zipped application, a missing key that takes a default,
and a failing mapped application whose error is memoized despite a default.

```sh
lake build NixLean.Proofs.FieldIndexContext
lake env lean -DwarningAsError=true Tests/FieldIndexAudit.lean
```

## Runtime controls and observations

The default interpreter shares an immutable record of operations per
recursion depth. Each record closes over its primitive table and the
record of the next depth. All of them are built before evaluation. A
delayed reference made every step slower: the runtime marks the value of a
thunk as shared between threads and then counts references to it with atomic
instructions. No environment, heap, expression
or evaluation result is cached here. In [Interpreter.lean](../NixLean/Eval/Interpreter.lean),
`sharedOperations_eq` proves equality of the records at every depth.
`runWith_sharedOperations` lifts this to the complete IO action for any
observer, including errors, counters and the reported final heap size.
[DispatchAudit.lean](../Tests/DispatchAudit.lean) checks both dependencies.

| Disable with | Change in execution |
| --- | --- |
| `--no-shared-ops` | Recreate the dispatch record on descent. |
| `--no-compact-fields` | Allocate separate immutable key payloads and store delayed calls with an argument list. |
| `--no-linear-fields` | Insert each output field after its checked allocation. |

Each field keeps a fresh address in either key representation. The
canonical string payload and individual call action are proved locally.
Equivalence of arbitrary programs across the two compact representations
remains open. [Fields.py](../Tests/Fields.py) compares results, failures,
demand and traces in all eight combinations.

```sh
lake build nixlean retention
expr='let f = builtins.mapAttrs (n: x: n + toString x); in f { b = 2; a = 1; }'
.lake/build/bin/nixlean eval --stats --json --expr "$expr"
.lake/build/bin/nixlean eval --no-shared-ops --no-compact-fields --no-linear-fields --stats --json --expr "$expr"
.lake/build/bin/retention "$expr"
.lake/build/bin/retention --reference "$expr"
python3 Tests/Fields.py
```

The auxiliary census runs after JSON demand in a separate process with
pure globals. It counts logical references to frames and their entries.
Many closures can refer to the same underlying tree. These counts cannot
be added together to estimate physical allocation or resident memory.
The measurement scripts use independent OS resource accounting.
