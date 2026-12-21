# Lazy unary calls in map and genList

Both builtins defer exactly one application per result element. The function
and argument addresses fit directly in `Work.call1 f x`. The interpreter
previously retained `Work.call f [x]`, including a one-element list. Calling
a packed thunk forces the function and applies it to the original argument
address. A second result for the same argument still gets a distinct thunk.
The strict predicate calls in `filter` and the binary calls in `mapAttrs`
and `zipAttrsWith` stay on their respective paths.

## Allocation and limits

The [allocator](../NixLean/Runtime/Calls.lean) runs after the existing
argument checks. Empty `map` skips the function check. `genList` rejects
negative lengths first and still checks the function for length zero.
For an initial heap of size `h`, the order is as follows.

| Input | Cells appended for item i | Returned address |
| --- | --- | --- |
| `map f xs` | A suspended application to the existing address `xs[i]` | `h + i` |
| `genList f n` | Integer `i`, then a suspended application to `h + 2*i` | `h + 2*i + 1` |

If every append fits, the allocator builds the heap and output array in
a pure loop and installs the heap in one state update. Otherwise it starts
the original checked sequence from the untouched machine. That preserves
the exact successful prefix on failure. In particular, if only the final
application fails to fit, its index remains on the heap. Exhausting the
budget on an index reports the default location of `ready`. Exhausting it on
an application reports the builtin call site.

The loop reads both fields of its accumulator before the first heap push.
This gives Lean a chance to release the accumulator and reuse the arrays.
A separate reference to the same array can still require a copy. Timing,
resident memory and compiler optimizations require independent measurements.

## Switches and observations

Both options default to enabled. Use either or both interpreter flags with
`eval`, `describe` or `graph`. `--stats` reports the two booleans for every
interpreter run.

| Switch | Stats key | Effect |
| --- | --- | --- |
| `--no-compact-calls` | `compactCalls` | Use ordinary one-element argument lists. |
| `--no-batch-calls` | `batchCalls` | Check and append each cell separately. |

```sh
lake build nixlean retention
expr='builtins.length (map (x: x) (builtins.genList (n: n) 3))'
.lake/build/bin/nixlean eval --stats --expr "$expr"
.lake/build/bin/nixlean eval --stats --no-compact-calls --no-batch-calls --expr "$expr"
.lake/build/bin/retention --calls "$expr"
.lake/build/bin/retention --reference --calls "$expr"
```

The observation is `3`. All six applications remain suspended. With
`--calls`, the census groups the packed representation under `packed1` and
the ordinary representation under `call1`. Without it both count toward the
historical logical `call1` bucket. `--reference` disables the new switches
along with the earlier interpreter optimizations it controlled. Census
counts describe the final heap only. The historical benchmark CSV keeps
its columns. Its adapter accepts older records lacking both flags and
requires both enabled when reading newer default runs.

## Verified boundary

The [proofs](../NixLean/Proofs/Calls.lean) distinguish the two transformations.

- `runWork_unary` gives equality of the complete application actions for any
  recursive operations, location and addresses. `begin_install` shows that
  marking the slot running erases the difference between the two layouts.
  Given a returning nested action, `force_unary` identifies the result and
  state after forcing either encoding at this one slot. `later_demand`
  requires the nested action to leave the slot running. It covers restoration
  on resource exhaustion and memoization of all other results through any
  later legal heap history.
- `map_checked` and `genList_checked` give equality of the full builtin
  actions to sequential checked loops for every capacity and input, with
  the same chosen unary representation. This includes errors and their
  partial heaps. `batch_fallback` characterizes all declined batches.

[Repeated forcing](CALL-HISTORY.md) extends the comparison to any finite
sequence of demands on the same slot. It handles host errors and removes
the returning-action premise by comparing the entire observed IO actions.

The single-slot comparison fixes the rest of the machine. Equivalence of
arbitrary computations over two heaps that differ at many addresses remains
open. These results also leave general agreement with upstream Nix open.

[Kernel witnesses](../Tests/CallsAudit.lean) cover exact capacity, a missing
final cell, a shared running argument, success and retry. The runtime suite
checks every output address, retained heap prefix and failure location for
792 combinations of short lengths, capacities, input forms and switches.
The CLI tests check demand order, sharing, recursion, error priority and
census accounting.

```sh
lake build NixLean.Proofs.Calls
lake env lean -DwarningAsError=true Tests/CallsAudit.lean
lake env lean -DwarningAsError=true --run Tests/Runtime.lean
python3 scripts/test_cli.py CLI.test_unary_calls CLI.test_unary_retention_schema
python3 scripts/bench_test.py Integrity.test_call_switch_schema
python3 scripts/audit.py
```
