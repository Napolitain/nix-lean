# Completed heap cells

A suspended cell retains the work to run. While the work is active the heap
holds an evaluating marker. Completion now stores the value in
`Cell.succeeded` or the diagnostic in `Cell.failed`. The two cases use the
cell tag itself to distinguish success from failure. The previous layout
at `a52bf2f` retained a separate `Except` field inside `Cell.evaluated`.

Construction still accepts `Cell.evaluated result`. Code matching on the
physical layout must distinguish the two new constructors. Most clients
can instead use `inspect`, which returns `Demand.cached result` in both cases.
The smart constructor, `inspect` and `complete` are inline so callers can
dispatch on the cell tag and specialize construction for known outcomes.
Resource failures restore the suspended work under the interpreter’s
existing retry policy.

## Scope of verification

[`NixLean/Proofs/CellLayout.lean`](../NixLean/Proofs/CellLayout.lean) defines
the former layout and its own inspection, completion and legal transitions.
For arbitrary work, value and error types the two conversions are inverses.
Inspection agrees at every address, including missing addresses. Completion
agrees for every result and retry predicate. Array conversion preserves
writes and allocation order. `Heap.Nested.history_iff` proves that converting
both heaps preserves and reflects reachability by the legal transitions.

The conversions appear only in the proof model. The production force
theorems still apply to the code in `NixLean/Eval/Force.lean` and retain
their premises on nested work and the lifetime of a running cell.
The layout proof does not establish that every evaluator action follows
the protocol. It also makes no claim about native object sizes, compiler
allocation decisions or elapsed time.

```sh
lake build NixLean.Proofs.CellLayout
lake env lean -DwarningAsError=true Tests/CellLayoutAudit.lean
python3 scripts/audit.py
```
