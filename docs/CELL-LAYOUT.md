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

## Suspended work

The [runtime cell](../NixLean/Runtime/Types.lean) also stores the fields
of each pending job directly. An expression cell retains the original
environment and term. A unary or binary call retains the function address
and arguments, in order. A general call retains its complete argument
list. Named lambdas, projections, lookup paths and unavailable builtins
have dedicated tags. The array still has exactly one entry per address.

`Cell.suspended` takes the same `Work` as before. Its inline definition
lets the native compiler construct the final cell in one step at sites
where the kind of work is known. On a first demand, the evaluator saves
the original cell and writes an evaluating marker at its address. Each
case of `runPacked` specializes the corresponding `runWork` action. This
allows native code to pass fields directly to an action. Resource errors
restore the saved cell. Rendering traces and observing retention counts
also use the stored tags directly.

The baseline keeps a separate `Work` value inside each suspension.
Both versions use the same direct layout for successes and failures.

[PackedCell](../NixLean/Proofs/PackedCell.lean) checks both directions of
the representation conversion against `Heap.Cell Work Value Diagnostic`.
Every array address has the same inspection outcome, including an
out-of-bounds read. Completion commutes with conversion for every retry
predicate and result. Legal transitions on packed cells use the generic
history relation on decoded arrays. The inverse laws ensure this relation
preserves and reflects the protocol on all heaps.

[`Runtime.runPacked_exact`](../NixLean/Proofs/Force.lean) proves that a
pending action always represents a genuine job. For every set of evaluator
callbacks and source position, dispatch has exactly the same `EvalM` action
as that job. The defensive diagnostic on attempts to execute a sentinel or
a completed cell is unreachable from inspection.

`Runtime.force_protocol` uses the actual interpreter. Given a suspended
slot and a returning nested action on the marked heap, it proves the
exact post-state, returned result and IO token
using the generic completion rule on the nested action’s final heap. The
action may allocate, update another cell, or return a language or resource
error. The theorem leaves the semantics of that nested action as a premise.

```sh
lake build NixLean.Proofs.Force nixlean retention
lake env lean -DwarningAsError=true Tests/PackedCellAudit.lean
lake env lean -DwarningAsError=true --run Tests/Runtime.lean
```

## Demanding a stored cell

[`Runtime.force`](../NixLean/Eval/Force.lean) reads the address directly
from the machine and matches on the stored tag. Both cached values and
diagnostics increment `hits` once. Errors retain the original diagnostic,
including its position. Missing addresses, reservations and active
reentry leave both counters alone.

For a new demand, one state update writes the evaluating marker and
increments `forced` before calling `runPacked`. Completion updates the
machine returned by the job, so any heap growth survives. Resource errors
restore the saved suspension. Other language errors are cached. Host
failures follow the outer IO channel.

The [reference action](../NixLean/Proofs/Force.lean) retains the separate
lookup, inspection, counter and write operations from `daeea53`.
`force_eq_reference` proves equality of the complete `EvalM` actions for
arbitrary recursive operations, positions and addresses by considering
every initial machine, IO token and slot case. No successful return,
valid address or heap history is assumed. The proof compares two
implementations of demand that share the same job dispatcher.

[Induction over depth](../NixLean/Proofs/ForceExamples.lean) applies this
equality at every recursive level. `runWith_forceReference` compares the
shared production dispatcher with the reference dispatcher for any
expression, primitive implementation, configuration and observer. A
proof-local macro names the unchanged private application function.
This establishes equivalence within Lean's IO model. The implementations
share the rest of the interpreter and the proof leaves the behavior of
host services and the compiler in the trusted base.

In Lean 4.35.0's generated C, the previous cache-hit path went through
three intermediate wrappers. The slot lookup and the counter update
each returned an evaluator result, and inspection of a shared cell
constructed an `Except`. The current path takes a borrowed array read
and returns one evaluator result directly. Updating a shared machine or
statistics record can still allocate. These are observations of emitted
code. Runtime allocation counts and performance require measurement.

To inspect the generated `Runtime_force` and `Runtime_Machine_hit` functions
and check the [audit](../Tests/RuntimeAudit.lean) and
[regressions](../Tests/Runtime.lean), run the following in the pinned shell.

```sh
lake build NixLean.Eval.Force:c.o nixlean \
  NixLean.Proofs.ForceExamples NixLean.Proofs.CallHistory NixLean.Proofs.Dependencies \
  NixLean.Proofs.Intersection NixLean.Proofs.Context NixLean.Proofs.LazyExamples
grep -nE 'Runtime_force\(|Runtime_Machine_hit\(|lean_array_fget_borrowed' .lake/build/ir/NixLean/Eval/Force.c
lake env lean -DwarningAsError=true Tests/RuntimeAudit.lean
lake env lean -DwarningAsError=true Tests/CallHistoryAudit.lean
lake env lean -DwarningAsError=true --run Tests/Runtime.lean
```
