# Repeated demands for a compact call

[CallHistory.lean](../NixLean/Proofs/CallHistory.lean) compares a single
heap slot containing a compact application with the same slot containing
an ordinary application. The two sides start with the same machine and
the same function and argument addresses. All addresses are arbitrary.
Replacing an out-of-bounds slot leaves both heaps unchanged.

`history` invokes the real `Runtime.force` at that address for each entry in
a finite list of recursive operations and source positions. It records
every returned value or language diagnostic. A caller can keep going
after an error, change the recursion budget, or use a new demand site.
A host IO failure propagates through the IO channel and stops the list.

`unary_history` and `binary_history` prove equality of these IO actions,
including their final machines. The only normalization maps a pending
compact call at the chosen slot to its list encoding. This matters when
no demand was made or the last demand exhausted a resource. All other
slots, counters and configuration fields remain observable.

The proof uses `history_eq`. Marking the slot active erases the difference
before nested work begins. If the work returns, both sides agree on its
result and intermediate state. A resource diagnostic can restore the
different pending encodings, where induction handles another attempt.
`force_io_error` covers the host failure case. The result requires no
assumption that nested work returns a language result or leaves the
address live. Equality of Lean IO actions does not establish termination
of host code.

The [kernel witness](../Tests/CallHistoryAudit.lean) uses a self-reference.
It first hits a depth limit, then detects active recursion on a retry.
The final demand at depth zero replays the second diagnostic and its
source position. The final state records two demands that ran the job
and one cache hit.

This supplements the [allocation and call proofs](CALLS.md). It covers
requests at one slot with no intervening external writes. It leaves open
simulation of arbitrary heaps with many changed encodings and runs that
differ in their configuration flags.

```sh
lake build NixLean.Proofs.CallHistory NixLean.Eval.Interpreter
lake env lean -DwarningAsError=true Tests/CallHistoryAudit.lean
```
