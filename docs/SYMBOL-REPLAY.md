# Staged symbol replay and scoped imports

A successful import commits names before static resolution. A failed
parse discards the additions. This distinction matters because symbol
order can determine which attribute evaluation fails first.

[SymbolReplay.lean](../NixLean/Proofs/SymbolReplay.lean) strengthens the
[name-stream results](../NixLean/Proofs/ImportSymbols.lean).
`SymbolView.commit_exact` proves that replay of staged additions yields
the exact same Lean symbol table as directly interning every name.
It quantifies over all starting tables and finite lists of names, including
duplicates. The proof uses the pinned standard library's
`Std.DHashMap.Internal` lemmas to show that inserting an existing key with
`insertIfNew` leaves the whole table unchanged. These internal names may
need revisiting on a toolchain upgrade.

`Runtime.staged_then` compares replay followed by any `EvalM` action with
a call to `Runtime.internName` for every name followed by the same action.
Exact table equality makes the complete actions equal even for a
continuation that inspects the table representation or performs IO.

The [scoped import witnesses](../Tests/SymbolReplayAudit.lean) exercise
`Runtime.fileOp` with a fixed in-memory resolver and reader, a ready
path and an empty scope. They quantify over incoming symbol tables and
primitive implementations. With a supplied parser report they check
rollback on any parse diagnostic and the exact state before validation
for any parsed expression and additions. Three cases also use the real
lexer and staged parser at source `/m`.

| Input | Observation |
| --- | --- |
| `t ;` | Syntax error at column 3, incoming table unchanged |
| `t` | Undefined variable after committing exactly the table from direct interning |
| `42` | Integer 42, incoming table unchanged |

For `t`, a separate witness checks both parser entry points against the
same name stream. In general, the replay theorem assumes a common stream.
It does not prove that the two grammar runs generate that stream for every
file, that arbitrary file providers supply correct reports, or that host
path resolution and file reads match Nix.

```sh
lake build NixLean.Proofs.SymbolReplay NixLean.Eval.Interpreter NixLean.Eval.Files
lake env lean -DwarningAsError=true Tests/SymbolReplayAudit.lean
```
