# Staging symbol assignments for imports

The direct method passes the current name-to-ID table to the
parser and keeps the previous table available until parsing succeeds.
That gives exact rollback on malformed input. With Lean's copy-on-write
arrays, the first insertion into this shared hash table may copy a large
array of buckets to add a handful of names.

Imports collect their new names separately by default. Use
`--no-staged-symbols` to compare with the direct table, which top-level
parsing still uses. The [symbol view](../NixLean/Syntax/ImportSymbols.lean) borrows inherited
IDs and stores only fresh names in a local table and an array. A fresh
name at local position `i` has rank `base.size + i`. Unknown names use
the combined table size, including when sorting dynamic keys. Repeated
names keep their first ID.

The [parser](../NixLean/Syntax/Parser.lean) returns the expression and
fresh names in grammar order. The [interpreter](../NixLean/Eval/Files.lean)
replays these names during a state update after the parser has released
the borrowed table. Lexical and syntax errors leave the old IDs intact.
A successfully parsed import commits before variable resolution, even
if validation or evaluation subsequently fails. This distinction matters
for strict visitation order and [observable sharing](PARSER.md).

The optional `Files.parseImport?` callback is a trusted parser capability.
It must report exactly the fresh names relative to the supplied table
and in allocation order. Existing providers that omit it continue to use
`parseWithSymbols`. The CLI uses the same home snapshot and file access
policy in both modes. Scoped imports still bypass the file-only cache.

In-place reuse depends on the runtime's reference counts. The initial
configuration can retain the original table, and growth can resize it.
Staging costs extra membership tests, local storage and a second insertion
for each fresh name.

The benefit grows with the table. This test imports one set with `n` names,
then 400 small files that each introduce one name (best of three whole
commands on an M-series Mac).

| Names already known | Direct | Staged |
|---:|---:|---:|
| 0 | 22 ms | 22 ms |
| 20,000 | 96 ms | 51 ms |
| 80,000 | 398 ms | 151 ms |

## Verification

The [proofs](../NixLean/Proofs/ImportSymbols.lean) quantify over arbitrary
incoming tables and lists of intern operations. `direct_exact` relates the
direct view to repeated insertion. `staged_exact` proves equal table size,
every rank and every committed lookup. `staged_order` proves the additions
are fresh and match the direct IDs in order, without gaps. `valid_commit`
preserves validity from any valid incoming table. These properties apply
to every prefix of a name stream. [Replay](SYMBOL-REPLAY.md) also preserves the entire table for any such
stream and any subsequent interpreter action. The grammar's generation
of the stream is compared in tests with separate scoped-import witnesses.

Run focused checks inside the pinned development environment.

```sh
lake build nixlean import-check NixLean.Proofs.ImportSymbols
lake env lean -DwarningAsError=true Tests/ImportSymbolsAudit.lean
lake env lean -DwarningAsError=true --run Tests/Runtime.lean
.lake/build/bin/import-check
.lake/build/bin/import-check "$NIXLEAN_NIXPKGS"
```

[The checker](../Tests/ImportSymbols.lean) compares the complete parsed
trees, including positions and binary64 bits, the complete committed
symbol tables and the ID of every new name. Failures must agree on
category, message and position. The runtime tests exercise rollback,
post-parse errors, scoped imports, cache hits and custom parser behavior.

For reproducibility, the tree check sorts regular `.nix` files, skips
symlinks, sets the parser home to `/syntax-home` and seeds each group of
64 files with the impure symbol table. The groups bound the cost of
checking every accumulated ID after every file. At locked nixpkgs
`1e69be93f90631933f1b6cb823bc985c152d2575`, both modes accepted all
45,956 files and agreed on 512,506 additions summed over these groups.
This is a parser comparison. The checker performs no Nix evaluation and
the groups do not model an application's dynamic import order.
