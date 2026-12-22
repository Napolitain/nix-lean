# Read-only source paths

The interpreter can predict the store path and opaque dependency that
Nix 2.35.6 would produce when interpolating a local source. Try this
from the repository root.

```sh
.lake/build/bin/nixlean eval --read-only --root ./Tests/fixtures --json \
  --expr 'let s = "${./Tests/fixtures/text.txt}"; in [ s (builtins.getContext s) ]'
```

The first element is a string under `/nix/store`. The second maps that
path to `{ "path": true }`. No files are copied, no derivations are
registered and the path may have no corresponding store object.
Consumers that need real store objects still require registration and
their dependency closure. The default evaluator reports this copy
operation as unsupported. Plain `builtins.toString ./file` requests a
local pathname and does not request the store operation.

## Source builtins

The [source builtins](../NixLean/Eval/Builtins/Source.lean) also require
`--read-only`. These expressions can be passed directly to `--expr`
from the repository root.

```nix
builtins.path {
  path = ./Tests/fixtures/text.txt;
  name = "message";
  recursive = false;
}
```

```nix
builtins.filterSource
  (path: kind: kind == "regular" && baseNameOf path == "text.txt")
  ./Tests/fixtures
```

`builtins.path` requires `path`. It accepts a custom `name`, a Boolean
`recursive` flag defaulting to true, a callable `filter` and an expected
`sha256`. Unknown attributes fail without forcing their contents.
Attribute checks follow the evaluator's symbol order. For
`builtins.filterSource predicate path`, path coercion precedes forcing
the predicate. Both operations preserve the virtual file provider for
direct `<nix/fetchurl.nix>` paths and paths returned by `__toString`.
Realizing a contextual store input requires a store and is unsupported.

| Observation | Path interpolation | Source builtins |
|---|---|---|
| Final symlink | Archive the link target bytes | Resolve and authorize the destination |
| Store name | Original basename | Original basename, unless `builtins.path` supplies a nonempty name |
| Top-level `.drv` suffix | Rejected | Allowed for ordinary source data |
| Contents | Recursive NAR | Recursive NAR, or flat bytes of a regular file with `recursive = false` |

For each immediate child of an included directory, `Source.archiveWith`
gets the file kind through the authorized metadata provider. The
predicate receives two context-free strings, the full absolute path
and one of `regular`, `directory`, `symlink` or `unknown`. It runs
depth-first in sorted name order, before reading that child's contents
or listing its directory. Rejecting a directory skips its entire
subtree. The root itself never triggers the predicate. Flat mode
checks that the filter is callable without applying it. A non-Boolean
result is a type error. Predicate failures, including throws, propagate
through the evaluator with their original diagnostics.

When `sha256` is present the builtin first constructs the expected
[fixed-output path](../NixLean/Store/Plan.lean). The actual path must
match after reading and filtering. The builtin always checks the
supplied source. It cannot recognize an already registered store
object and skip reading, as upstream may do. Without an expected
digest, a read or filter failure can precede a store name error.
See Nix 2.35.6's
[path addition and filters](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/primops.cc#L2815-L3011).

## From an interpolated source to a path

1. [Source.compute](../NixLean/Source/Path.lean) checks the source
   basename against the store name grammar and rejects a top-level
   `.drv` suffix, following Nix's
   [copyPathToStore](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/eval.cc#L2594-L2613).
2. The [archive encoder](../NixLean/Source/Archive.lean) reads each
   authorized node, writes `nix-archive-1` and the tree's fields, and
   returns the complete Nix archive (NAR). A field carries an eight-byte
   little-endian length and the exact bytes with zero padding to an
   eight-byte boundary. Directories use sorted entry names. Symlinks
   preserve raw target bytes, including newlines, without reading the
   target. Regular files preserve every byte and only the owner's
   execute bit. See the upstream
   [archive encoder](https://github.com/NixOS/nix/blob/2.35.6/src/libutil/archive.cc#L45-L122)
   and [mode check](https://github.com/NixOS/nix/blob/2.35.6/src/libutil/posix-source-accessor.cc#L37).
3. `Source.fromArchive` takes the supplied bytes as an already encoded
   NAR. It computes the lowercase hexadecimal SHA-256 digest with the
   vendored `Hash.Sha256.Fast.sha256`, then calls
   [Store.pathFor](../NixLean/Store/Plan.lean) with kind `source`.
   This follows Nix's [reference-free recursive SHA-256 case](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/store-dir-config.cc#L74-L125)
   for the fixed `/nix/store` directory. The store name contains the
   original basename. The same bytes named differently can therefore
   yield different store paths.
4. [String coercion](../NixLean/Eval/Render.lean) retains the path as an
   opaque dependency. A successful result can be reused within one
   evaluation. There is no cross-process cache.

## Projected local sources

`--read-only --source-view` allows imports and file observations through
the logical path of a whole local source already encoded in this invocation.
For instance, this imports a project through its computed directory name.

```sh
.lake/build/bin/nixlean eval --read-only --source-view \
  --expr 'import "${./Tests/fixtures/lib}" {}'
```

The expected result is 42. Positions and relative imports use the
logical name. Reads go through the original capability and require a
stable tree throughout evaluation. Only a complete, unfiltered archive
from path coercion creates a mapping. A bare string can select an existing
mapping. A nonempty string context must name that same root as its sole
opaque dependency. A coincidental prefix, another dependency or an unknown
context cannot authorize a read. No lookup is made in a store database.

[Projection](../NixLean/Runtime/SourceView.lean) checks path components
before following them. It can inspect a final symlink as metadata and
rejects following projected links, including implicit `default.nix`.
Plain filesystem reads still obey the configured root. The
[disposable-store checks](../Tests/SourceView.py) compare fourteen
observations with independent copies made by Nix and exercise nine
rejection boundaries.

## Read capability and host assumptions

The archive and path modules launch no external tools. A `Source.Reader`
receives one normalized absolute path and the remaining NAR byte budget.
Its provider must independently authorize every read, report complete
directory listings and accurate mode and link metadata, and keep the
observations coherent across the evaluation. A directory only supplies
names. Each child goes through the reader again.

The [host adapter](../NixLean/CLI/Files.lean) checks the read root and
canonical parents before inspecting each final component. It follows
ancestor symlinks within the root. A final symlink is itself an archive
node, including when dangling. The host tree must remain stable.
Changes between checking, inspecting and reading can invalidate this
contract. Use a separate process sandbox for untrusted inputs.

[Lean 4.35.0's metadata](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/System/IO.lean#L1115-L1156)
omits permission bits and raw link destinations. The CLI trusts two
host utilities for these observations. It runs `stat` for regular files
and `readlink -n` for symlinks, with absolute arguments and no shell or
PATH search. A metadata failure stops the calculation. Darwin uses
`/usr/bin`. Linux Lake builds look in `/run/current-system/sw/bin`,
`/usr/bin` and `/bin` in order. The Linux flake package selects the
pinned coreutils directory at build time. By default regular file modes
are queried in traversal order, up to 512 files or 64 KiB of arguments
at a time. A failed command, invalid mode or wrong number of results fails the
operation. `--no-batch-stat` restores one request per file. Link targets
are always read individually.

Creating a process copies the page tables of its parent. With several
gigabytes of evaluated values, that took tens of milliseconds for every
`stat` or `readlink` on a Linux machine. The evaluator therefore starts
[one helper](../NixLean/CLI/Metadata.lean) at its ninth metadata query. The
first eight run directly, because starting the helper takes about 6 ms. The
helper is the same executable with the internal argument
`--metadata-helper`. It runs the same two tools with the same arguments from
its own small heap and returns their output over a pipe. It has no other
operations. If it cannot start, exits early or sends an invalid reply, the
evaluator drops it and runs the tools directly. A failure reported by a tool
is still a failure. `--no-metadata-helper` always runs the tools directly.

With batching and the helper enabled, the evaluator also remembers the modes
it has seen. A query for missing files asks about the other entries of their
directories in the same request, within the same 512 path and 64 KiB limits.
Package sets hash many small sources from a few shared directories, so later
sources often need no process. These extra paths can include files that a
source filter excluded. Only their modes are requested, never their contents,
and they do not enter an archive. Directories outside the read root, and the
root itself, are not listed.

An expression usually sits next to the patches and scripts that it uses. After
importing a file from the Nix store, the evaluator therefore asks for the modes
of the other files in that directory, except `.nix` files, and continues
without waiting. The helper works on another core meanwhile. Requests are
collected until they name 32 files, and directories with more than 64 such
files are skipped. At most three requests stay unanswered, so their replies
always fit into the pipe and neither process can block the other. A failed
request is ignored, because the source asks again when it needs the mode. Only
store paths take part, since their contents never change. On an M-series Mac
this reduced the time spent waiting for modes from 1.9 to 0.6 seconds on a small
NixOS configuration. On Linux, where creating a process is cheaper, the
difference was within the noise.

If the wider request fails, the exact request is
made alone and decides the result. Like the reader, this relies on a stable
host tree. `--no-batch-stat` and `--no-metadata-helper` both disable it.

| Limit | Behavior |
|---|---|
| Encoded NAR or flat data | 16 MiB by default. `--max-nar-bytes N` permits an explicit limit up to 256 MiB. Individual ordinary reads remain capped at 16 MiB. |
| Visited nodes | 65,536 by default, 131,072 when the byte allowance exceeds 16 MiB. Includes filtered candidates. |
| 64 nodes per root-to-leaf path | Match the upstream NAR depth bound, counting the root. |
| 4,096 UTF-8 bytes per absolute path | Reject longer paths. |
| Directory entry names | Require valid UTF-8 from the provider, unique single components, no NUL, `.` or `..`. |
| Entries containing `~nix~case~hack~` | Report unsupported to avoid platform-dependent renaming. |
| Devices, FIFOs and sockets | Report unsupported. |

The archive is buffered in memory. The encoded-size bound does not
limit all transient allocations, directory listings or subprocess work.
Directory names are validated and budgeted before filtering. The
current scope excludes non-default store roots and arbitrary
non-UTF-8 directory names. Binary contents and raw non-UTF-8 symlink
destinations are supported.

## Verification and reproduction

[NixLean.Proofs.SourceArchive](../NixLean/Proofs/SourceArchive.lean)
proves little-endian length recovery, field size, zero padding and
payload recovery at the correct offset, including fields embedded in
arbitrary surrounding bytes. For any regular file with at most 16 MiB
of contents, `regular_read` recovers the full expected field sequence
and final offset from the pure encoder. `regular_roundtrip` recovers the
original contents and executable flag from the archive bytes alone.
The decoder is a projection for valid encodings. It does not validate
arbitrary NAR input. The public reader also checks total encoded size,
including overhead.

The [ten audited results](../Tests/SourceAudit.lean) also cover insertion
of a batched permission and moving the budget read ahead of argument
forcing. They use only
`propext`, `Quot.sound` and `Classical.choice`. The separate
[digest theorem](../NixLean/Proofs/Hash.lean) connects the selected
implementation to the dependency's specification. Filesystem behavior,
recursive traversal, predicate evaluation, path construction and
agreement with upstream remain outside these proofs.

```sh
lake build nixlean NixLean.Proofs.SourceArchive
lake env lean -DwarningAsError=true Tests/SourceAudit.lean
lake env lean -DwarningAsError=true --run Tests/Source.lean
python3 Tests/Source.py
python3 Tests/SourceView.py
```

The [Lean checks](../Tests/Source.lean) use in-memory readers, including
invalid names, duplicate entries and failed reads. The
[differential script](../Tests/Source.py) creates private, temporary
fixtures. It compares all archive bytes with `nix nar pack`, obtains
store paths and contexts via `nix eval --impure --read-only`, and runs
the native CLI under a [separate sandbox](../Tests/source_oracle.py).
The upstream commands run offline against `dummy://`. The script's
`--archive-only` mode skips the native host adapter.

On Darwin with Nix 2.35.6, all 32 byte, path and context comparisons
passed. They cover permission changes between invocations, padding
boundaries, embedded NULs, a non-UTF-8 link target, trailing newlines,
nested edits and the deepest allowed tree. Eleven additional CLI checks
cover denied paths, diagnostic categories, disabled copying and an
unchosen branch.

The same run passed 51 additional source builtin comparisons with
contexts and traces, 25 differential error cases and six CLI access
and resource checks. These cover recursive and flat digests in hex,
prefixed hex, Nix32, Base64 and SRI, custom names, final symlink
resolution, predicate order and skipped entries. The excluded fixtures
include a FIFO, a file over the byte limit and a directory containing
an unsupported entry. The error cases check selected structured
upstream messages for categories outside the general classifier.
These observations establish no performance result.
