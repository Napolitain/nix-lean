# Nix syntax

The frontend targets Nix 2.35.6. It is an independent Lean implementation.
The primary references are the upstream [lexer](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/lexer.l),
[grammar](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/parser.y)
and [parser state](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/include/nix/expr/parser-state.hh).

`NixLean.parse` returns a located expression or a diagnostic. The scanner
tracks one-based lines and UTF-8 byte columns and maintains a stack of lexical
modes. This lets a quoted string contain an interpolation that itself contains
a set and another string. It caches the end of runs of path or URI characters
to avoid repeatedly scanning long dotted selectors and sums without spaces.

* `1/2` is a relative path. `1 / 2` is division.
* `x:x` is a URL literal. `x: x` is a function.
* `[ f x (f x) ]` contains three elements. A list parses each element at
  selection precedence, so application needs parentheses.
* `f a.x or y z` groups as `(f (a.x or y)) z`.
* `a.b = 1; a.c = 2;` creates one nested set. Multiple literal sets assigned
  to a static key merge recursively. The first set determines whether the
  merged set is recursive. A repeated scalar binding is a syntax error.
* `true`, `false` and `null` remain variables because they can be shadowed.

The parser checks duplicate formals, aliases and static attributes. Dynamic
keys stay in source order. Variable resolution belongs to a later stage.
Consequently parsing `x: y` succeeds even though resolving it must fail.

## Symbol order and sharing

A direct reference to a previously installed variable can reuse its address.
Nix initializes recursive bindings and pattern fields in **symbol ID order**.
A nested equality check can distinguish expressions that return the same
function through different heap cells.

```nix
[
  (let z = x; x = k: k; in [z] == [x])  # true
  (let z = f; f = k: k; in [z] == [f])  # false
]
```

The [initial symbol table](../NixLean/Syntax/Symbols.lean) follows the
[static names](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/include/nix/expr/eval.hh),
the pure evaluator's [builtin registration](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/primops.cc)
and the identifiers introduced by [derivation.nix](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/primops/derivation.nix).
That wrapper introduces `x` before any of the user's source is parsed.
The parser assigns IDs on grammar reductions. For example, a static field
name precedes its right-hand side, while a pattern default precedes the
corresponding formal. A lambda's simple parameter or alias follows its body.

Dotted attributes first merge in source order. The parser then sorts
recursive groups and pattern fields by ID, preserving the relative order of
dynamic keys. One `inherit (source) a b;` keeps a shared source. Installing
this group at the later of its two IDs requires moving aliases of its earlier
name after the group. A stable second sort propagates this delay along chains
of direct references. Aliases pointing forward stay in place. These ordering
rules have differential tests. They have no general preservation proof yet.

Each new CLI evaluation starts with the symbols from the root parse.
Imports extend the current table. Dynamic names also enter the table,
including names from listToAttrs, JSON objects and attribute lookups.
This affects the order of forcing under `deepSeq`, set equality and
`appendContext`. JSON and `attrNames` still use lexical order. See the
`order.` cases in the [regression corpus](../Tests/corpus.regressions.jsonl).
The [symbol proofs](../NixLean/Proofs/Symbols.lean) check distinct and
stable IDs starting at initialization, and preservation of the parser
result when the extra table is discarded. Whether every operation creates
its symbols at exactly the same point as Nix remains a compatibility
question. Callers of the Lean API should pass the symbol table from
`parseWithSymbols` into `Config` for the same ordering as the CLI.

## Home-relative paths

The [Nix 2.35.6 grammar](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/parser.y#L452-L468)
checks home-relative paths while parsing. Pure mode therefore rejects
`if true then 42 else ~/unused` with an `io` diagnostic. An unforced
import still leaves its file unparsed. In impure mode interpolation
expressions remain lazy, so `let x = ~/${throw "unused"}; in 42` yields 42.

Use `eval --impure` or `parse --impure`, including for file input.
The CLI supplies a single absolute `HOME` to the parser and all imports.
Missing or relative values report `unsupported` on home-relative syntax.
NixLean trusts the supplied value and omits the ownership checks and
account lookup in [upstream home resolution](https://github.com/NixOS/nix/blob/2.35.6/src/libutil/unix/users.cc#L31-L60).
The library entry point `parseWithHome` accepts this input explicitly.

Static paths preserve their spelling after substitution. For example,
`toString ~/a/../b` retains `/a/../b`, whereas `toString ~/a/${"../b"}`
ends in `/b`. Filesystem access still normalizes paths and enforces the
read root. These paths are outside the verified scalar VM subset.

The [path interpolation tests](PATH-INTERPOLATION.md) cover normalization
before and after joining fragments, context checks and error order.

Run the synthetic home and pinned oracle checks with

```sh
python3 scripts/test_cli.py CLI.test_home_paths -v
python3 scripts/test_differential.py ObservationTests.test_home_paths -v
python3 Tests/PathInterpolation.py
```

## Scope and limits

The tree intentionally discards comments and redundant parentheses.
The frontend expects UTF-8. NUL bytes within a string report
`serialization`. A lookup path such as `<nixpkgs/lib>` expands to the
shadowable call `__findFile __nixPath "nixpkgs/lib"`. Missing search entries
fail only when forced. Experimental pipes report
`unsupported`. A path used where an attribute name is required, as in
`a.<nixpkgs>`, is a syntax error.
Floating-point literals over 4096 bytes report a resource limit.
The grammar uses structural recursion and token-counted loops. A shared
limit of 512 nested parser calls and a separate limit of 512 recursive
attribute merges protect the host stack. Reaching a limit reports
`resource`. These constraints leave flat lists and field counts unbounded.

## Verified boundary

[Integer.literal_exact](../NixLean/Proofs/Integer.lean) checks the decimal
converter called by [the lexer](../NixLean/Syntax/Lexer.lean). For every
input string, starting byte, byte count, source location and prospective
token, conversion succeeds with that token exactly when the selected span
is nonempty, every byte is an ASCII digit, its positional value is below
2⁶³ and the token contains that exact integer. The specification sums
digits times powers of ten. The executable scanner accumulates left to
right and rejects a prefix as soon as it overflows. The theorem includes
empty, malformed and out-of-bounds spans. It leaves the choice of token
boundaries, path and float recognition, and unary negation outside its scope.

`Integer.literal_repr` proves that rendering a natural number as decimal
and decoding it yields that integer exactly when it fits this range.
`Parser.sumProduct_roundtrip` then feeds three rendered in-range naturals
through the decoder and actual token parser. For arbitrary locations,
`a + b * c` yields the located tree for `a + (b * c)`. The theorem supplies
operator tokens and numeral boundaries. A separate [source-level proof](ROUNDTRIP.md) handles all canonical
nonnegative decimal literals and two-factor products. General
source-to-tree correctness remains open.

## Reproduce the syntax checks

The [display comparison](PARSE-VIEW.md) checks accepted tree shapes and
selected binding failures against `nix-instantiate --parse`. It also covers
indented strings with a lone dollar or quote. In those cases the token
boundary can change whether a key is static and how indentation is stripped.

Within `nix develop`, run the following from the repository root.

```sh
lake build NixLean.Proofs.Integer parse-corpus nixlean
lake env lean Tests/IntegerAudit.lean
lake env lean --run Tests/Parser.lean
.lake/build/bin/parse-corpus "$NIXLEAN_NIXPKGS"
python3 Tests/SymbolOrder.py --all-pairs
```

[The symbol probe](../Tests/SymbolOrder.py) uses the isolated differential
runner. It checks all 258 preallocated identifiers and their 33,153 pairwise
orders against Nix 2.35.6 via pattern defaults. It also checks direct let
aliases including `__overrides`, which is special only in recursive sets.
Omitting `--all-pairs` checks adjacent pairs. Both modes also compare 1,460
`let` and `rec` examples on five names, enumerating acyclic direct aliases
with one group of two to four inherited names or two disjoint pairs.

The focused tests include positive and malformed inputs, AST shapes,
operator precedence, indentation, diagnostics and resource limits.
The corpus tool reads regular `*.nix` files recursively, skips symlinks,
reports diagnostics to stderr and writes totals to stdout. It exits with
failure for an empty tree, unreadable file, syntax rejection or resource
error. It counts explicitly unsupported syntax separately.

At nixpkgs `1e69be93f90631933f1b6cb823bc985c152d2575`, the sweep gave

```text
files=45956 accepted=45956 unsupported=0 rejected=0 unreadable=0
```

The previous sweep left one home-relative path unsupported. The corpus
tool now supplies a fixed synthetic `/syntax-home` for those literals. This
sweep measures **syntax acceptance only**. It does not compare trees
with the upstream parser, resolve free variables, force values or establish
a parser correctness theorem. A syntactically valid but incorrectly grouped
tree can pass this sweep.
