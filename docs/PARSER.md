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

## Atom parsing

The [atom classifier](../NixLean/Syntax/Atom.lean) reads the opening
token and requests one more token only for `let`. For example,
`f let { body = 42; }` is an application, while the `let` in
`f let x = 1; in x` ends the application. In a list, a required
element starting with the latter form fails at the `let` itself.
The parser uses the resulting branch directly and constructs a
recursive list-element parser only after seeing `[`. The compiler can
specialize `nested` on each recursive callback.

[`Atom.classify_eq`](../NixLean/Proofs/Atom.lean) checks that the
chosen branch agrees with the previous guard followed by dispatch for
every token and lookahead. `Atom.starts_eq` covers the decision to
continue a function application. The theorems concern the grammar
decision only. [Parser tests](../Tests/Parser.lean) check the resulting
trees and exact diagnostics for these examples, including a distinction
between a recursive set and the historical `let { ... }` form.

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

Run the synthetic home and pinned oracle checks with

```sh
python3 scripts/test_cli.py CLI.test_home_paths -v
python3 scripts/test_differential.py ObservationTests.test_home_paths -v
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

## Comparing scanner implementations

[`Lexer.lex`](../NixLean/Syntax/Lexer.lean) and `Lexer.lexReference` share
the token grammar, mode stack and source location rules. The reference
keeps separate range scans. The [optimized scanner](../NixLean/Syntax/Scan.lean)
reads ASCII bytes directly, falls back to the same UTF-8 character
reader, and specializes each predicate loop around one offset. When both
lookahead caches need refreshing at a letter, it scans the shared run of
letters, digits and hyphens once. Each of the path, URI scheme and
identifier scans then resumes from that boundary if needed.
[Punctuation dispatch](../NixLean/Syntax/Punctuation.lean) inspects at
most two characters after handling paths, comments and ellipses.
It returns a static token kind for 18 single characters and nine paired
operators, avoiding substring extraction even for unsuccessful pair
lookahead. Each token still gets its own source position.

After recognizing a token or skipped span the lexer still walks the
matched bytes to detect NUL and update line numbers. The [position
cursor](../NixLean/Syntax/Advance.lean) advances by one byte for ASCII
and uses the character's UTF-8 width otherwise. It passes offsets as
tail-call arguments, replacing a range counter and nested state tuples.
The common result `.plain` means the cursor ended at the requested byte
without changing line or line start. An offset past the requested end,
a line change or a NUL carries the actual cursor state. Only LF starts a
new line, and columns still count bytes.

The [equivalence proof](../NixLean/Proofs/Lexer.lean) covers arbitrary
Lean strings and source names. `Scan.read_eq` includes offsets within
multibyte characters and beyond EOF. `Scan.skip_eq` holds for every
character predicate, and `Scan.resume` justifies reusing a prefix when
its predicate implies the next scanner's predicate. `Scan.fused_eq`
preserves all three endpoints for arbitrary incoming cache offsets.
`Scan.single_eq` proves that the static spellings agree with the original
membership test. [`Scan.dispatch_eq`](../NixLean/Proofs/Punctuation.lean)
proves that direct dispatch agrees with slicing the original input and
testing operator spellings at every byte offset. This includes a final
operator at EOF, a multibyte follower and unsupported pipes.
[`Scan.advance_eq`](../NixLean/Proofs/Advance.lean) proves that the
direct cursor agrees with the range traversal for every character
reader, input string, start, stop and line state. This includes reversed
ranges, UTF-8 overshoot and early termination on NUL. The proof uses
`Scan.stepWidth_eq` for the ASCII branch and positivity of character
width to bound the number of steps by the byte count.
Substitution yields `Lexer.lex_eq_reference` for the whole result,
including token payloads and locations or the entire diagnostic.
Both implementations can still share a grammar error relative to Nix.

The standalone checker compares five variants on synthetic inputs by
default. These are the reference, optimized scans alone, scans with
static single-character strings, full punctuation dispatch with the
range position pass and the complete optimization. It also compares
1,152 position cases independently of token recognition. Give it a
directory to compare every regular `.nix` file beneath it in sorted
order. It skips symbolic links, fails on an
unreadable file or empty tree, checks binary64 token bits and compares
the category, message and position of failures. Matching lexer failures
count as diagnostics. The checker counts token classes on successful
lexes during comparison.

At nixpkgs `1e69be93f90631933f1b6cb823bc985c152d2575`, all five native
variants agreed on 45,956 files, 119,781,240 bytes and 14,690,157 tokens
including EOF markers. They emitted zero diagnostics.

| Successful token stream | Count |
|---|---:|
| Single punctuation tokens | 5,592,226 |
| Symbols starting with a possible paired operator | 1,636,536 |
| Actual paired operators among those symbols | 51,841 |
| Identifiers | 4,459,742 |
| Distinct identifier spellings summed across files | 1,818,212 |
| Text fragments | 1,103,171 |
| UTF-8 bytes in fragment payloads | 39,701,748 |
| Adjacent token starts on the same line | 10,759,382 |

These counts overlap. Adjacent starts on one line give a lower bound
on tokens that cross no LF. They exclude skipped whitespace and comments
as separate spans. The counts describe opportunities for reuse and
do not measure parser symbol lookups, allocations or speed. Identifier
and text payloads remain strings, so retaining an AST requires no new
references to the whole input. In the parser, small cursor operations
such as `peek` and `advance` are marked for native inlining to expose
temporary state and result pairs to the compiler. This leaves the Lean
definitions and the shapes of the tokens and AST unchanged.

Use `--reference DIRECTORY`, `--scans-only DIRECTORY`,
`--static-strings DIRECTORY`, `--range-positions DIRECTORY` or
`--optimized DIRECTORY` for one implementation at a time. The last two
isolate the choice of position traversal. These runs
include directory traversal, file reads and lexing. Their counts do not
replace the full equality check. The reference shares the refactored
grammar, which computes identifier endpoints alongside path and URI
lookahead before choosing a token. Timing this reference alone cannot
establish an improvement over a previous revision of the evaluator.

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
lake build NixLean.Proofs.Integer NixLean.Proofs.Lexer lexer-check parse-corpus nixlean
lake env lean Tests/LexerAudit.lean
.lake/build/bin/lexer-check
.lake/build/bin/lexer-check "$NIXLEAN_NIXPKGS"
lake env lean Tests/IntegerAudit.lean
lake env lean --run Tests/Parser.lean
lake env lean --run Tests/Fragments.lean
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

Before home-relative syntax support, at nixpkgs `1e69be93f90631933f1b6cb823bc985c152d2575`, the sweep produced

```text
files=45956 accepted=45955 unsupported=1 rejected=0 unreadable=0
```

The one exception used a home-relative path. The current tool supplies
a fixed synthetic `/syntax-home` to parse these literals. The historical
sweep measures **syntax acceptance only**. It does not compare trees
with the upstream parser, resolve free variables, force values or establish
a parser correctness theorem. A syntactically valid but incorrectly grouped
tree can pass this sweep.
