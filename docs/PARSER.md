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

## Scope and limits

The tree intentionally discards comments and redundant parentheses.
The frontend expects UTF-8 and rejects NULs. Search paths, home-relative
paths and experimental pipes report `unsupported`. The grammar uses
structural recursion and token-counted loops. A shared limit of 512 nested
parser calls and a separate limit of 512 recursive attribute merges protect
the host stack. Reaching a limit reports `resource`. These constraints do
not limit the length of a flat list or the number of fields in a set.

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

## Reproduce the syntax checks

Within `nix develop`, run the following from the repository root.

```sh
lake build NixLean.Proofs.Integer parse-corpus
lake env lean Tests/IntegerAudit.lean
lake env lean --run Tests/Parser.lean
.lake/build/bin/parse-corpus "$NIXLEAN_NIXPKGS"
```

The focused tests include positive and malformed inputs, AST shapes,
operator precedence, indentation, diagnostics and resource limits.
The corpus tool reads regular `*.nix` files recursively, skips symlinks,
reports diagnostics to stderr and writes totals to stdout. It exits with
failure for an empty tree, unreadable file, syntax rejection or resource
error. It counts explicitly unsupported syntax separately.

At nixpkgs `1e69be93f90631933f1b6cb823bc985c152d2575`, the sweep produced

```text
files=45956 accepted=45913 unsupported=43 rejected=0 unreadable=0
```

The exceptions were 42 files with search paths and one with a home-relative
path. This measures **syntax acceptance only**. It does not compare trees
with the upstream parser, resolve free variables, force values or establish
a parser correctness theorem. A syntactically valid but incorrectly grouped
tree can pass this sweep.
