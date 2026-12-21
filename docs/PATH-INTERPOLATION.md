# Path interpolation

Nix 2.35.6 resolves an ordinary absolute or relative path in two steps.
The [lexer](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/lexer.l#L264-L295)
distinguishes an initial token from continuation text. The
[`path_start` rule](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/parser.y#L414-L468)
canonicalizes that first token against the directory containing the expression
and restores the separating slash of a non-root literal. It expands an
impure `~/` token with its original spelling. Pure evaluation rejects such
tokens at parse time, including in an unused branch.

The [evaluator](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/eval.cc#L2100-L2187)
forces the remaining pieces from left to right. It rejects accumulated string
context after coercion, then canonicalizes the complete result. A later throw
or trace remains observable after a contextual piece. Each binary `+`
expression has its own check.

| Expression | Result relative to the expression directory unless absolute |
| --- | --- |
| `/a/..${"x"}` | `/x` |
| `./tree/.${"src"}` | `treesrc` |
| `./tree/./${"src"}` | `tree/src` |
| `./tree//.${"src"}` | `tree/.src` |
| `./tree/${"dir"}/..${"src"}` | `tree/dir/..src` |
| `~/tree/.${"src"}` | `$HOME/tree/.src` in impure mode |

[The parser](../NixLean/Syntax/Parser.lean) preserves the home-path marker.
[The interpreter](../NixLean/Eval/Interpreter.lean) resolves the initial
ordinary token in the lexical directory. A doubled slash can place a
continuation inside the first stored text fragment. The interpreter leaves
that continuation untouched until the final join. Canonicalizing only the
final result could silently read `tree/.src` in place of `treesrc`, changing
the selected source bytes and derivation paths.

## Reproduction

Use the pinned Lean and Nix toolchains with sandbox-exec on macOS or
Bubblewrap on Linux.

```sh
lake build nixlean
python3 Tests/PathInterpolation.py
```

[The suite](../Tests/PathInterpolation.py) uses a generated directory with
three distinct readable files and the harness's controlled HOME. Its 53
differential checks include ordinary and home paths, imports, lazy errors,
trace order, string contexts, source identities and both structured and
plain derivations. The oracle runs Nix 2.35.6 with a dummy store and
`--read-only`. The interpreter also uses `--read-only`. Neither side builds
or registers anything.

Ten additional interpreter checks restrict `--root` to `tree`. Each must
reject the outside sibling `treesrc` with an I/O diagnostic, even though
the decoy `tree/.src` is readable. A positive control reads `tree/src`.
These checks cover the project's local read-root policy independently of
the upstream comparisons. They are empirical checks of observable behavior.
The verified compiler fragment excludes paths.
