# Comparing parser output

The [Lean test executable](../Tests/ParseView.lean) parses an expression,
checks static scope and renders the tree using the display conventions of
[Nix 2.35.6](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/nixexpr.cc#L26-L281).
The [Python harness](../Tests/ParseView.py) compares the complete output
with `nix-instantiate --parse --expr`. No expression is evaluated. Nix runs
with a dummy store. Both processes run under the compatibility sandbox
with network access denied, an empty working directory and a separate,
controlled home directory.

```sh
lake build parse-view
lake env lean -DwarningAsError=true --run Tests/Parser.lean
python3 Tests/ParseView.py
# Optionally include a local checkout of Nix 2.35.6
python3 Tests/ParseView.py --nix-src "$NIX_SRC"
```

The default run matched **1,312 exact displays** and **54 separate
rejections**. Adding the 13 upstream `parse-okay-*.nix` fixtures brought
the display count to **1,325**. The harness pins the executable version.
The caller supplies the source checkout for the optional fixtures.

| Input group | Matched displays | Matched rejections |
| --- | ---: | ---: |
| 15 × 15 binary operator pairs, with and without explicit left and right grouping | 655 | 20 |
| Unary operators, attribute tests, selection and application around each binary operator | 75 | 0 |
| Adjacent token pairs in double-quoted and indented strings | 240 | 0 |
| Further string and dynamic-key cases | 36 | 15 |
| Calls, bindings, control flow, paths and eight fixed display controls | 69 | 0 |
| Frozen 256-case core corpus | 237 | 19 |
| Optional upstream parser fixtures | 13 | 0 |

The 54 rejections comprise 45 syntax errors, four duplicates and five
undefined variables. Upstream binds names in parse mode. Successful cases
use batches of separate expression arguments. Both parsers receive each
expression with one leading space so a negative literal cannot become a
CLI option. Rejection cases run individually. Missing, additional or
unsupported output fails the run.

## Why string token boundaries matter

The [lexer](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/lexer.l#L186-L233)
keeps escapes within ordinary double-quoted chunks. In indented strings,
a lone dollar, a lone quote and an escape can each form a separate token.
After [indentation removal](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/include/nix/expr/parser-state.hh#L324-L430),
one surviving literal becomes a static string. Multiple fragments remain
a concatenation even when all are literal. That affects whether a computed
key can appear in `let` or `inherit`.

| Expression | Upstream parse result |
| --- | --- |
| `let ${''a''$b''} = 42; in 1` | Syntax error, the key is dynamic |
| `let ${''${"a"}''} = 42; in a` | Accepted, the key is static |
| `let ${"${"a"}"} = 42; in 1` | Syntax error, ordinary quoted interpolation stays dynamic |

The original parser reversed the first two outcomes. The correction keeps
the boundaries in [the lexer](../NixLean/Syntax/Lexer.lean) and applies
the singleton rule in [fragment assembly](../NixLean/Syntax/Fragments.lean).
The [parser unit tests](../Tests/Parser.lean) also inspect the token kinds.

## Limits

This is an empirical comparison of one observable projection. Upstream
sorts fields and formals, groups applications, lowers some operators to
calls and omits source positions, comments and redundant parentheses.
Distinct trees can share a display. For example, an interpolated string
and explicit addition can have identical output. The display also rounds
floats. No equality of internal ASTs, evaluation results or runtime costs
follows. The [machine-checked round trip](ROUNDTRIP.md) covers a separate,
restricted numerical grammar. The display tool limits input to 64 KiB per
expression and rendering to 1,024 levels.
