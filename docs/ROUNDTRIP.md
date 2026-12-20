# From printed decimal expressions to both evaluators

[Roundtrip.lean](../NixLean/Proofs/Roundtrip.lean) proves a source-level
round trip for two forms of Nix expression. Each operand ranges independently
from zero through 9,223,372,036,854,775,807. The printer emits a canonical
decimal numeral or two such numerals separated by a single `*`. The product
itself can exceed the signed 64-bit bound.

| Source | Parse result | JSON or failure |
|---|---|---|
| `0` | Literal at column 1 | `0` |
| `6*7` | Multiplication at column 2 | `42` |
| `9223372036854775807*0` | Multiplication at column 20 | `0` |
| `9223372036854775807*2` | Multiplication at column 20 | Arithmetic overflow at column 20 |
| `9223372036854775808` | Syntax error at column 1 | Evaluation never starts |

## What is proved

The central statement quantifies over every form and every source label.
The expected tree records the label, line and byte column of each node.

```lean
theorem parse_pretty (e : Form) (source : String) :
    parse (pretty e) source = .ok (located source e)
```

* `NixLean.Lexer.lex_repr` proves that tokenizing a printed in-range
  numeral returns exactly the numeral and the correctly positioned EOF.
  `NixLean.parse_repr` and `NixLean.parse_product` use the actual parser.
  `NixLean.parse_repr_overflow` proves the exact syntax diagnostic for
  the decimal rendering of **every** natural at least 2⁶³.
* `NixLean.Roundtrip.parse_pretty_symbols` covers the import parser
  `parseWithSymbols` with any incoming symbol table. These expressions
  leave that table unchanged.
* `NixLean.Roundtrip.execute_pretty` follows the source through parsing,
  lowering, optimization, compilation, the VM limits check and JSON
  serialization. It covers every combination of constant folding and
  branch pruning. The emitted code has at most four instructions and
  no nested blocks.
* `NixLean.Roundtrip.run_pretty` proves the interpreter's actual JSON
  entry point returns the same specified result for any primitive
  implementation, filesystem interface, working directory and either
  global-cache setting. With default limits it visits one to three
  expressions and finishes with the initial global heap size.

The shared expected result uses multiplication in the natural numbers.
It returns the decimal representation when the result fits, otherwise an
overflow diagnostic located at the operator. Neither execution theorem
assumes a successful parse, successful lowering, successful execution or
an in-range product.

## How the proof connects to the implementation

The proof follows the lexer's byte cursor through UTF-8 prefixes, the
longest-match lookahead for paths, the scan for a decimal point and the
line and column updates. A loop invariant handles both early termination
at `*` and consuming an entire digit run through EOF. The proof uses
[the numeral decoder theorem](../NixLean/Proofs/Integer.lean) at the
resulting spans and reduces the production token parser on the proven
token stream. The back ends use
[the checked compiler theorem](../NixLean/Proofs/Compiler.lean) and
[the interpreter entry-point theorem](../NixLean/Proofs/InterpreterRun.lean).

Local syntax uses `Lean.mkPrivateNameCore` to reference the lexer's private
helpers and the existing decimal-digit lemma. This couples the proof to
their Lean module names. The shorthands expand to identifiers or the
ordinary `unfold` tactic. Lean's kernel checks the resulting proof terms.
The audit reports only `propext`, `Classical.choice` and `Quot.sound`.

The scope excludes signs, alternative numeral spellings, whitespace,
comments, additional operators and general syntax trees. It also excludes
CLI argument handling, native code generation and equality with the
upstream C++ implementation. These remain separate test and trust
boundaries.

## Reproduction

Inside `nix develop`, run the targeted proof build and
[dependency audit](../Tests/RoundtripAudit.lean).

```sh
lake build NixLean.Proofs.Roundtrip
lake env lean -DwarningAsError=true Tests/RoundtripAudit.lean
```

The audit also checks the concrete source examples `6*7` and
`9223372036854775807*2` for every VM optimization setting. Independent
CLI probes against Nix 2.35.6 agreed on the table above in the interpreter
and all four VM modes, comparing JSON, error categories and exit status.
