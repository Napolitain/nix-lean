# Connecting the reference interpreter to the scalar VM

The main result is [`NixLean.Interpreter.run_checked`](../NixLean/Proofs/InterpreterRun.lean).
For a certified expression within the stated limits, the actual
`Runtime.run … .json` action returns the JSON or diagnostic of
`Pipeline.execute (Pipeline.compileWith t opts)`. This holds for every
combination of constant folding and branch pruning. It includes global
frame installation and rendering, and quantifies over the primitive
dispatcher, file interfaces and working directory.

## Fragment and limits

[`Fragment e k budget`](../NixLean/Proofs/Interpreter.lean) is a judgement
about the existing located `Expr` tree. It does not evaluate expressions.
The bounds are conservative. The interpreter may use fewer steps when it
takes a shorter branch or stops at a failure.

| Allowed syntax | Type of success | Bound on expression visits |
| --- | --- | --- |
| Located signed 64-bit integer | Integer | 1 |
| Unary minus | Integer | 2 plus the operand |
| Integer `+`, `-`, `*`, `/` | Integer | 1 plus both operands |
| Integer `==`, `<` | Boolean | 1 plus both operands |
| `if` with Boolean condition and same-type arms | Type of the arms | 1 plus the test and the larger arm |
| `assert` with Boolean condition | Type of its body | 1 plus the test and the larger of the test and body |

Each node carries its own source location. Unary minus charges an extra
step because the interpreter evaluates a synthetic zero before subtraction.
A failed direct equality assertion repeats its test when constructing the
diagnostic. The bound accounts for this second pass. The syntax
judgement permits arbitrary signed literal payloads in the
tree. Textual negatives normally reach the evaluator through unary minus.
The Boolean expressions here come from comparisons or control flow.
Identifiers such as `true` are shadowable bindings in Nix and lie outside
this fragment.

[`certify`](../NixLean/Proofs/InterpreterCertificate.lean) returns a kind, a
budget and a proof of fragment membership, or no certificate.
`certify_complete` proves that every derivation of the judgement produces
that exact result. The checker lives in the proof modules. Neither CLI
engine calls it.

* The interpreter requires enough cells to install the global frame.
  `default_capacity` proves that the current catalogue fits the default
  heap in either cache mode.
* The remaining step allowance and recursive depth must each be at least
  the visit bound. The depth requirement is sufficient and can
  overestimate actual call depth.
* The guarded VM API requires at most 2,000,000 instructions and 1,024
  nested blocks in the compiled program. Its static check counts both
  branches, including the unchosen one.

The special cases of zero depth, an already exhausted step budget and
insufficient space for globals have separate resource theorems. No claim
is made that crossing any conservative bound implies a runtime error.

## Proof structure

1. [`checkedInt_correct` and `arithmetic_correct`](../NixLean/Proofs/InterpreterArithmetic.lean)
   identify the interpreter actions with the scalar specification for
   every signed input. The mathematical intermediate is checked before
   conversion. Division uses `Int.tdiv`, truncating toward zero. Zero
   divisors and the minimum integer divided by −1 yield distinct errors.
2. [`binary_int`, `binary_error_left`, `binary_error_right`, and `eval_if`](../NixLean/Proofs/InterpreterControl.lean)
   cover actual dispatch, evaluation order and state threading. For
   desugared operators the lexical lookup must agree with the global
   frame. The standalone `eval_if` equation imposes no syntax or execution
   requirement on the unchosen arm.
3. [`fragment_correct`](../NixLean/Proofs/Interpreter.lean) constructs a
   successful lowering for every derivation, including programs that
   return diagnostics. It relates the interpreter to `Core.eval`,
   `Surface.Observes` and the compiled VM. For an arbitrary initial machine
   with global name resolution, the interpreter action equals a pure
   action whose state increments only the expression count. This
   establishes preservation of the heap, configuration, other counters
   and IO state.
4. [`run_json` and `run_checked`](../NixLean/Proofs/InterpreterRun.lean)
   specialize to a fresh interpreter, render the scalar value, preserve
   the complete diagnostic on failure and apply
   [the verified compiler and VM size checks](COMPILER.md). A successful
   lowering is an explicit argument of `run_checked`, supplied by
   `fragment_correct`.

## Boundaries and checks

This proof covers the specified typed subset. Dynamic type errors, name
lookup of user variables, function calls, thunks, recursive bindings,
floating point, builtins, filesystem access, context strings and CLI
argument processing are outside it. See [the verification matrix](../VERIFICATION.md)
for independent results on some of these components. The semantic target
is the project's scalar language. Conformance to upstream Nix is tested
separately. Native execution relies on the
[trusted components](../TRUSTED_COMPUTING_BASE.md).

[The audit witnesses](../Tests/InterpreterAudit.lean) check all four optimizer
settings and both global cache modes on actual text. For example,
`if 1 < 2 then -7 / 3 else 1 / 0` yields `-2` within nine visits.
The expression `(9223372036854775807 + 1) / (1 / 0)` reports overflow
at column 22, preserving the first error. The parser accepts
`if 1 then 2 else 3`, and the certificate checker proves it falls
outside the typed fragment.

The equations concern the actual state and IO actions in Lean. Proofs
use kernel reduction and standard Lean theorems. The concrete witnesses
use `decide +kernel` for closed checks. No native evaluation supplies proof
evidence. The witnesses exercise the real parser on particular inputs
and make no general parsing-correctness assertion. The lexer uses list membership for operator punctuation so
these closed checks reduce in the kernel. `punctuation_eq` proves equality
to the corresponding string membership test for every character.

```sh
lake build NixLean.Proofs.InterpreterRun NixLean.Proofs.InterpreterCertificate
lake env lean -DwarningAsError=true Tests/InterpreterAudit.lean
```
