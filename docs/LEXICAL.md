# Lexical binding and sharing

## What the compiler theorem establishes

[The compiler proof](../NixLean/Proofs/Compiler.lean) connects the scalar
denotation to the VM at three levels.

* `resolve_correct` quantifies over every list of named promises, including
  repeated names and promises that fail. An absent name and a valid slot
  are distinguished. A present name must address the promise selected by
  lexical lookup. The result is a statement about values in the encoded
  environment. Equal promises alone cannot distinguish the positions of
  two shadowing binders.
* `emit_correct` quantifies over every term, named environment, incoming
  stack and continuation. Success passes one additional result to the
  continuation in the original lexical slots. Failure returns the exact
  diagnostic. In particular the producer of a binding executes in the
  outer environment, the body uses the extended environment and the
  continuation resumes in the outer one.
* `compile_correct` includes the optimizer and the final one-result check.
  It starts in the empty environment. The separate `checked_compile_correct`
  theorem handles the static instruction and nesting limits.

The [structural safety proof](BYTECODE-SAFETY.md) shows that the encoding
premise covers every slot array of the correct length. It independently
excludes missing slots, operand underflow and invalid producer or final
result heights for generated code. This matters because a scalar failure
can carry any diagnostic, including one identical to a VM error.

Scalar primitives are shared with the VM. The independent
[interpreter comparison](INTERPRETER-PROOF.md) checks the integer cases.
Physical allocation bounds, VM thunk memoization and pointer identity
across higher-order values remain outside these results.

## Lexical scope

[Lexical.lean](../NixLean/Proofs/Lexical.lean) strengthens the positional
claim. If `x` is absent from `inner`, resolving `x` in
`inner ++ x :: outer` returns the slot at `outer.length`. This is the
nearest binder independently of slot contents. `resolve_absent` proves
the converse for a failed lookup.

For an unnamed simple closure, `apply_simple` exposes evaluation of any body
in the captured environment extended with just its argument. `apply_labeled`
covers arbitrary definition sites and labels, including propagation of a
name into an immediately nested lambda for rendering.
`nearest` proves shadowing, and `delay_alias` proves reuse of the
resolved address for an existing lexical variable. The latter accounts
for the indirection used by recursive overrides. The special source
position expression `__curPos` bypasses normal lexical lookup.

For a closure with body `y`, `projection` identifies the exact force
action, including for a suspended cell. `projection_cached` gives the
returned value or exception and the state change for an evaluated cell.
`projection_vm` compares that observation with the actual bytecode
emitted for the variable. The represented simple frames may shadow each
other. A lookup must succeed in these frames and its target must hold
the corresponding scalar observation. No relationship between unrelated
heap entries and VM slots is needed for this one read.

## Sharing in a complete call

[`shared_argument`](../NixLean/Proofs/LexicalSharing.lean) covers the
application `(x: x + x) E` with arbitrary source positions and any ordinary
formal name. The argument can be any nonliteral integer expression in
the [certified fragment](INTERPRETER-PROOF.md). The interpreter installs
a suspended expression for this class. Literals and previously bound
variables use other allocation paths.

The proof constructs successful lowering and compares the reference
evaluator action to `VM.execute` for every optimization choice. It also
identifies the final interpreter machine. One fresh slot is allocated,
existing cells are retained, and the job runs with that slot marked
as evaluating. Let `k` be the argument's bounded number of expression
visits.

| Outcome of E | Applications | Forces | Cache hits | Expression visits |
| --- | ---: | ---: | ---: | ---: |
| Integer, including when doubling overflows | 1 | 1 | 1 | 5 + k |
| Failure | 1 | 1 | 0 | 4 + k |

These are counter increments. The fresh cell follows the runtime
completion policy. It retains a success or a language error and restores
a suspended job for a retryable resource error. The second operand is
skipped if the first fails.

The argument must resolve its globals normally and the initial machine
must have no slot redirects. One spare heap cell and at least five
additional depth and step units beyond the argument bound suffice.
This theorem concerns the interpreter evaluation action before rendering
and the VM before its static guard. General closure compilation,
pattern arguments, dynamic scope, recursion and higher-order equality
remain outside the comparison.

## Checking the premises

[The audit](../Tests/LexicalAudit.lean) includes kernel proofs for the
actual text `(x : x + x) (20 + 1)` and `(x : x + x) (20 / 0)`. The first
retains 21 and returns 42. The second retains and returns the division
diagnostic at column 17. Other witnesses compare a shadowing parameter
with a different captured value and recover a failure from the nearest
of two captured frames. These use arbitrary primitive dispatchers and
file interfaces. The general theorems use the existing
[trust boundary](../TRUSTED_COMPUTING_BASE.md).

```sh
lake build NixLean.Proofs.LexicalSharing
lake env lean -DwarningAsError=true Tests/LexicalAudit.lean
```
