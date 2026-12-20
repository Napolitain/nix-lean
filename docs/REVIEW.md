# Independent review of the scalar compiler

The central result covers the finite scalar language accepted by
[`Pipeline.lower`](../NixLean/Compiler/Lowering.lean). It gives a meaningful
semantic guarantee for that domain. A claim of general Nix compatibility,
or of verified execution of the wider interpreter, would exceed the proof.

This review focuses on the compiler theorem. Three additional results now
connect a [certified arithmetic and control-flow fragment](INTERPRETER-PROOF.md)
to the actual interpreter, account for [closure capture and a shared argument](LEXICAL.md),
and rule out [structural bytecode faults](BYTECODE-SAFETY.md). Each has
its own domain and preconditions.

## What the proof establishes

* [`surface_correct`](../NixLean/Proofs/Surface.lean) quantifies over every
  observation and optimizer setting. Its hypothesis is successful lowering.
  The equivalence gives existence and uniqueness of the specified outcome,
  since the total VM has a single outcome. A failed evaluation remains in
  scope. [`conditional_text` and `lexical_application`](../Tests/CompilerAudit.lean)
  witness the acceptance condition by kernel reduction.
* The [surface relation](../NixLean/Semantics/Surface.lean) keeps simultaneous
  bindings and describes short-circuiting by Boolean truth tables. For a
  successful schedule, [`schedule_correct`](../NixLean/Proofs/Bindings.lean)
  constructs an environment satisfying the equations, then establishes
  agreement with **every** solution on the body. The argument works with
  shadowing and forward references. Completeness of the scheduler on every
  acyclic group is a separate open question.
* [`emit_correct`](../NixLean/Proofs/Compiler.lean) allows arbitrary input
  stacks, encoded lexical environments and continuations. Successful code
  pushes one value and restores the surrounding slots. A failure stops
  before the continuation. [`optimize_correct`](../NixLean/Proofs/Optimization.lean)
  includes ill-typed terms and unused errors. The equality compares full
  diagnostics, including positions and messages within the model.
* [`parsed_correct`](../NixLean/Proofs/Surface.lean) refers to the tree
  returned by the actual parser. Correct recognition of Nix syntax needs
  independent evidence. See [the verified decimal and precedence boundaries](PARSER.md).

The review ran `#print axioms` on these results and checked the two
[additional counterexample proofs](../Tests/ReviewAudit.lean). The dependency
reports contained only Lean's standard `propext`, `Quot.sound` and
`Classical.choice`. The finite acceptance witnesses use `decide +kernel`.

## Why the fragment condition matters

Consider `let x = x; in x`. Assign any scalar outcome, including an error, to
`x` and the simultaneous equation simply equates that outcome with itself.
[`cycle_observes`](../Tests/ReviewAudit.lean) proves this for arbitrary
outcomes. Applying preservation to both `true` and `false` would force the
same machine run to return two distinct Booleans. [`cycle_rejected`](../Tests/ReviewAudit.lean)
therefore proves that no successful lowering exists for this tree.
Upstream and the interpreter report recursive forcing on demand. The VM
reports `unsupported`. The unrestricted equations would be insufficient as
a semantics for recursive Nix programs.

The guard also rejects useful programs such as `let x = x; in 42` and
`if true then 42 else []`. Both yield 42 in the interpreter and upstream.
The expression `if true then 42 else throw false` belongs to the scalar
fragment and yields 42 on all three engines. The unused type error cannot
escape.

## Laziness, sharing and common assumptions

The scalar relation can assign a denotation to an unused argument or a
logical right operand even if that denotation is an error. Requiring that
denotation is sound here because accepted scalar computations are finite.
Extending this argument to divergent operands would require new rules.
The core models delayed bindings by pure functions. The VM uses Lean
`Thunk` cells. The compiler theorem preserves observable scalar results.
It imposes no bound on repeated work, allocations or physical thunk starts.

The [separate lazy calculus](../NixLean/Semantics/Lazy.lean) exposes first
demands and a mutable heap as explicit transitions. Its [runner proofs](../NixLean/Proofs/Lazy.lean)
relate completed executions to those transitions and distinguish a single
fuel failure from failure at every finite budget. The [examples](../NixLean/Proofs/LazyExamples.lean)
separate direct recursive forcing from a genuinely divergent function call.
These results do not transfer automatically to the CLI interpreter.
[`History.stable`](../NixLean/Proofs/Heap.lean) assumes a legal history from
a heap that already contains the cached cell. Proving that every interpreter
transition respects that protocol remains separate work.

The scalar specification and VM share [primitive operations](../NixLean/Semantics/Scalar.lean).
A wrong rule in both could survive the compiler proof. The guarded pipeline
also shares its JSON serializer with the right-hand side of
`checked_compile_correct`. The differential probes below test these boundaries
against upstream. They cannot establish universal agreement.

## Adversarial checks

[The deterministic matrix](../Tests/ScalarMatrix.py) combines 13 operators
with all ordered pairs of eight operands, including different failures.
It adds conditionals, assertions, applications, simultaneous bindings,
shadowing, integer boundaries and Unicode comparisons. The native optimized
VM matched Nix 2.35.6 on all **1,102** cases using typed JSON results,
error categories and exit status. Exact upstream diagnostic wording was
outside this comparison.

| Observation | Count |
| --- | ---: |
| Value | 324 |
| Type error | 377 |
| Throw | 196 |
| Abort | 196 |
| Division by zero | 6 |
| Overflow | 2 |
| Assertion | 1 |

A separate probe exposed a former lowering bug. In
`let __curPos = 3; in __curPos`, Nix's [parser](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/parser.y)
treats the reference as a location expression, even with a lexical binder.
Under `--expr` upstream returns null. The interpreter now agrees and the
scalar lowerer explicitly rejects the reference.

Run the checks from `nix develop`. The matrix prints the binary digest,
reports failing expressions on stderr, and accepts `--case N` to replay a
one-based case number.

```sh
lake build nixlean
python3 scripts/audit.py
lake env lean -DwarningAsError=true --run Tests/Compiler.lean
python3 Tests/ScalarMatrix.py
```

## Resource boundaries

The compiler theorem concerns mathematical VM execution. The CLI additionally
[checks](../NixLean/VM/Limits.lean) emitted instruction count and block depth.
At `--engine vm --fuel 2` these native observations show why the distinction
matters.

| Expression | Default | `--no-fold` | `--no-prune` | `--no-opt` |
| --- | --- | --- | --- | --- |
| `1 + 2` | 3 | resource | 3 | resource |
| `if true then 42 else throw "bad"` | 42 | 42 | resource | resource |
| `1 + 9223372036854775807` | resource | resource | resource | resource |

With default limits the third expression reaches its overflow error.
The check counts unchosen blocks and suspended producers too. Lowering
also limits lexical scope to 1,024 names. Forward, reverse and independent
1,024-binding groups all ran successfully in the review. The 1,025th
binding triggered a resource diagnostic.

A single string append has its own 16 MiB limit in the scalar model. With
`x0 = "a"` and `xN = xPrevious + xPrevious`, both engines returned false for
`x24 == ""`. At `x25 == ""` Nix returned false while the VM reported
`resource`. Placing `x25` in an unchosen arm still returned the selected
value. The static code limits cannot bound elapsed time or peak memory.
