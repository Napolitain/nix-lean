# The verified scalar compiler

The VM is a second evaluator for a terminating, first-order fragment. It
runs its own bytecode. It never falls back to the wider interpreter.

```sh
nix develop
lake build nixlean NixLean.Proofs.Surface
lake env lean Tests/CompilerAudit.lean
lake env lean --run Tests/Compiler.lean
.lake/build/bin/nixlean eval --engine vm --json \
  --expr 'let x = y + 1; y = 41; in if x > 0 then x else throw "bad"'
.lake/build/bin/nixlean compile --dump-bytecode --no-opt \
  --expr 'let x = 20; in (y: x + y) 22'
```

Both expressions evaluate to 42. The second command prints instructions
without running them. Use `--no-fold` and `--no-prune` independently or
`--no-opt` for both. The tests run every accepted example under all four
settings.

## Literal folding

The [optimizer](../NixLean/Compiler/Optimizer.lean) folds successful unary
operations, integer operations, Boolean equality, and string addition,
equality and ordering. The two strings must total at most **256 UTF-8 bytes**.
This conservative compiler limit bounds each comparison and concatenation
before it runs. It is independent of the runtime limit. Larger operations
stay in the program, as do failures with their original source positions.
The folder does not substitute variable definitions. Context-bearing
strings are outside the scalar language.

```sh
.lake/build/bin/nixlean compile --dump-bytecode \
  --expr 'if ("k" + "42" == "k42") == true then 42 else throw "bad"'
```

With both passes enabled this emits `PUSH 42` and `HALT`. Once the guard
is a Boolean literal, the folder visits only the selected branch. With
`--no-prune` the compiler retains the other arm verbatim and counts it
against the instruction budget. Both arms still undergo validation and
lowering. An unknown guard can require optimizing both arms, and a lazy
binding's producer may be optimized even when it will never be forced.

## Accepted source

[Lowering](../NixLean/Compiler/Lowering.lean) accepts signed 64-bit integers,
Booleans, null, context-free plain strings, integer arithmetic, string addition,
scalar equality, integer and string ordering, Boolean operations, conditionals,
assertions, `throw`, `abort`, simple immediate lambda applications and acyclic
groups of named assignments. It recognizes the corresponding scalar constants
and error functions selected from unshadowed `builtins`.

* `(x: (y: x + y) 22) 20` binds each argument lazily in the lexical scope
  of the call. General function values and indirect calls are outside the VM.
* `let x = y + 1; y = 41; in x` uses a forward reference. The compiler tests
  each right-hand side for free occurrences of pending names. A definition
  can leave the simultaneous group once it is independent of every pending
  name. A shrinking hash set tracks these names. Nested binders can shadow them.
* `let x = x; in 42` is outside the subset even though the interpreter can
  return 42. The dependency check counts references inside unused branches.
  The VM rejects all cycles before execution.
* `true`, `false` and `null` follow lexical shadowing. References to `__curPos`
  are rejected even under a binder with that spelling.
  Rebinding a primitive such as `__sub` used by an operator is unsupported.
* The [upstream grammar](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/parser.y)
  implements `x <= y` as `!(y < x)`. This forces the right operand first.
  Addition validates the left addend before forcing the right. Integer
  division truncates toward zero and detects overflow even at `minInt / -1`.
* Floats, collections, attribute selection outside the specified globals,
  string and path interpolation, file operations and other builtins are
  outside the subset. Unsupported constructs are rejected even in unused
  arms. The CLI runs scope validation on the entire source before lowering.

## Machine and specification

The [surface relation](../NixLean/Semantics/Surface.lean) describes an
observation of a parsed expression. It keeps simultaneous groups, lexical
applications and Boolean syntax. A group must satisfy its equations in one
final environment. For a logical operator the truth table determines whether
the right operand matters. If both right-hand truth values give the same
answer, even a right-hand error is unobservable. The relation shares the
scalar domain, primitive operations and named lookup below. It has no
dependency on lowering, scheduling, optimization or the machine.

The [scalar denotation](../NixLean/Semantics/Scalar.lean) maps a
term and a name-based environment to a scalar or a diagnostic. A binding
maps its name to a delayed outcome in the environment where the expression
was defined. Evaluation is structurally recursive on this finite language.
Its [simultaneous binding specification](../NixLean/Semantics/Bindings.lean)
states equations for every defined name in the final environment and
preserves the meaning of all inherited names.

[Emission](../NixLean/Compiler/Compiler.lean) resolves names to zero-based
slots, starting at the outermost binder. The nearest binding of a name wins.
The [machine](../NixLean/VM/Execute.lean) uses a value stack and an array of
delayed outcomes. A `BIND_THUNK` keeps the slots at the definition site,
appends a slot for its body and restores the original environment when that
body returns. A producer runs with an empty value stack. `BRANCH` runs one
block and rejoins an explicit continuation. `HALT` returns the current block's
stack. Malformed code such as stack underflow or an invalid slot is diagnosed.

Structured instructions keep the machine total and support a direct induction
over terms with arbitrary continuation code. The bytecode is a Lean inductive
type in memory. Compact binary encoding, a register allocator, arbitrary jumps
and persistent bytecode caches remain open design choices. Array loads are
constant time. Retaining slots in a thunk can cause a copy when extending an
array, so nested binds can allocate quadratically. Native memoization relies
on Lean's `Thunk` runtime. The semantics and proofs constrain observations
without asserting allocation counts, instruction timing or at-most-once
physical execution.

## Proof boundary

The [surface preservation theorem](../NixLean/Proofs/Surface.lean) covers
every expression tree accepted by the executable subset check.

```lean
theorem surface_correct {e : Expr} {t : Term} (h : lower e = .ok t)
    (opts : Optimizations) (out : Outcome) :
    Surface.Observes e [] {} [] out ↔ VM.execute (compileWith t opts) = out
```

The equivalence establishes existence and uniqueness of the specified
outcome on that domain. Its hypothesis concerns conversion alone. It does
not require successful evaluation, agreement with upstream or a particular
choice of optimizer flags. The proof uses
[`NixLean.Compiler.compile_correct`](../NixLean/Proofs/Compiler.lean).

```lean
theorem compile_correct (t : Term) (opts : Optimizations) :
    VM.execute (compile t opts) = eval t []
```

It covers all core terms and options, including ill-typed terms, unbound
variables and failures. Equality here is equality of scalar outcomes, including
the diagnostic category, location and message. The stack and environment
representations differ. The stronger `emit_correct` theorem states that for
any name-based environment, initial value stack and continuation, compiled
code either returns the same error or passes exactly one semantic result on
top of that stack to the continuation.

| Checked property | Evidence |
| --- | --- |
| All successfully lowered surface trees agree with the scalar denotation in every lexical environment | [`lowerExpr_correct`](../NixLean/Proofs/Surface.lean), [`lowerGroup_correct`](../NixLean/Proofs/SurfaceGroups.lean), [`lowerBinary_correct`](../NixLean/Proofs/SurfaceOps.lean) |
| The observations of the returned parser tree agree with emitted bytecode for successful parse and lowering | [`parsed_correct`, `surface_correct`](../NixLean/Proofs/Surface.lean) |
| Representable integers retain their exact signed value, all others overflow, and successful division gives the truncating quotient | [`checked_exact`, `checked_overflow`, `div_exact`](../NixLean/Proofs/Scalar.lean) |
| Agreement on all free names suffices for equal observations, including under shadowing | [`eval_congr`, `unused_let`](../NixLean/Proofs/Scalar.lean) |
| The hash-set dependency test agrees with the free-variable definition | [`independent_iff`](../NixLean/Proofs/Bindings.lean) |
| Every successful schedule constructs a solution to the simultaneous equations, and its body agrees with every solution | [`schedule_correct`](../NixLean/Proofs/Bindings.lean), [`compile_group_correct`](../NixLean/Proofs/Compiler.lean) |
| Both optimization passes preserve observations for every combination of switches | [`optimize_correct`](../NixLean/Proofs/Optimization.lean) |
| The optimizer preserves large string operations, folds small appends and never increases the sum of literal string bytes | [`defer_large_string`, `fold_small_append`, `optimize_literalBytes`](../NixLean/Proofs/Optimization.lean) |
| Lexical slots, stack execution and compiled results agree with the scalar specification | [`resolve_correct`, `emit_correct`, `compile_correct`](../NixLean/Proofs/Compiler.lean) |
| Static resource checks accept exactly the programs within the declared limits | [`check_exact`](../NixLean/Proofs/Limits.lean) |
| The guarded API returns the serialized semantic outcome for code within its default limits | [`checked_compile_correct`](../NixLean/Proofs/Compiler.lean) |

The source theorem starts with a tree and assumes successful lowering.
`parsed_correct` composes it with the actual parser and specifies the tree
that the parser returns. Neither theorem establishes that the parser implements
the upstream grammar, that every semantically valid scalar input is accepted,
or that the surface specification matches upstream on every input. Static
validation in the CLI is separate. The serialized-result theorem uses the
same JSON printer on both sides. Correct JSON escaping and compatibility
with upstream Nix need separate tests. The wider interpreter, recursive heap,
closures, string contexts, filesystem and store operations are outside
these theorems.

The [non-vacuity witnesses](../Tests/CompilerAudit.lean) exercise the
preconditions. `conditional_text` reduces the actual parse and lowering of
`if true then 42 else throw "bad"`. `lexical_application` starts with the
tree of `let x = 20; in (y: x + y) 22`. Each proves that the input lowers,
that its observation is 42, and that every optimizer configuration returns
42. These finite checks use Lean’s `decide +kernel` reduction inside a proof.
They rely on the kernel and do not invoke native evaluation as a proof rule.
The `literal_text` witness checks the exact two instructions for the string
guard above. For arbitrary strings and optimization settings, `append_demand`
checks the result or size error when demanded and the successful alternative
when the same operation occurs in an unselected arm.

## Resource behavior

The VM defaults to 2,000,000 instructions and 1,024 nested blocks. The CLI
sets them with `--fuel` and `--max-depth`. [The guard](../NixLean/VM/Limits.lean)
counts the entire emitted program, including unchosen branches, suspended
producers and all halt instructions. Optimization can therefore change
whether a program fits a budget. A failure reports `resource` before execution.
This check describes program structure. Elapsed time, process memory and
native stack use require independent limits.

Lowering also caps active lexical names at 1,024 to bound simultaneous group
expansion. A single scalar string concatenation can produce at most 16 MiB
of UTF-8 bytes. The arithmetic on byte lengths precedes allocation.
[`append_exact`](../NixLean/Proofs/Scalar.lean) states exactly when the
operation succeeds. This explicit host limit is part of the executable
scalar specification. It is separate from Nix language errors.

The optimizer's literal byte bound counts all string literal occurrences
in the resulting tree, including retained dead arms and lazy producers.
It excludes diagnostic text, names and source labels. The bound concerns
retained literal data. Total temporary allocations, compile time and peak
memory need independent measurements.

[Tests](../Tests/Compiler.lean) include operand failure order, shadowing,
unsupported forms, integer boundaries, all optimization settings, malformed
bytecode, exact resource boundaries and a chain of 40 duplicated references.
[The dependency audit](../Tests/CompilerAudit.lean) prints the axioms of
the results above. The proofs use kernel-checked terms and only Lean's
standard `propext`, `Quot.sound` and `Classical.choice` axioms.
