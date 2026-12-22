# Verification matrix

The strongest result applies to a first-order scalar subset of Nix. The
native interpreter accepts a wider language. Its heap, forcing operation,
lexical lookup and selected complete evaluations have separate proofs.
**There is no proof that all programs in the interpreter agree with Nix.**
The [semantics](SEMANTICS.md) define the observations. The
[trust boundary](TRUSTED_COMPUTING_BASE.md) explains what remains assumed.

## Check the evidence

```sh
nix develop
lake build
python3 scripts/audit.py
bash scripts/check.sh
```

The [audit script](scripts/audit.py) checks Lean sources for forbidden
proof mechanisms. It builds the library and asks `leanchecker` to replay
each compiled declaration against its module's imports. The audit checks
the replay log against every library source, currently the umbrella module
and 136 modules under `NixLean/`, including [59 proof modules](NixLean/Proofs).
It also replays the [six vendored Lean modules](vendor/lean4-hash).
Replay uses the same Lean kernel. It adds a check on the compiled library
and leaves the kernel in the trusted base.

The script also runs each `Tests/*Audit.lean` file with warnings as errors.
The current 34 files request **524 dependency reports** via
`#print axioms`. Each report must appear and list only a subset of
`propext`, `Quot.sound` and `Classical.choice`. The count includes example
witnesses and helper lemmas. It measures audit coverage, never the number
of language features verified. Closed reduction checks use
`decide +kernel`. Native decision procedures supply no proof evidence.
The CI package check runs this audit independently of the Nix oracle.

## What the central theorem says

From [Surface.lean](NixLean/Proofs/Surface.lean), in the pipeline namespace

```lean
theorem surface_correct {e : Expr} {t : Term} (h : lower e = .ok t)
    (opts : Optimizations) (out : Outcome) :
    Surface.Observes e [] {} [] out ↔ VM.execute (compileWith t opts) = out
```

This quantifies over every accepted expression, observation and combination
of passes. The biconditional gives both directions, including failures.
[Surface.Observes](NixLean/Semantics/Surface.lean) describes simultaneous
bindings by equations, a lexical application by binding its argument, and
short circuiting by Boolean observations. The compiler schedules acyclic
groups and emits stack operations. Both use a shared scalar domain,
primitive semantics and named lookup. Errors include the modeled category,
position and message.

Acceptance is substantive. [Kernel-checked witnesses](Tests/CompilerAudit.lean)
include a conditional with an unused throw and a lexical application. The
[review](docs/REVIEW.md) constructs a cyclic counterexample to extending
the equations to arbitrary recursive programs, and shows that lowering
rejects it. The theorem concerns mathematical VM execution. The guarded
API also needs the [static limits](NixLean/Proofs/Limits.lean). Resource
results can differ across optimizer settings when code sizes differ.

## From text to an exact result

The [decimal round-trip proof](docs/ROUNDTRIP.md) starts one stage earlier.
For a canonical nonnegative decimal or a product of two independently
in-range decimals, `parse_pretty` proves recognition and the exact positions.
`execute_pretty` and `run_pretty` prove the expected decimal JSON result
or a located overflow diagnostic on both engines. The bounds for this
family are proved, including the VM guard. Standalone printed naturals
at least 2⁶³ have a separate exact rejection theorem. Local macros
reference private lexer definitions for these proofs. The Lean kernel
checks every resulting proof term.

## Coverage by property

**Proved** means a Lean kernel-checked statement under the listed
conditions. **Tested** means executable examples or differential evidence.
**Assumed** means the claim relies on an external contract. **Open**
identifies work with no such proof, including unsupported features.

| Property | Proved scope and principal evidence | Boundary |
|---|---|---|
| Compiler preservation | [Scheduling](NixLean/Proofs/Bindings.lean), [emission](NixLean/Proofs/Compiler.lean), [lowering](NixLean/Proofs/Surface.lean) and [limits](NixLean/Proofs/Limits.lean). Named environments, arbitrary continuations, delayed slots, branches, immediate lambda calls and errors | Tested against upstream on [eligible expressions](docs/DIFFERENTIAL.md). General recursive groups and first-class function values are outside the VM |
| VM safety | [`bytecode_safe`](docs/BYTECODE-SAFETY.md) excludes structural faults on every compiled term. Success leaves exactly one result, and a block preserves its caller's stack. This holds even when an intentional error looks identical to a machine fault | The proof concerns structured bytecode. Native memory and stack availability are assumed |
| Optimization | [`optimize_correct`](NixLean/Proofs/Optimization.lean) for folding and pruning, individually and together, for every term and environment. [Literal folding](docs/COMPILER.md#literal-folding) bounds combined UTF-8 bytes for string operations. [Global frame reuse](NixLean/Eval/Catalogue.lean) and [sparse intersection](NixLean/Proofs/Intersection.lean) have separate results | Costs are measured. No general theorem about eliminating thunks, comparing function identities or moving effects |
| Evaluator actions | [Representation equivalence](docs/EVAL-STATE.md) with the previous transformer stack for return, bind, map, state, exceptions, lifted IO and the interpreter observer | The observer converts its three subactions. A simulation of two independently compiled evaluators is outside this result |
| Interpreter optimizations | [Shared dispatch](NixLean/Eval/Interpreter.lean) preserves the entire interpreter action. [Mapped fields](docs/FIELD-INDEX.md) preserve immutable name cells and binary applications. The two batched builtins agree with checked loops on their final machine, failures and ordered fields | Holds compact representation fixed across batch comparisons. Pointwise representation lemmas and switch tests cover compaction separately |
| Executable interpreter vs VM | [`run_checked`](docs/INTERPRETER-PROOF.md) equates actual interpreter JSON or a full diagnostic with the checked pipeline for certified integer arithmetic, comparisons and control flow, with sufficient cells, steps and depth. `certify_complete` covers the certificate checker | The fragment is narrower than VM acceptance. The CLI's argument handling and byte I/O are tested |
| Heap layout, jobs and parameters | [Completed and suspended cells](docs/CELL-LAYOUT.md) preserve the force protocol. The fused force action equals the reference action at every interpreter depth and under every observer. Packed job dispatch equals the original action. [Map and genList](docs/CALLS.md) batches match checked loops for every capacity. [Direct frames](docs/FRAMES.md) preserve nearest lookup, shadowing and forwarding | [Repeated forcing](docs/CALL-HISTORY.md) at one slot covers both call arities and arbitrary finite demand histories, including retries and host failures. Whole-program equivalence of arbitrary heaps with different layouts is open |
| Lexical scope and closures | [Nearest slot, shadowing, captured frames and argument forwarding](docs/LEXICAL.md). `shared_argument` compares both engines for `(x: x + x) E` with a nonliteral certified integer argument, normal globals, no redirects and sufficient resources | Dynamic `with` lookup, pattern defaults, aliasing in general recursive groups and higher-order equality are tested |
| Lazy evaluation and recursion | [`run_iff`, `diverges_iff` and `prefix_shares`](NixLean/Proofs/Lazy.lean) for an [independent lazy calculus](NixLean/Semantics/Lazy.lean). [Examples](NixLean/Proofs/LazyExamples.lean) distinguish reentry, ignored arguments, successful and failing memoization, and divergence | A simulation of the entire reference interpreter by that calculus is open. One exhausted budget cannot establish divergence |
| Real heap and forcing | [Heap stability](NixLean/Proofs/Heap.lean), [`force_once` and `force_retry`](NixLean/Proofs/Force.lean) and [actual execution examples](NixLean/Proofs/ForceExamples.lean). A returned non-resource outcome with a live active slot persists through legal heap changes | Requires that recursive jobs preserve the live slot and later changes satisfy `Heap.History`. Proving this for every interpreter operation is open |
| Recursive interpreter histories | [Real binders and arbitrary finite demand schedules](docs/RECURSION.md) for independent recursive groups with aliases, failures, retries, productive cycles and a shared step budget. The closure and reentry fragment refines the separate lazy relation | General mutual recursion, redirected slots and arbitrary intervening jobs remain open |
| String contexts | [Append and join](NixLean/Proofs/Context.lean) preserve exactly the union of dependency memberships. [Dependency conversions](NixLean/Proofs/Dependencies.lean) characterize discarding and adding outputs | [Read-only transformations](docs/CONTEXTS.md) are tested. Store existence, realization and copy semantics are open |
| Attributes | [Static path demand, defaults and merge](docs/SELECTION.md), right-biased [lookup and source positions](NixLean/Proofs/Context.lean) and [fast vs scanning intersection](NixLean/Proofs/Intersection.lean) for every key | Dynamic names, `__overrides`, order and pointer-sensitive equality are tested |
| Arithmetic | [Checked bounds](NixLean/Proofs/Scalar.lean), [interpreter arithmetic and division](NixLean/Proofs/InterpreterArithmetic.lean), [bitwise operations](Tests/VersionsAudit.lean) | Mixed and floating-point arithmetic, decimal conversion and JSON rendering are tested |
| Scanner and imports | [Fused scans and punctuation dispatch](docs/PARSER.md) preserve tokens, locations and failures for every input relative to the reference scanner. [Staged import interning](docs/IMPORT-SYMBOLS.md) preserves order, ranks and table contents. [Replay](docs/SYMBOL-REPLAY.md) preserves arbitrary continuations for the same name stream | Shared grammar mistakes are possible. Exact token agreement with Nix and general parser correctness remain open. Direct and staged grammar outputs are compared experimentally |
| Parsing and lexing | [Integer scan, literal round trip and token-level `a + b * c` precedence](NixLean/Proofs/Integer.lean), [symbol table validity and projection](NixLean/Proofs/Symbols.lean). `parsed_correct` composes successful parsing and lowering | The source round trip above is limited to numerals and products. General syntax recognition and pretty-print round trip remain open. The [parser sweep](docs/PARSER.md) measures acceptance only |
| Incremental reuse | [Cache](docs/CACHE.md) validity and refresh agree with fresh scalar evaluation including absent inputs and errors. The key fixes the exact term, and callers supply current materialized inputs | Experimental in-memory API. No persistence or derivation reuse |
| JSON strings | [Exact byte scan and quoting](NixLean/Proofs/JsonOutput.lean) for every Lean string. The production UTF-8 test detects exactly the characters requiring escapes. The encoder equals an independent scalar traversal with a separate hexadecimal table | The decoder, composite objects and the rest of rendering are tested. Two proof-only macros refer to the private scanner by Lean name. The kernel checks the resulting terms |
| Source encoding | [Field recovery and regular file round trip](NixLean/Proofs/SourceArchive.lean), permission insertion and [digest bridge](NixLean/Proofs/Hash.lean). [The specialized provider](docs/DIGEST.md) preserves every byte and the checked planning action | Directory traversal, stable filesystem observations and agreement with the external digest standard are assumptions or tests |
| Derivations | [Masking and exact dependency projection](NixLean/Proofs/Description.lean), [fixed-output identity and declared output coverage](NixLean/Proofs/DescriptionPlan.lean) | Complete byte serialization, store naming, error order and producer substitution are compared empirically |
| Store registration in tests | [Register and read back 1,398 Hello and 19 synthetic plans](docs/REGISTRATION.md) with Nix 2.35.6 | Empirical only. Disposable stores and pre-seeded source objects, no daemon or builds |
| Graph traversal | [Exact reachable plans or a missing reachable node](docs/GRAPH-PROOF.md) over arbitrary finite tables, including cycles | Assumes the supplied table. The contents of the records, registration and build effects are outside the graph theorem |
| File dependencies | [Read-only refresh](docs/READ-CACHE.md) agrees with fresh evaluation in each new world, including missing files, errors, ordered search and policy changes. Evidence tracks the original answer and observations | Requires a consistent snapshot and trusted entry provenance. No effect on CLI evaluation or the store |
| Reuse between evaluations | The [reuse algorithm](docs/REUSE.md) returns the unique fresh answer after any change to the work of named lazy values, for every honest store. It finishes whenever fresh evaluation does. [`session_correct`](NixLean/Proofs/Sweep.lean) extends this to sessions with a bottom-up phase that may stop early | A model with abstract addresses and work. `nixlean session` implements an extended version that is tested against fresh evaluations, but not proved to be an instance |
| Host effects and diagnostics | Modeled scalar diagnostics are preserved by compilation | Trace order, locations, error categories, exit codes, imports and file restrictions are tested. OS behavior and stable reads are assumed. Exact upstream formatting is open |

## Maintaining the boundary

Changing a builtin, guard, binding representation or primitive can affect
more than its result. Check the first error, whether an unused argument
executes, whether a failure is shared, and whether a context or source
position is lost. For additions to the verified fragment, give acceptance
and rejection witnesses, extend the independent observation relation first,
and audit the new theorem dependencies. Keep [compatibility results](COMPATIBILITY.md)
separate so that agreement with a finite oracle corpus cannot be mistaken
for a proof.
