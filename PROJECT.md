# Project — NixLean: A formally verified, high-performance Nix evaluator in Lean 4

## 1. Mission

Develop a new implementation of the Nix expression language entirely in Lean 4, with three primary objectives:

- **Compatibility:** Evaluate existing Nix expressions without requiring any syntax changes.
- **Correctness:** Machine-check the language semantics, compiler transformations and evaluator correctness using Lean 4.
- **Performance:** Eventually outperform upstream C++ Nix, Lix and Snix on representative evaluation workloads.

The implementation should ultimately be capable of evaluating existing nixpkgs, NixOS configurations, Home Manager configurations and flakes while retaining interoperability with the existing Nix store, daemon, binary caches and build infrastructure.

The initial project is a two-week proof of concept. Prioritize a correct, executable, measurable implementation over architectural completeness.

Do not assume that Lean 4 is inherently faster than C++. Every performance claim must be demonstrated through reproducible benchmarks.

## 2. Research and reference implementations

Before implementing the evaluator, investigate the following primary sources:

- [Eelco Dolstra's PhD thesis — The Purely Functional Software Deployment Model](https://edolstra.github.io/pubs/phd-thesis.pdf), particularly Chapter 4 and Section 4.3.
- [Official Nix language reference](https://nix.dev/manual/nix/stable/language/).
- [Upstream Nix implementation](https://github.com/NixOS/nix), particularly `src/libexpr`.
- [Lix](https://git.lix.systems/lix-project/lix).
- [Snix](https://snix.dev/), particularly its evaluator, bytecode VM, language specification and compatibility tests.
- [Lean 4 reference manual](https://lean-lang.org/doc/reference/latest/).

Establish a pinned upstream Nix version as the authoritative compatibility target.

Document discrepancies between the original mathematical semantics, modern documentation and actual upstream behavior.

Study existing implementations for architectural ideas, compatibility issues and known performance bottlenecks. Preserve appropriate licensing and attribution.

Investigate whether other formalizations of Nix already exist before duplicating research.

## 3. Technical requirements

Use:

- Lean 4 stable, pinned through `lean-toolchain`.
- Lake as the build system.
- Native executable compilation.
- Nix flakes for reproducible development environments.
- GitHub Actions for continuous integration.
- Lean's standard library wherever sufficient.
- Additional dependencies only when justified.

The evaluator, parser, compiler, optimization passes and formal specifications should be written in Lean 4.

Avoid introducing Rust, C++ or handwritten C into the evaluator during the initial PoC. External tooling for benchmarking, differential testing and CI may use other languages.

Do not implement the evaluator as a wrapper around upstream Nix.

Upstream Nix may be used as a testing oracle and, eventually, for store-related operations.

## 4. Proposed repository architecture

Start with the following logical organization. Adapt it when justified by implementation experience.

```text
NixLean/
├── Syntax/
│   ├── Token.lean
│   ├── Lexer.lean
│   ├── Parser.lean
│   ├── AST.lean
│   └── SourceLocation.lean
├── Semantics/
│   ├── Values.lean
│   ├── Environment.lean
│   ├── Evaluation.lean
│   ├── Errors.lean
│   └── ObservationalEquivalence.lean
├── Runtime/
│   ├── Heap.lean
│   ├── Thunk.lean
│   ├── Closure.lean
│   ├── AttrSet.lean
│   └── StringContext.lean
├── Eval/
│   ├── Interpreter.lean
│   ├── Force.lean
│   ├── Apply.lean
│   └── Builtins.lean
├── Compiler/
│   ├── IR.lean
│   ├── Lowering.lean
│   ├── Bytecode.lean
│   ├── Compiler.lean
│   └── Optimizer.lean
├── VM/
│   ├── Machine.lean
│   └── Execute.lean
├── Proofs/
│   ├── Syntax.lean
│   ├── Evaluation.lean
│   ├── Heap.lean
│   ├── Compiler.lean
│   └── Optimization.lean
├── CLI/
├── Tests/
├── Benchmarks/
└── Main.lean
```

Maintain a clear distinction between:

- Mathematical specification.
- Executable reference implementation.
- Optimized implementation.
- Correctness proofs.
- Compatibility tests.

Avoid creating empty modules merely to satisfy the proposed structure.

## 5. Formal verification philosophy

The main verification target is **observable semantic correctness**.

We explicitly accept a trusted computing base to avoid spending most of the project verifying unrelated infrastructure.

### Trusted components

Initially assume correct operation of:

- Hardware and operating system.
- Lean kernel, compiler and standard runtime.
- Memory allocation and reference-counting infrastructure.
- External filesystem interfaces under documented contracts.
- Existing Nix daemon and store operations under documented contracts.
- Established cryptographic library implementations used for compatibility.

Custom runtime structures implemented inside the project remain subject to verification where practical.

Document every assumption and its consequences.

### Properties to verify

Prioritize the following:

| Property | Priority |
|---|---|
| Compiler semantic preservation | Critical |
| Optimization correctness | Critical |
| Lazy evaluation correctness | Critical |
| Variable resolution | Critical |
| Recursive bindings | Critical |
| Thunk memoization | Critical |
| String context preservation | Critical |
| Attribute selection and merging | High |
| Arithmetic semantics | High |
| Parser correctness | High |
| Lexer correctness | Medium |
| Error message formatting | Low |

Do not treat matching internal representations, allocation patterns or execution instruction sequences as correctness requirements.

Two evaluators may have completely different internal implementations while being observationally equivalent.

### Formal semantics

Define an independent mathematical specification of a core Nix language.

Consider an inductive evaluation relation, small-step semantics, big-step semantics with explicit heap threading, or another suitable formalization.

Address:

- Environments.
- Closures.
- Laziness.
- Mutable heap abstractions represented through explicit state transitions.
- Memoization.
- Recursive bindings.
- Evaluation errors.
- Divergence.
- Observable sharing.

Choose the formalization after evaluating the proof obligations it introduces.

Nix is Turing-complete. Do not incorrectly assume that every valid Nix expression terminates.

A fuel-based executable evaluator is acceptable during development, but fuel exhaustion must remain distinct from Nix language errors and genuine divergence.

Avoid defining the central correctness theorem in terms of opaque `partial` definitions that cannot support meaningful reasoning.

### Desired theorems

Work toward machine-checked statements corresponding to these properties:

\[
\operatorname{Eval}(\operatorname{Optimize}(e),\rho)
\approx
\operatorname{Eval}(e,\rho)
\]

\[
\operatorname{Execute}(\operatorname{Compile}(e),\rho)
\approx
\operatorname{Eval}(e,\rho)
\]

\[
\operatorname{Parse}(\operatorname{PrettyPrint}(e))
\approx e
\]

Adapt the precise statements to the actual semantics and their required preconditions.

Eventually investigate:

\[
\operatorname{IncrementalEval}(e,\rho,C)
\approx
\operatorname{FreshEval}(e,\rho)
\]

for every cache satisfying its validity invariants.

### Proof integrity

The following rules are mandatory for completed verification work:

- No `sorry` or `admit`.
- No unapproved custom axioms.
- No circular specifications.
- No weakening theorem statements solely to make proofs pass.
- No unsatisfiable preconditions to obtain vacuous correctness.
- No replacing semantic correctness with syntactic equality when inappropriate.
- No silently excluding difficult cases.
- No counting differential tests as mathematical proofs.
- Audit theorem dependencies with `#print axioms`.
- Document any use of compiler-dependent proof mechanisms.

Maintain a verification matrix identifying which properties are proven, assumed, tested or unimplemented.

A small meaningful proof is preferable to a large collection of trivial theorems.

## 6. Nix language implementation

Implement the language progressively.

### Phase A — Core expressions

Support:

```nix
42
-42
3.14
true
false
null
"hello"
[ 1 2 3 ]
{ a = 1; b = 2; }
```

Implement arithmetic, comparisons, boolean operations, operator precedence and associativity according to the pinned upstream implementation.

Pay attention to:

- Signed 64-bit integer representation.
- Arithmetic overflow.
- Integer division.
- Floating-point behavior.
- Type mismatches.
- Short-circuit evaluation.

Do not accidentally expose Lean's arbitrary-precision integer semantics as Nix semantics.

### Phase B — Functions and bindings

Support:

```nix
let
  double = x: x * 2;
in
  double 21
```

```nix
{ a, b ? 10, ... }: a + b
```

```nix
let
  makeAdder = x: y: x + y;
in
  makeAdder 20 22
```

Implement:

- Lexical scoping.
- Closures.
- Curried functions.
- Function application.
- Attribute-set arguments.
- Default arguments.
- Ellipsis.
- Argument aliases.
- Variable shadowing.
- Recursive `let` bindings.

### Phase C — Attribute sets and control flow

Support:

```nix
rec {
  x = 20;
  y = x + 22;
}
```

```nix
let
  x = { a.b.c = 42; };
in
  x.a.b.c
```

Implement:

- `inherit`.
- `inherit (expression)`.
- `with`.
- `assert`.
- `if then else`.
- Attribute selection.
- Attribute existence checks.
- Attribute selection defaults using `or`.
- Dynamic attribute names.
- Nested attribute definitions.
- Attribute merging using `//`.
- List concatenation using `++`.

### Phase D — Strings, paths and imports

Implement:

- String interpolation.
- Indented strings.
- Escaping.
- Relative and absolute paths.
- Path interpolation.
- Path normalization.
- Imports.
- String dependency contexts.
- String coercion.

Model filesystem interactions behind explicit interfaces so the core semantics can be reasoned about independently of real I/O.

### Phase E — Builtins

Implement builtins incrementally, prioritizing those required by real nixpkgs evaluation.

Initially investigate:

```text
map
filter
foldl'
head
tail
length
elem
elemAt
concatLists
genList
listToAttrs
attrNames
attrValues
hasAttr
getAttr
removeAttrs
mapAttrs
intersectAttrs
isAttrs
isList
isString
isFunction
isInt
typeOf
toString
toJSON
fromJSON
seq
deepSeq
tryEval
throw
abort
trace
import
readFile
pathExists
```

Keep a machine-readable builtin compatibility matrix.

Missing builtins must produce explicit unsupported-feature diagnostics.

Never fabricate successful builtin behavior merely to advance compatibility tests.

## 7. Lazy evaluation and runtime architecture

This is one of the most important parts of the project.

Study the suitability of an explicit indexed heap with compact handles.

Investigate a representation conceptually containing:

```lean
abbrev Addr := Nat

inductive Cell where
  | suspended (expr : Expr) (env : Env)
  | evaluating
  | evaluated (value : Value)
```

This is an illustrative starting point. Refine the representation for correctness and performance.

The runtime must support:

- Deferred evaluation.
- Call-by-need semantics.
- Memoization.
- Sharing.
- Recursive structures.
- Detection of recursive forcing.
- Correct handling of errors during forcing.
- Closures retaining their lexical environments.

Investigate how Lean's reference counting, uniqueness-based mutation optimizations and array representations affect performance.

Avoid unintentionally copying large arrays, environments or heap structures during evaluation.

Consider compact integer identifiers for variables, interned strings and attribute names.

Explicitly test expressions such as:

```nix
let
  x = throw "must never execute";
in
  42
```

```nix
let
  x = x;
in
  x
```

```nix
let
  ones = [ 1 ] ++ ones;
in
  ones
```

Determine expected behavior using upstream Nix. Do not assume that all recursive structures are productive.

Investigate observable pointer-equality behavior, particularly for attribute sets containing functions.

```nix
let
  f = x: x;
  g = x: x;
in [
  (f == f)
  ({ a = f; } == { a = f; })
  ({ a = f; } == { a = g; })
]
```

Optimization passes must preserve observable sharing behavior where required for compatibility.

## 8. Compiler and virtual machine

After establishing a working reference interpreter, implement a small bytecode compiler and virtual machine if the remaining time permits.

Investigate:

- Stack-based versus register-based virtual machines.
- Compact bytecode encoding.
- Lexically resolved variable indices.
- Constant pools.
- Specialized arithmetic instructions.
- Efficient closure representation.
- Explicit call stacks.
- Tail-call elimination.
- Efficient thunk forcing.

Start with a restricted compiler supporting a formally defined subset of expressions.

Prove semantic preservation for that subset before expanding it.

Do not assume that bytecode automatically outperforms AST interpretation. Retain the reference evaluator as an independent benchmark and correctness oracle.

The initial compiler milestone should include a meaningful verified transformation involving variables, control flow or function application, beyond constant arithmetic alone.

## 9. Optimization strategy

Investigate optimization passes in increasing order of complexity.

| Optimization | Priority |
|---|---|
| String interning | High |
| Compact values | High |
| Lexical variable resolution | High |
| Efficient environment representation | High |
| Constant folding | High |
| Dead branch elimination | High |
| Closure specialization | Medium |
| Function inlining | Medium |
| Thunk elimination | Medium |
| Strictness analysis | Medium |
| Persistent bytecode caching | Medium |
| Incremental evaluation | Research priority |
| Parallel evaluation | Future |
| Native AOT compilation | Future |

Each semantic optimization should have:

1. A precise description.
2. An executable implementation.
3. Explicit correctness preconditions.
4. A semantic preservation proof where feasible.
5. Differential regression tests.
6. Benchmark results.

Maintain the ability to disable individual optimization passes for debugging and performance comparisons.

Avoid optimizing expressions in ways that introduce evaluation of otherwise unused computations.

For example:

```nix
if true then 42 else throw "failure"
```

must continue to return `42`.

## 10. Differential testing infrastructure

Develop an automated compatibility harness comparing NixLean with pinned upstream Nix.

Where available, additionally compare against Lix and Snix.

For every supported test case:

- Execute the same expression under each evaluator.
- Compare normalized observable results.
- Compare error categories.
- Compare exit status where appropriate.
- Apply consistent resource limits.
- Record timeouts separately.
- Save reproducible failing inputs.
- Automatically minimize discrepancies where practical.

Use structured representations such as JSON when appropriate, while accounting for the limitations of JSON serialization.

JSON comparison alone is insufficient for functions, lazy values, string contexts and recursive structures. Use suitable observation expressions and contextual tests for these cases.

### Property-based and differential fuzzing

Generate random Nix programs using a grammar-aware generator.

Include:

- Well-scoped, well-typed expressions.
- Dynamically invalid expressions.
- Nested closures.
- Recursive bindings.
- Deep attribute sets.
- Lazy errors.
- Integer boundaries.
- Unicode and string escaping.
- Malformed syntax.
- Shadowed variables.

Execute generated programs in an isolated environment with controlled filesystem access, disabled network access and bounded resource consumption.

Focus on discovering semantic discrepancies.

Maintain a permanent regression corpus.

## 11. Benchmarking

Build reproducible benchmarks comparing:

- Upstream Nix.
- Lix.
- Snix, where compatible.
- NixLean reference interpreter.
- NixLean optimized VM.

Record exact versions, compiler flags, hardware, operating system and cache conditions.

### Microbenchmarks

Measure:

- Arithmetic operations.
- Function calls.
- Closure allocation.
- Attribute selection.
- Attribute-set merging.
- Recursive evaluation.
- List mapping and filtering.
- Thunk allocation and forcing.
- String interpolation.
- Parsing throughput.

### Macrobenchmarks

Progress toward evaluating:

```bash
nix eval --impure --raw \
  --expr '(import <nixpkgs> {}).hello.drvPath'
```

And eventually:

```bash
nix eval --raw \
  .#nixosConfigurations.anubox.config.system.build.toplevel.drvPath
```

Use equivalent pinned inputs for comparisons. Adapt the configuration name to the available repository.

Measure:

- Wall-clock time.
- CPU time.
- Peak resident memory.
- Allocation counts where available.
- Number of forced thunks.
- Number of function applications.
- Parsing time.
- Compilation time.
- Execution time.
- Cache hit rate where applicable.

Separate:

- Process startup overhead.
- Cold evaluation.
- Warm evaluation.
- Repeated evaluation.
- Incremental evaluation after a small source change.

Ensure that all implementations actually force equivalent results.

Report medians and variability across repeated executions.

Never compare a partially implemented evaluator against complete upstream evaluation without clearly identifying differences in performed work.

## 12. Incremental evaluation research

A long-term differentiating feature should be fine-grained incremental evaluation.

Investigate how to reuse previously evaluated expressions across independent CLI invocations.

Potential dependency sources include:

- Source files.
- Imported expressions.
- Environment bindings.
- Attribute selections.
- Filesystem reads.
- Directory contents.
- Store paths.
- Evaluation configuration.
- Flake inputs.
- Builtin versions.

Model cache entries explicitly.

Investigate correctness conditions under which cached results can be safely reused.

Consider proving cache soundness for a restricted pure fragment first.

The ultimate objective is that modifying one small NixOS configuration file avoids reevaluating unrelated portions of nixpkgs and the NixOS module system.

Do not allow speculative cache reuse that could silently return an outdated derivation.

## 13. CLI design

Provide a familiar command-line interface.

```bash
nixlean eval --expr '1 + 2'
```

```bash
nixlean eval --json --expr '{ a = 42; }'
```

```bash
nixlean eval --file example.nix
```

```bash
nixlean eval --engine interpreter --expr '...'
```

```bash
nixlean eval --engine vm --expr '...'
```

```bash
nixlean parse example.nix
```

```bash
nixlean compile --dump-bytecode example.nix
```

```bash
nixlean eval --stats --file example.nix
```

Provide clear diagnostics with source locations.

Keep unsupported features explicit.

Document differences from upstream Nix CLI behavior.

## 14. NixOS integration

Keep the initial implementation entirely separate from the running system's evaluator.

The long-term objective is to replace only the expression evaluation and derivation generation components while reusing:

- Existing Nix daemon.
- Nix store.
- Build sandbox.
- Binary caches.
- Substitution infrastructure.
- Garbage collection.
- NixOS activation mechanisms.

Investigate the Nix C API and daemon protocol before introducing custom integrations.

The major compatibility milestone is generating byte-identical derivations and equivalent dependency graphs for existing packages.

Eventually support a workflow equivalent to:

```bash
drv=$(nixlean eval --raw \
  .#nixosConfigurations.anubox.config.system.build.toplevel.drvPath)

nix build "${drv}^*"
```

This requires correctly registering the derivation and its dependencies in the existing store.

Do not replace the system-wide Nix package, modify the active NixOS configuration or activate generated systems during PoC development.

## 15. Engineering quality

Include:

- Reproducible builds.
- Continuous integration.
- Formatting and linting.
- Unit tests.
- Differential tests.
- Regression tests.
- Proof checking.
- Benchmark scripts.
- Architecture documentation.
- A public compatibility matrix.

Maintain the following documentation:

```text
README.md
ARCHITECTURE.md
SEMANTICS.md
VERIFICATION.md
COMPATIBILITY.md
BENCHMARKS.md
ROADMAP.md
TRUSTED_COMPUTING_BASE.md
```

Document major architectural decisions and their tradeoffs.

Avoid premature abstraction, unnecessary dependencies, excessive metaprogramming and unmeasured optimization.

Every implemented feature should have an executable example and an associated correctness test.

## 16. Two-week execution plan

| Day | Main objective |
|---|---|
| 1 | Research, pinned references, development environment, architecture |
| 2 | Lexer, AST and initial parser |
| 3 | Parser completion for core syntax, differential testing |
| 4 | Formal semantics and executable core evaluator |
| 5 | Closures, environments and function application |
| 6 | Lazy evaluation, heap and memoization |
| 7 | Recursive sets and bindings |
| 8 | Strings, attribute operations and common builtins |
| 9 | Compatibility testing and semantic corrections |
| 10 | Verified compiler subset |
| 11 | Bytecode VM and compiler correctness proofs |
| 12 | Profiling and targeted optimization |
| 13 | Real-world evaluation experiments |
| 14 | Final benchmarks, verification audit and technical report |

Adjust the plan according to measured progress.

If full language compatibility proves too ambitious, prioritize a working, verified subset over incomplete implementations of numerous unrelated features.

## 17. Agent coordination

When multiple coding agents are available, divide responsibilities across independent workstreams:

- **Architecture agent:** Shared types, interfaces and design decisions.
- **Parser agent:** Lexer, grammar and parsing.
- **Semantics agent:** Mathematical specification and evaluation rules.
- **Runtime agent:** Heap, closures, environments and laziness.
- **Compiler agent:** Bytecode lowering and execution.
- **Verification agent:** Independent review and correctness proofs.
- **Compatibility agent:** Differential tests, upstream behavior and fuzzing.
- **Performance agent:** Profiling, benchmark infrastructure and optimization.

Establish shared interfaces before initiating parallel implementation.

Avoid multiple agents modifying the same foundational files without coordination.

The verification agent should independently review theorem statements and identify cases where the implementation satisfies an insufficient specification.

The compatibility agent should independently maintain the upstream testing oracle.

## 18. Success criteria

### Minimum viable PoC

- Native Lean 4 executable.
- Working parser for a documented Nix subset.
- Lexical closures.
- Lazy evaluation with memoization.
- Recursive bindings.
- Attribute sets.
- Basic builtins.
- Automated differential testing.
- At least one meaningful, machine-checked semantic preservation theorem.
- Reproducible performance measurements.

### Strong PoC

- High compatibility with a frozen, representative core-language test suite.
- Differential fuzzing.
- Verified bytecode compiler for a meaningful subset.
- Verified optimization passes.
- Performance comparisons with Nix and Lix.
- Successful evaluation of selected real-world Nix library expressions.

### Stretch goals

- Evaluation of `nixpkgs.hello`.
- Byte-identical derivation generation.
- Faster execution than upstream on selected representative workloads.
- Prototype incremental evaluation.
- Formally proven cache validity for a restricted language fragment.

### Long-term goals

- Complete modern Nix language compatibility.
- Existing nixpkgs compatibility.
- Existing NixOS configuration compatibility.
- Verified optimization pipeline.
- Competitive memory consumption.
- Faster cold and incremental evaluation than existing implementations.
- Drop-in CLI integration where practical.

## 19. Final instructions

Proceed autonomously with research, implementation, compilation, testing, proof checking and optimization.

Begin by producing a concise implementation plan and establishing the actual development environment. Then immediately start implementing.

Do not stop after producing a design document or repository skeleton.

Continuously compile and execute the project. Resolve failures as they arise.

At every milestone, distinguish:

- Implemented functionality.
- Mathematically proven properties.
- Empirically validated properties.
- Trusted assumptions.
- Known compatibility discrepancies.
- Measured performance.
- Remaining research questions.

**The objective is to discover whether Lean 4 can support a practical, formally verified, high-performance implementation of the Nix language. A negative performance result is scientifically valuable. Never sacrifice correctness or misrepresent benchmark results to make the experiment appear successful.**

---

**My additional recommendation:** I would give the coding agents this entire prompt as `PROJECT.md`, reference it from `AGENTS.md`, and maintain separate GitHub issues for the individual milestones.

I would also make the first meaningful performance checkpoint occur around day 6, once lazy evaluation and closures work. If Lean's runtime proves unexpectedly expensive, you want to discover that before investing heavily in the optimized compiler and its proofs.
