# Architecture

NixLean is a standalone native executable. The two evaluation engines share
one source language. The interpreter covers the larger language and owns a
heap. The compiler accepts a smaller scalar fragment with a precise
[semantic contract](SEMANTICS.md). A VM rejection is always visible to the
caller. Neither engine invokes Nix, Lix, Snix or a store service.

```mermaid
flowchart TD
  text["UTF-8 source"] --> lex["Lexer and tokens"]
  lex --> parser["Precedence parser and binding construction"]
  parser --> check["Located tree, symbol table and scope check"]
  check --> ref["Interpreter"]
  ref <--> heap["Addressed heap, lexical frames and import map"]
  ref <--> io["Read-only file provider and optional host inputs"]
  io -->|imported source| lex
  ref --> render["Value rendering"]
  check --> lower["Scalar subset check and lowering"]
  lower --> opt["Folding and branch pruning"]
  opt --> emit["Bytecode with lexical slots"]
  emit --> vm["Static limits and stack machine"]
  vm --> scalar["Scalar rendering"]
  render --> cli["Value or diagnostic"]
  scalar --> cli
```

## Boundaries

| Component | Responsibility | Main entry points |
|---|---|---|
| [Syntax](NixLean/Syntax) | Tokenize, parse, merge dotted definitions and retain source sites | `Lexer.lex`, `parse`, `parseWithSymbols` |
| [Runtime](NixLean/Runtime) | Values, thunks, heap operations, numbers, dependency metadata and bounded regex | `Runtime.Machine`, `Heap.Cell`, `NixString` |
| [Interpreter](NixLean/Eval) | Scope validation, evaluation, forcing, application, primitive dispatch and output | `validateScoped`, `operations`, `Runtime.run` |
| [Specifications](NixLean/Semantics) | Scalar denotation, surface observations and a separate small-step lazy calculus | `Core.eval`, `Surface.Observes`, `Lazy.Step` |
| [Compiler](NixLean/Compiler) | Reject out-of-fragment trees, schedule acyclic groups, optimize, resolve slots and emit structured instructions | `Pipeline.lower`, `Pipeline.compileWith` |
| [VM](NixLean/VM) | Bound the program statically, then run lexical slots and a value stack | `VM.check`, `VM.execute` |
| [Proofs](NixLean/Proofs) | Relate specifications, interpreter operations and generated programs | [Verification matrix](VERIFICATION.md) |
| [Command line](Main.lean) | Parse options, install providers, select engine, report diagnostics and count work | [CLI modules](NixLean/CLI) |
| [Tests](Tests) and [scripts](scripts) | Check behavior against recorded observations and separately installed oracles | [Differential testing](docs/DIFFERENTIAL.md) |

## Native dependencies

The interpreter and VM share a [compact JSON encoder](NixLean/Runtime/JsonOutput.lean).
It copies unescaped UTF-8 directly, escapes control characters with Nix's
spelling and orders object keys. The input parser uses Std's parser combinators.
Importing Lean's compiler JSON implementation from the CLI pulled in compiler
initialization before the first expression. The independent
[encoding test](Tests/Encoding.lean) can still use that decoder, as can the
separate heap inspection tool. Neither is linked into the evaluator.

## From source to a value

1. The lexer tracks byte positions, lines and interpolation modes. The
   parser handles precedence, special list-item grammar and the ambiguity
   between sets and argument patterns. It constructs nested sets for dotted
   keys and rejects conflicting static definitions. See [parser details](docs/PARSER.md).
2. The parser interns names as it recognizes syntax. [Scope validation](NixLean/Eval/Resolve.lean)
   visits both branches of a conditional, all defaults and unused bindings.
   An otherwise unbound name can be deferred by an enclosing `with`.
3. [Global installation](NixLean/Eval/Catalogue.lean) initializes a fresh heap.
   Address zero holds the builtin set, including its own address. The
   default image contains immutable initial cells. The impure profile adds
   time and system values in a per-command copy. It receives environment
   access through a separate provider. Unsupported names raise a diagnostic
   only on demand.
4. Ordinary evaluation returns a value in weak head normal form. Functions
   retain the environment and source directory in which they were defined.
   A list holds an array of addresses. An attribute set maps names to
   addresses, with a separate sparse map of definition positions.
5. The requested observer determines further demand. A selected integer
   can leave almost the entire package set suspended. JSON generally walks
   reachable lists and sets and honors the special string and output
   projections. Benchmark comparisons use identical observations.

## Why an addressed heap

Recursive environments can point to slots before their values exist.
The heap is an array indexed by `Nat`. An environment holds addresses
instead of recursive Lean objects. This makes identity available without
pointer inspection and lets the interpreter detect reentry, cache an
exception and describe each update in a proof. Heap cells live until the
evaluation ends. This simplicity costs memory on large, mostly dead graphs.
There is no tracing collector or slot reuse within a run.

The [evaluator action](docs/EVAL-STATE.md) threads Lean's abstract IO
token through one result type. Language success and failure carry an
updated machine. A host error propagates separately. The `.run.run`
boundary exposes the same result as
`ExceptT Diagnostic (StateT Machine IO)`. A caught failure retains other
completed thunks. The mutually dependent evaluator operations
are a depth-indexed record of functions, so the operational equations are
available to Lean's kernel. A total recursive call consumes depth without
requiring a termination claim about Nix programs.

The [heap layout](docs/CELL-LAYOUT.md) distinguishes successful and
failed cells directly. A pending cell holds its job's payload directly
until a demand marks the slot as evaluating. A retry restores the original
cell. [Unary calls](docs/CALLS.md) can retain two
addresses without a list. A batch that would exceed the allocation limit
takes the checked loop, preserving the exact first failure.

`Env.frames` is a chain of ordered maps and [parameter nodes](docs/FRAMES.md),
nearest frame first. A simple lambda can bind its argument without building
a map. `Env.scopes` holds the deferred `with` chain separately. For
recursive sets with `__overrides`, indirect lexical slots let old closures
see the replacement binding without overwriting an unrelated shared cell.
A direct reference to an installed lexical variable can reuse its address.
Two syntactically equal function expressions otherwise remain distinct.

Text rendering has a separate, local set of visited containers. A nonempty
list is identified by its value cell. A set is identified by its bindings
table, even if a call forwards the set to a different cell. The machine
assigns these tables monotone identifiers, reserving two for the initial
builtin namespace and the canonical empty set. These identifiers affect
the `«repeated»` display marker only. They are never keys for Nix equality
or cross-run caching. See [the sharing probes](docs/SHARING.md).

## Where order matters

Numeric symbol IDs encode creation order. The CLI passes the root table
to the interpreter, which extends it while parsing imports and producing
dynamic keys. Recursive alias installation, equality, `deepSeq` and
`appendContext` can expose this order. JSON, `attrNames` and `attrValues`
use lexical name ordering. Source positions belong to a definition, even
if it shares a value with another definition. The separate position map
also supports `functionArgs` and diagnostics for file-backed expressions.

## Performance decisions

Lean can reuse a uniquely referenced array when it is updated. Holding
on to a previous machine or heap can turn an update into a copy. Heap
writes use small state transformations and copy no previous state into
a closure. Recursive references use indices. The cached initial image can
still require a copy on its first mutation. A kernel proof of value
preservation does not determine the code generated by the native compiler.
[Measurements](BENCHMARKS.md) and source-level counters address different
questions.

| Change | Switch for comparison | Contract |
|---|---|---|
| Reuse immutable initial cells | `--no-globals-cache` | Same initial heap and frame, including per-command host extensions |
| Intersect from the smaller map | `--no-fast-intersect` | Same right-hand field addresses and definition sites for every key |
| Represent a unary call as two addresses | `--no-compact-calls` | Same force and apply operations |
| Batch unary map and list jobs | `--no-batch-calls` | Same allocation order, diagnostics and heap prefix on failure |
| Direct simple lambda frames | `--no-direct-frames` | Same nearest lexical slot and captured argument |
| Intern import symbols in a separate table | `--staged-symbols` to enable | Same order for all names in the stream and no updates on parse failure |
| Reuse recursive dispatch by depth | `--no-shared-ops` | Same operations at every depth |
| Share field names and store binary calls directly | `--no-compact-fields` | Same field identities and jobs |
| Build mapped attribute indexes in order | `--no-linear-fields` | Same fields, addresses, order and failures |
| Erase only replaced positions on update | `--no-sparse-sites` | [Same position for every name](docs/FIELD-UPDATES.md) |
| Reuse the first `zipAttrsWith` group and update later ones in place | `--no-seed-zip`, `--no-alter-zip` | Same addresses per name, in source order |
| Fold successful constants | `--no-fold` | Same scalar outcome, including arithmetic errors |
| Prune constant control flow | `--no-prune` | Same scalar outcome with no demand on the discarded arm |

The VM represents instructions as a Lean inductive type. Structured
blocks make stack effects and continuation proofs tractable. Slots use
an array of Lean thunks. Appending to captured slot arrays can copy their
contents. Compact byte encoding, register allocation, specialized closures,
and tail calls remain candidates for measured experiments. See the
[compiler design](docs/COMPILER.md).

## Files, store and reuse

[Host files](NixLean/CLI/Files.lean) implement an explicit interface for
path resolution, metadata, directory entries, reads and parsing. Ordinary
imports cache one thunk per resolved source within an evaluation. Scoped
imports carry caller bindings and bypass that map. The tree must remain
stable. The [trust contract](TRUSTED_COMPUTING_BASE.md) describes the
limits of these checks.

The [source archive encoder](NixLean/Source/Archive.lean) consumes a
bounded reader. It can defer owner-execute checks until a batch of regular
files is available. The [projected source view](NixLean/Runtime/SourceView.lean)
separates logical source positions from physical reads of a previously
archived tree. The opt-in mode refuses to follow symlinks inside projections.

[Strict derivation planning](NixLean/Store/Plan.lean) receives a digest
implementation and previously observed producer digests. Source and
derivation names are consequences of serialized inputs. No build or
registration callback exists. The normal evaluator keeps producer hashes.
Only `graph` retains unmasked bytes and computes a bounded
[reachable subgraph](docs/GRAPH-PROOF.md). See the [scope of comparison](docs/GRAPH.md).

The [scalar reuse experiment](docs/CACHE.md) is a separate, proved API.
A new CLI invocation always starts with fresh user state. The
[store integration study](docs/STORE.md) covers the next boundary.
Generating a valid derivation requires the exact input graph, serialization
and registration in a real store. The PoC performs none of these writes.
