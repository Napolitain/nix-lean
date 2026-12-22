# Trusted computing base and assumptions

## Interpreting a proof

The [verification matrix](VERIFICATION.md) identifies the theorem attached
to each claim. Trusting those theorems requires the Lean 4.35.0 kernel,
the imported definitions and the ordinary logical principles their proof
terms use. The [Lean reference on axioms](https://lean-lang.org/doc/reference/latest/Axioms/)
describes the distinction between definitions, proofs and assumed principles.

* [The audit](scripts/audit.py) builds the library and runs Lean's
  [declaration replay tool](https://github.com/leanprover/lean4/blob/v4.35.0/src/LeanChecker.lean)
  against each module's imports. This uses the same kernel and assumes
  the imported environment is valid. The audit separately runs all
  `Tests/*Audit.lean` files with warnings treated as errors and checks each
  `#print axioms` report. The allowlist is `propext`, `Quot.sound` and
  `Classical.choice`. The text scan also rejects common escape hatches in
  the project. This scan is a lint check. Dependency reports cover the
  named declarations and their dependencies. Adding a theorem requires
  a review of its statement and its inclusion in an audit.
* Concrete witnesses use kernel reduction, including `decide +kernel`.
  Several examples raise Lean's local recursion or heartbeat limits to
  reduce a parser, a symbol table or a concrete heap. These settings
  change proof checking resources. They introduce no additional logical
  assumptions. No proof relies on trusting compiled native decision code.
* The specification can be wrong or incomplete. The scalar VM shares
  primitive definitions with its denotation. A theorem about emission
  therefore cannot, by itself, validate those primitives against upstream
  Nix. The direct interpreter comparison covers a smaller domain.
  Independently recorded cases and the [review](docs/REVIEW.md) test the
  adequacy of the models.
* Proofs of effectful actions reason about Lean's `IO` representation.
  The abstract world parameter is a nonempty token type in the pinned
  [ST definitions](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/System/ST.lean).
  [EvalState](docs/EVAL-STATE.md) uses this representation directly.
  Its definitions pass the input token once to the next action or return
  it. A lifted action supplies its successor token. Lean's types alone do
  not enforce this discipline. Review new primitives for linear use and
  retest IO ordering after changing compilers. Native execution relies on
  correct erasure of the token and preservation of effect order. No proof
  constructs a token. A theorem conditional on a returned action does not
  guarantee that the host will return or that another operation will
  respect every heap invariant.

## From checked definition to native executable

| Assumption | Consequence if it fails |
|---|---|
| Lean compiler, Lake, native toolchain, linker and standard runtime preserve the checked program | The executable can disagree with the kernel's definitions |
| Allocation, reference counting, array uniqueness tests and Lean thunks behave according to their contracts | Values, sharing cost and memory safety can change in native code |
| OS, hardware, process facilities and resource limits behave as requested | Diagnostics, isolation, completion and timing can change |
| Binary64 arithmetic and host formatting operations have the expected behavior | Numerical observations at boundaries may drift |
| Pinned packages, fetched sources and established digest implementations are authentic | Version checks, build identities and dataset comparisons may be invalid |

The project's own heap, indirection map, string contexts and optimizer
remain verification targets. A checked property of a data structure
does not extend to every caller. In particular, legal-history premises
of the forcing theorem still need a compositional proof for arbitrary
builtins and imports.

`nixlean session` compares old and new values and skips a comparison when both
are the same object in memory. This pointer test is installed with
`implemented_by`, so no theorem covers it. The [engine](docs/REUSE.md) as a whole
is tested, not proved. The other commands do not use either.

Files that are [parsed ahead](docs/PARSE-AHEAD.md) on other cores are marked as
permanent, so that threads can share them without counting references. This is
also installed with `implemented_by`. It assumes that no other thread holds a
counted reference into such a tree, which the loader ensures by construction
and no theorem covers. The step that puts names into their final order is tested
against the ordinary parser, not proved. `--no-parse-ahead` avoids both.

## File and environment contract

The caller selects a **trusted, stable source tree**. The initial file
is explicitly named by the caller and is opened before the evaluation
root is applied. Relative paths in an expression use the working
directory. Relative paths in a file use its source directory.

The [file provider](NixLean/CLI/Files.lean) checks path boundaries,
resolves symlinks for reads, checks metadata and expects ordinary UTF-8
files of at most 16 MiB. A metadata query may examine a final link itself,
including a dangling link. Directory reads expose entry names and file
types. Search paths are explicit. A change to a symlink, directory or
file between checks and reads can invalidate this contract, as can an
inconsistent provider. Permission bits and link targets come from host
tools, usually through a [helper process](docs/SOURCE-PATHS.md#read-capability-and-host-assumptions)
running the same executable. The import cache assumes unchanged files and a
fixed evaluation profile for one run.

**The read root is not an OS sandbox.** It does not impose a complete
information-flow policy. Errors, traces and results can reveal input
paths and data. By default host environment values are hidden. Passing
`--impure` explicitly lets expressions read the CLI's process environment,
which may contain secrets. It also exposes a timestamp and system name.
[Home-relative paths](docs/PARSER.md#home-relative-paths) use the supplied
absolute `HOME` without an ownership check or account database fallback.
Expanding a path grants no additional read access.
`--read-only` permits local source hashing, text and derivation planning
and syntactic dependency checks. It adds no process isolation. `--source-view`
allows a later read through an archive's logical name. This relies on
the immutability of the unfiltered source for that entire invocation.
A change between archiving and reading could invalidate the name.

Raw file hashing and archive encoding also accept binary contents. For
owner-execute bits and uninterpreted link targets the CLI trusts fixed
[host metadata tools](docs/SOURCE-PATHS.md). It passes absolute paths
without a shell. The tools must faithfully return one mode per argument
in order and the exact target bytes for each link. A compromised tool or
a concurrent writer could change computed store names. The embedded
[fetchurl expression](vendor/nix/README.md) is a pinned Nix input treated
as data by the evaluator. It does not fetch files during evaluation.

For untrusted programs use an independently isolated process with
sanitized environment, read-only inputs, disabled network access and
external CPU, memory, output and wall-time limits. Parser and interpreter
budgets limit particular operations. They cannot bound the entire
process's resident memory, native stack or the cost of each primitive.

## Testing and performance

[The differential runner](scripts/nix_oracle.py) depends on macOS
`sandbox-exec` or Linux Bubblewrap. It exposes the runtime, fixture
directories and Nix store read-only, clears the ambient environment,
blocks networking, limits files and CPU, and kills timed-out process
groups. Darwin RSS monitoring is sampled and may miss transient peaks.
The [Linux policy](docs/DIFFERENTIAL.md#isolation-and-limits) caps
address space and accounts for Lean's runtime stack in its data limit. No
weaker fallback runs generated programs. Fixed package checks execute
trusted repository cases inside the Nix build. The timing harness uses
trusted frozen inputs without differential sandbox startup overhead.

The designated oracle, diagnostic classifier, JSON decoder, random
program generator, clocks, CPU counters and OS memory reporting can all
bias empirical claims. Differential tests and benchmarks are external
evidence. The Lean kernel does not depend on their success.

## Store and future cache

The [SHA-256 dependency](vendor/lean4-hash/README.md) is written in Lean.
[Kernel checks](NixLean/Proofs/Hash.lean) connect the pinned provider to
the dependency's specification. The [state layout](docs/DIGEST.md) used
for planning, source paths and hash builtins gives the same bytes on
every input. The [substitution theorems](NixLean/Proofs/Digest.lean)
include the full checked planning action. Interpreting that specification as the
standard hash, and the correctness of store-name and addressing rules,
remain assumptions for interoperability. The proof makes no claim about
cryptographic strength. Other declared fixed-output digests are parsed
as metadata. The evaluator does not fetch or verify their payloads.

The [disposable store test](Tests/Graph.py) gives upstream Nix one fresh
writable directory. It relies on OS isolation, Nix's local-store root
mapping, SQLite records and the oracle's serialization. The test compares
bytes and edges without building or contacting the running daemon. NixLean
has no store client or registration path. A name alone cannot establish
that an object exists. A future adapter would need explicit contracts
for authorization, closure registration, content identity, protocol and
read-back. See [the store study](docs/STORE.md).

The [registration test](docs/REGISTRATION.md) separately trusts Nix to
authenticate the source copy, validate derivation additions and report
store validity. The adapter translates a restricted ATerm format to
version 4 JSON outside the evaluator. Reading back both literal bytes
and structured data tests this translation. No mathematical proof
connects the adapter, the database or Nix's CLI to the graph theorem.

The [incremental prototype](docs/CACHE.md) assumes complete, current,
materialized scalar inputs. Its type-indexed entries carry proofs of
origin. Reconstructing such evidence from disk, observing changing
external state, and reusing data across evaluator versions remain
open. There is no cross-process cache of user evaluation results.
