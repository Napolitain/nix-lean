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
  Pure code here never manufactures or executes a world token. A theorem
  conditional on a returned action does not guarantee that the host will
  return or that another operation will respect every heap invariant.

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
inconsistent provider. The import cache assumes unchanged files and a
fixed evaluation profile for one run.

**The read root is not an OS sandbox.** It does not impose a complete
information-flow policy. Errors, traces and results can reveal input
paths and data. By default host environment values are hidden. Passing
`--impure` explicitly lets expressions read the CLI's process environment,
which may contain secrets. It also exposes a timestamp and system name.
`--read-only` selects the syntax-only dependency rules for
`appendContext`. It does not add process isolation.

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
The Linux policy additionally uses address-space and data limits. No
weaker fallback runs generated programs. Fixed package checks execute
trusted repository cases inside the Nix build. The timing harness uses
trusted frozen inputs without differential sandbox startup overhead.

The designated oracle, diagnostic classifier, JSON decoder, random
program generator, clocks, CPU counters and OS memory reporting can all
bias empirical claims. Differential tests and benchmarks are external
evidence. The Lean kernel does not depend on their success.

## Store and future cache

The evaluator has no daemon, write, build or cryptographic data path.
Strings bearing dependency metadata do not establish that a store
object exists. A future adapter would require explicit contracts for
the client library, daemon authorization and protocol, dependency
closure, registration, content identity and established digest
implementations. See [the store study](docs/STORE.md).

The [incremental prototype](docs/CACHE.md) assumes complete, current,
materialized scalar inputs. Its type-indexed entries carry proofs of
origin. Reconstructing such evidence from disk, observing changing
external state, and reusing data across evaluator versions remain
open. There is no cross-process cache of user evaluation results.
