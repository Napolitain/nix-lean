# NixLean roadmap

The [project brief](PROJECT.md) describes a two-week PoC and a longer
research agenda. These milestones group the brief's objectives by
dependency. The implementation sequence and measurements in Git are the
record of work, independent of the proposed calendar.

## Proof of concept

| Milestone | Evidence delivered | Remaining boundary |
|---|---|---|
| [1. Establish the baseline](https://github.com/Napolitain/nix-lean/issues/1) | [Pinned sources and prior work](docs/RESEARCH.md), [trust boundary](TRUSTED_COMPUTING_BASE.md), [flake](flake.nix) and [CI](.github/workflows/ci.yml) | Upstream behavior is an empirical reference |
| [2. Parse real syntax](https://github.com/Napolitain/nix-lean/issues/2) | [Source locations and whole-tree syntax sweep](docs/PARSER.md), [source round trip](docs/ROUNDTRIP.md) | Home-relative paths, experimental pipes and a general grammar proof |
| [3. Implement laziness](https://github.com/Napolitain/nix-lean/issues/3) | [Closures, recursive sets, and a shared heap](ARCHITECTURE.md), [first timing before bytecode](Benchmarks/Checkpoint.md), [sharing probes](docs/SHARING.md) | Whole-program preservation of sharing |
| [4. Inventory primitives](https://github.com/Napolitain/nix-lean/issues/4) | [All pure builtin names and their limitations](builtins.json), [context observations](docs/CONTEXTS.md) and local imports | Store access, arbitrary byte strings and missing builtins |
| [5. Test compatibility](https://github.com/Napolitain/nix-lean/issues/5) | [Frozen core, differential fuzzer, replay and external sweeps](docs/DIFFERENTIAL.md) | Extend observer coverage and reduce unsupported inputs |
| [6. Specify behavior](https://github.com/Napolitain/nix-lean/issues/6) | [Independent semantics](SEMANTICS.md), [verification matrix](VERIFICATION.md) and [audits](scripts/audit.py) | Connect the lazy calculus to larger parts of the reference interpreter |
| [7. Prove a compiler](https://github.com/Napolitain/nix-lean/issues/7) | [Scalar lowering and optimization](docs/COMPILER.md), [structural safety](docs/BYTECODE-SAFETY.md), [direct interpreter comparison](docs/INTERPRETER-PROOF.md) | General recursion, structured values and higher-order closures in the compiler |
| [8. Measure equivalent work](https://github.com/Napolitain/nix-lean/issues/8) | [Process, stage and repeated benchmarks](BENCHMARKS.md), [real library and package metadata](Tests/corpus.nixpkgs.jsonl) | Complete packages, system configurations and controlled hardware runs |
| [9. Investigate reuse and integration](https://github.com/Napolitain/nix-lean/issues/9) | [Pure cache soundness](docs/CACHE.md), [refresh experiment](docs/INCREMENTAL-BENCH.md) and [store study](docs/STORE.md) | Persistent reuse and store registration |

## Next experiments

1. **Expand the package corpus.** [Issue 10](https://github.com/Napolitain/nix-lean/issues/10)
   has a [distinct evaluator profile](docs/PROFILES.md), a [read-only
   planner](docs/DESCRIPTION.md) and a pinned Hello comparison. Extend
   coverage of addressing modes and test more real package graphs.
2. **Prove whole histories for a recursive fragment.** [Issue 11](https://github.com/Napolitain/nix-lean/issues/11)
   now includes [interleaved demands and exact heap histories](docs/RECURSION.md)
   for independently recursive slots, with retry, reentry and productive
   observations. Next cover mutually recursive groups and redirected slots.
3. **Reduce package evaluation cost.** [Issue 12](https://github.com/Napolitain/nix-lean/issues/12)
   uses metadata and module workloads to investigate retention, environment
   cost and the time spent parsing imports. Require a switchable comparison,
   equivalent observations and a clear proof boundary for each change.
4. **Invalidate file dependencies safely.** [Issue 13](https://github.com/Napolitain/nix-lean/issues/13)
   has a [verified read-only model and single-file edit benchmark](docs/READ-CACHE.md).
   Next investigate trusted snapshot acquisition and cross-process entry
   validation. Keep derivations and unmodeled effects out of the cache.
5. **Compare real store graphs.** [Issue 14](https://github.com/Napolitain/nix-lean/issues/14)
   has [direct comparison evidence](docs/GRAPH.md) for all reachable
   derivations of three Hello targets. A [test adapter](docs/REGISTRATION.md)
   registered those plans with Nix in disposable stores using authenticated
   source objects from the oracle. Next test independent materialization of
   sources and broaden the package corpus.

`builtins.toXML` is missing. NixOS systems that install GRUB need it.

## Reuse between evaluations

This is the main performance goal. A trace of a small NixOS server shows that
99.7 to 99.99% of the work is unchanged after five typical edits, and 95.6%
after disabling a service. `nixlean session` exploits this. The same edits
take 9 to 590 ms, where a new Nix process takes 2.2 s. [The design](docs/REUSE.md)
has the measurements, the costs, an algorithm and proofs of its correctness on a
model. The remaining steps are:

1. Prove that the implementation is an instance of the model. The model covers
   both phases and whole sessions. Next it needs values that create others and
   hand out former addresses again, where testing found another defect.
2. Lower the memory use. Free the values that no version needs any more, and
   drop the former records of values that ran again.
3. Run fewer values twice. The bottom-up phase can settle a child with its old
   work just before the parent gives it new work. A syntax error also parses all
   files again to find the first error.
4. Lower the cost of the first answer and of the index built after each one.
   Most of the index does not change between versions.
5. Repeat the traces and warnings of reused values.
6. Watch files instead of waiting for input.
7. Consider saving results on disk, for reuse across processes.

## Performance candidates

Unless an entry says otherwise, none of these has been implemented or
measured. Each needs a benchmark that shows the cost first, a comparison mode
and a preservation proof.

* **Integer names.** Attribute sets, frames and positions are balanced trees
  keyed by strings, so each lookup compares bytes at every level. The parser
  already numbers its names. Carrying those numbers into the runtime would
  replace string comparisons with integer ones. The sorted order seen by
  `attrNames` must still come from the spelling.
* **Compact attribute sets.** Small sets could be sorted arrays, which keep
  neighbouring fields on the same cache lines. Large sets with small updates
  need layers or a tree to avoid copying.
* **Resolved variables.** `Env.lookup` searches frame by frame for a name. A
  resolution pass can compute the frame depth and slot in advance, except for
  names supplied by `with`.
* **Fewer reference count writes.** Borrowed parameters and reuse of unique
  cells can remove updates on hot evaluator paths. Inspect the generated C
  and count retired instructions before and after. The most common monadic
  steps now have inlined versions, installed by `csimp` equations that prove
  them equal to the definitions. Forcing, lookup and application still
  allocate a result record for each step.
* **Profile-guided builds.** The full Hello derivation spends about a third of
  its issue slots waiting for instructions on an i3-9100T. A trial build that
  used Clang profiles of the language and synthetic cases took 4.7% fewer
  cycles there and 7.5% fewer on Hello metadata. Link-time optimization and
  `-O2` gave little. Any such build must stay optional and keep training inputs
  apart from the measured ones. On Apple silicon, profiles from Hello and small
  module sets together with link-time optimization saved 6.9% of the
  instructions, 5.5% of the cycles and 4% of the time of a NixOS system.
* **Memory from the kernel.** A demo NixOS system touches 1.5 GB, and the kernel
  spends about 2.7 of 19 seconds on an i3-9100T providing it. Reserving room for
  the whole heap array did not reduce this. The settings of mimalloc for huge
  pages had no effect where Linux gives them only on request (`madvise`).
  What remains is smaller cells and environments, or a request from native code.
* **Numbers instead of names.** Attribute sets are trees that compare strings.
  On the demo system, 110 million comparisons take 5.3% of the instructions and
  about 7% of the cycles. That is the most that interned names with an integer
  order could save, before the cost of interning and of sorting names for
  output. A trial comparison of eight bytes at a time was no faster. This does
  not justify new proofs about fields and frames, which use string keys.
  Walking and rebuilding the trees takes another 9% of the instructions.
  Building the set of a literal from a layout known to the parser would avoid
  part of both.
* **Shared parse results.** Parsing is a pure function of the source, its
  path and the home directory, apart from symbol order. Files are now
  [parsed ahead](docs/PARSE-AHEAD.md) on other cores. Next, prove that settling a
  tree equals parsing with the final table, and start the largest files sooner.
  A cache keyed by the content hash could also serve later processes. It needs
  the validity rules of the read-only cache model.

## Long-term acceptance gates

* Extend the pinned GNU Hello derivation checks to real module
  configurations and flakes. Record exact inputs and force
  the same output as the reference. Expand toward Home Manager and
  NixOS toplevels once the dependency graph matches.
* Preserve the independent interpreter as the observation oracle for
  compiler development. Require semantic proofs for new transformations
  and keep comparison modes available.
* Investigate persistent bytecode, cross-process result reuse and
  parallel evaluation only with explicit validity and effect-order
  invariants. Test an edited leaf alongside unrelated modules and
  invalidation across changes to the lock and evaluation settings.
* Keep the existing daemon, build sandbox, binary caches, substitution,
  garbage collection and activation infrastructure. Evaluating a
  configuration, registering a derivation, building it and activating it
  remain separate milestones.
