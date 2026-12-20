# NixLean proof of concept

**Lean 4 can run meaningful Nix programs and check a compiler for a
restricted language. The reference interpreter is still expensive on
package workloads.** On this Apple M4, reading GNU Hello metadata took
3.7 to 4.5 times as long as upstream Nix and about twice its peak resident
memory. The verified VM handles a smaller language and cannot run those
packages yet.

[Try the executable](README.md) · [Compatibility](COMPATIBILITY.md) ·
[Proof scope](VERIFICATION.md) · [Reproduce the measurements](BENCHMARKS.md)

## What ran

The native parser, interpreter, bytecode compiler, VM and specifications
are written in Lean 4.35.0. The CLI can evaluate local expressions with
lazy functions, recursive bindings, imports and attribute sets without a
daemon. The [builtin inventory](builtins.json) covers all 116 names in
the pinned pure profile. It lists 62 implemented, 30 limited and 24
unavailable entries.

The [comparison run](docs/results/comparison.json) and
[timed run](Benchmarks/results/final.json) used the same executable,
identified by its SHA-256 digest. [Rebuild both measured programs](BENCHMARKS.md#rebuild-the-measured-executables)
on Apple silicon. The measured source is
[44de676](https://github.com/Napolitain/nix-lean/tree/44de6762bfc5b0fa0f98083a674c9f51a7d0c7f6).
The oracle was Nix 2.35.6. Lix 2.95.4 and the pinned Snix build provided
independent comparisons.

* The interpreter matched all 703 fixed cases and 1,024 generated cases
  at seed 42. The 1,727 results included 402 expected errors. The VM
  matched all 608 eligible cases with each of four optimizer settings.
* Two additional suites matched 274 observations of sharing and demand
  and 182 observations of read-only string contexts. Tests compare
  traces, failures and contextual uses of values as well as JSON.
* In the [separate sweep](docs/results/upstream.json) of 840 external
  fixtures, 377 values, 231 errors and 79 parse decisions agreed. One
  file differed because it read outside the default root. Another 45
  observations were unsupported, 44 lacked a usable reference and 63
  were skipped. These results rule out a claim of full compatibility.
* The parser accepted 45,955 of 45,956 Nix files in the locked nixpkgs
  tree. The remaining file used a home-relative path. This sweep does
  not evaluate the files.

## What Lean checked

[Compiler preservation](VERIFICATION.md#what-the-central-theorem-says)
relates an independent specification of surface expressions to compiled
execution in both directions. It covers every accepted scalar expression
and both switches for constant folding and branch elimination. The
specification models lexical application, simultaneous bindings, demand
and errors. Lowering rejects cyclic groups. The [direct interpreter
proofs](docs/INTERPRETER-PROOF.md) cover a smaller certified domain.

Additional results cover [static attribute paths](docs/SELECTION.md),
[sharing an argument](docs/LEXICAL.md), [canonical decimal products](docs/ROUNDTRIP.md)
and [cache validity](docs/CACHE.md). The [lazy calculus](SEMANTICS.md)
has a divergence example and a proof that a started cell cannot start
a second time. Extending that result to the complete interpreter is
[open](https://github.com/Napolitain/nix-lean/issues/11).

The audit checked 199 dependency reports in 11 files. This is a count
of checks, including witnesses and lemmas. The allowed axioms are
`propext`, `Quot.sound` and `Classical.choice`. The [trust
contract](TRUSTED_COMPUTING_BASE.md) includes the Lean compiler and
runtime, machine arithmetic and filesystem assumptions. No proof
identifies the whole implementation with upstream Nix.

## Where the time goes

The table gives median **whole-process wall time in milliseconds** over
nine shuffled rounds. All four programs forced equivalent answers.
Intervals are the 25th and 75th percentiles. The [complete tables](Benchmarks/results/observations.md)
also give CPU time and peak resident memory for all 25 workloads. No OS
cache flush, processor isolation or startup subtraction was applied.

| Workload | Nix | Lix | Snix | NixLean interpreter |
|---|---:|---:|---:|---:|
| 256 generated modules | 44.61 (44.39–44.76) | 42.22 (42.07–42.28) | 33.17 (32.83–34.09) | 60.81 (60.45–61.68) |
| NixOS user and group IDs | 44.57 (44.06–44.94) | 42.40 (42.14–42.82) | 23.86 (23.61–24.43) | 51.61 (51.38–51.82) |
| Hello for x86_64-linux | 103.64 (102.98–104.15) | 111.57 (109.47–115.06) | 179.61 (177.92–179.98) | 387.43 (385.59–388.82) |
| Hello for aarch64-darwin | 134.27 (133.83–134.76) | 141.18 (137.83–144.74) | 266.96 (265.62–267.94) | 599.18 (597.02–601.54) |

The [NixOS module](Benchmarks/nixos-ids.nix) produced 194 UID and 212
GID entries. Both [Hello cases](Benchmarks/hello.nix) imported the same
locked package source directly and observed nine fields of GNU Hello
2.12.3. The system names describe the package targets. All processes ran
on the same arm64 Mac.

The interpreter reached 599,501 logical cells and forced 39,849
suspensions for the Linux target. For Darwin the counts were 762,105
and 52,360. Logical cells also include ready values and reserved slots.
Peak RSS was 137.41 and 181.30 MiB, respectively, compared with Nix at
66.75 and 89.34 MiB. These observations motivate measuring which values
survive long enough to increase peak memory. They do not measure allocator
calls or establish the cause of the gap.

### Small programs and startup

Running `--version` took a median 20.79 ms for NixLean, 40.22 ms for
Nix, 38.40 ms for Lix and 6.27 ms for Snix. These costs can dominate
small examples. The interpreter beat Nix on whole-process time for a
literal, but at 10,000 closures the medians were 45.05 ms and 41.34 ms
respectively. Repeating the closure workload in one NixLean process
took 6.02, 11.93 and 23.78 ms per evaluation at 2,500, 5,000 and 10,000
closures.

On 256 immediate function calls, reusing compiled bytecode reduced the
median per evaluation from 450 µs for the interpreter to 41 µs for the
VM. Running the VM without optimizer passes also took 41 µs. A separate
first-run measurement put parsing at about 2.51 ms and VM compilation at
126 µs. The full command took 24.07 ms with the interpreter and 23.94 ms
with the VM, with overlapping interquartile ranges. The VM benefit is
clearest when running the same program many times.

### Changes measured against their own fallback paths

* Rebuilding the immutable global frame increased the literal batch median
  from 0.49 µs to 17.16 µs per evaluation. The [first checkpoint](Benchmarks/Checkpoint.md)
  had identified global setup as a candidate before VM development.
* Profiling suggested that `intersectAttrs` repeatedly scanned large
  package sets. A [proved change](NixLean/Proofs/Intersection.lean)
  preserves field values and source positions while taking the smaller
  set into account. Compared with `--no-fast-intersect` the median
  repeated Hello time fell from 416 to 365 ms for Linux and from 791
  to 570 ms for Darwin. The synthetic sparse case fell from 36 to 22 ms.
* With the [scalar cache](docs/INCREMENTAL-BENCH.md) already populated,
  a one-input edit invalidating 25% of 1,024 queries took 169 µs to
  refresh versus 221 µs fresh. An edit invalidating all of them took
  568 µs versus 218 µs fresh. Persistent caching remains a research
  problem.

## Where evaluation stops

The ordinary nixpkgs entry requests `builtins.nixVersion`. The direct
entry postpones the next boundary until `builtins.derivationStrict`
is demanded. [Both failures are reproducible](docs/STORE.md). No
derivation path was fabricated, no derivation graph was registered
and no NixOS system was built or activated. The [next experiments](ROADMAP.md)
separate capability reporting, strict derivation inputs, heap retention
and invalidation so each can be tested independently.
