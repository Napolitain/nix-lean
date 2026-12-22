# Reusing work between evaluations

After a small edit, most of an evaluation repeats what the previous one did.
This page measures how much, states the algorithm that could exploit it and
says what is proved. **The evaluator does not use it yet.** The CLI still
evaluates everything from scratch.

## How much could be reused

The workload is the system derivation of a [small NixOS
server](../Benchmarks/reuse/server.nix) with SSH, nginx, one user and two
packages. An instrumented evaluator gave each lazy value a stable name, based
on the value that created it and the order of creation. It recorded a
fingerprint of the value's work, a fingerprint of its result, its cost in
evaluated expressions and calls, and every value it read. Each edit below
starts from the same file.

A value counts as reusable if its work and everything it directly read are
unchanged. The last column requires the same of everything it depends on,
directly or not.

| Edit | Values to rerun | Reusable work | Without early cutoff |
|---|---:|---:|---:|
| None | 0 | 100.00% | 100.00% |
| Change the host name | 190 | 99.99% | 62.76% |
| Add a package | 823 | 99.97% | 62.76% |
| Add a user to a group | 227 | 99.90% | 62.74% |
| Open a firewall port, on a new line | 2,777 | 99.70% | 62.72% |
| Add a comment line, moving every position | 81 | 99.74% | 62.72% |
| Disable nginx | 121,973 | 95.60% | 58.76% |

The baseline has 4,150,476 computed values and 15,534,068 reads. A rerun often
produces the same result. **Early cutoff** stops the change there, and most of
the potential depends on it: module options merge definitions from every
file, so almost any edit reaches far through the graph.

The same traces test the central assumption. If a value's work and reads are
unchanged, its result must be too. No comparison found an exception. A
violation would have revealed a dependency that the trace does not record.

These are upper bounds on saved work, not timings. They leave out the cost of
recording reads, comparing results and keeping the graph in memory. Fingerprints
are 64 bits wide and can collide. The fixture is one small system on macOS, and
the instrumented build was not used for any time measurement.

## Reproduce the measurement

The [patch](../Benchmarks/reuse/probe.patch) applies to commit `805dae9`. It
removes two proofs about shared dispatch that do not hold for the instrumented
`force`, so use a separate checkout and never ship that build.

```sh
git worktree add --detach .work/probe 805dae9
git -C .work/probe apply "$PWD/Benchmarks/reuse/probe.patch"
(cd .work/probe && lake build nixlean)
c++ -std=c++17 -O2 Benchmarks/reuse/diff.cpp -o .work/reuse-diff
cp Benchmarks/reuse/server.nix .work/server.nix
PROBE=.work/before.bin .work/probe/.lake/build/bin/nixlean eval --read-only \
  --nixpkgs-compat --source-view --root / --max-depth 2048 --max-cells 200000000 \
  --fuel 1000000000 --max-nar-bytes 268435456 --max-derivation-bytes 33554432 \
  --expr "(import $NIXLEAN_NIXPKGS/nixos/lib/eval-config.nix { system = null;
    modules = [ $PWD/.work/server.nix { nixpkgs.hostPlatform = \"x86_64-linux\"; } ];
  }).config.system.build.toplevel.drvPath"
```

Edit `.work/server.nix` in place, record `.work/after.bin` the same way and run
`.work/reuse-diff .work/before.bin .work/after.bin`. Keep the path, because it
is part of every position. A trace takes about 370 MB.

## The algorithm

The [definition](../NixLean/Semantics/Reuse.lean) works on any program whose
values are named by addresses. The work of an address is data that can be
compared. Running it reads other addresses one at a time, and each answer can
decide what is read next. Failures are ordinary answers.

To get the value of an address in a new version:

1. If it was already established in this version, return it.
2. If a saved result exists for the same work, demand its recorded reads in
   their original order. If every answer is unchanged, reuse the result.
3. Otherwise run the work, record its reads and save the new result.

Stopping at the first changed read matters. A later read may only have
happened because of the earlier answer. Demanding it could fail or never
finish in the new version.

A saved result must satisfy one condition: replaying its work against its
recorded answers gives its value. This is a fact about the entry alone, so
the version it came from does not matter and need not be kept.

## What is proved

The [proofs](../NixLean/Proofs/Reuse.lean) compare the algorithm with an
independent definition of evaluation from scratch.

* `reuse_correct`: after any change to the work of any addresses, an answer
  obtained with reuse is the only answer of a fresh evaluation. The resulting
  store can serve the next version.
* `reuse_complete`: if the fresh evaluation finishes, reuse finishes with the
  same answer, for every honest store and enough fuel.
* `reuse_hit`: a saved result whose work and reads still hold is returned
  without running anything.

The [audit](../Tests/ReuseAudit.lean) lists the axioms and runs four versions of
a small program in the kernel. They cover a change that stops spreading, a
read that is no longer demanded and one that is demanded for the first time.

The theorems are about this model. They do not yet say that the interpreter is
such a program. A connected implementation must also establish that:

* every observation is a recorded read, including files and directories
* addresses keep their names between versions, although running a value also
  creates new ones
* traces, warnings and resource limits behave as in a fresh evaluation, or
  force one

[Read-only cache validity](READ-CACHE.md) covers file observations for a smaller
language with a dependency list known in advance.
