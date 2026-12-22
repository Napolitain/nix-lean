# Reusing work between evaluations

After a small edit, most of an evaluation repeats what the previous one did.
`nixlean session` keeps the evaluator running and reruns only what an edit
affects. This page shows how to use it, how it works and what is proved.
**The implementation is tested against fresh evaluations, not proved.** The
proofs cover both phases of the algorithm on a model.

## Use a session

```sh
nixlean session --stats --file examples/answer.nix
```

The command prints the answer, then waits. Edit any file and send an empty line
to get the answer for the current files. End the input to stop. An error is
an answer too, so a mistake does not lose the saved work. All evaluation flags
of `eval` apply, except `--repeat`.

With `--stats`, each answer is followed by a JSON record on standard error.
`reran` counts the values that ran, `verified` those that were only checked, and
`full` gives the reason if everything was evaluated again.

Some behaviour differs from a new process:

* Traces and warnings appear when a value runs. A reused value does not repeat
  them, and a value that is no longer needed may still run and print.
* Limits count the work actually done. An edit can succeed in a session although
  a new process would reach a limit.
* `--impure` observations of the clock and environment are not repeated.
* Files in `/nix/store` are assumed never to change.
* Do not edit files while an answer is being computed.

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

## The implementation

The [engine](../NixLean/Eval/Reuse.lean) replaces only `force`, the step that
computes a lazy value. All other evaluation code is shared with `eval`. It
records the reads, the children and the work of every value.

* **Stable names.** A value that runs again hands out the addresses of its
  former children in order. A child with equal work keeps its saved result.
* **Early cutoff.** A result equal to the former one counts as unchanged.
* **Bottom-up first.** Changed values are settled in the order of the previous
  answer, reads before readers. Values whose reads did not change are never
  visited. This work has a step budget, because it can reach values that the new
  version no longer needs and that need not terminate.
* **Looking ahead.** A value that runs again can read one whose turn has not
  come. The engine follows the recorded reads below that value, down to settled
  ones. If none of them is waiting, the answer is still valid. Otherwise only
  the values in between are checked at once. A second budget limits these
  walks. When it runs out, the top-down phase takes over.
* **Top-down after that.** The outer expression runs again and checks whatever
  is still in doubt, as in the algorithm below.
* **Files.** Each value owns its observations of files outside the store. They
  are repeated before the next version and compared exactly.

* **Broken files.** A changed file with a syntax error or an undefined name
  gets a short evaluation from scratch, which finds the error. The previous
  version stays as it was. Undoing the mistake then runs nothing again.

If an address changes after the same version has already used it, the values
that rest on it and ran since are checked again. Infinite recursion, limits and
overridden bindings of a recursive set lead to a full evaluation.

[Random programs](../Tests/Incremental.py) compare every answer of a session with
a new process, including the text of errors. They edit expressions, imported
files, directories, source trees and file modes, and break files on purpose.

```sh
python3 Tests/Incremental.py --cases 1000 --seed 40000
```

The last run before publication compared 9,152 incremental answers from 1,000
programs without a difference. Earlier runs found several real defects, each
fixed since. Testing cannot exclude more.

## Time after an edit

The table uses the server and the edits from above on an Apple silicon Mac,
three rounds each. Every answer had to equal the one from Nix 2.35.6. The time
runs from the request to the answer.

| Edit | Median | Slowest | Values run |
|---|---:|---:|---:|
| Change the host name | 13 ms | 17 ms | 189 |
| Add a package | 13 ms | 13 ms | 849 |
| Add a user to a group | 9 ms | 10 ms | 220 |
| Open a firewall port, on a new line | 36 ms | 41 ms | 2,863 |
| Add a comment line, moving every position | 34 ms | 34 ms | 81 |
| Disable nginx | 586 ms | 587 ms | 65,905 |

A new Nix process took 2.2 s (median of seven). This compares a warm session
with a cold process, because Nix has no comparable mode for this expression.
Other programs were running, so compare the times with each other and not with
those of another run.

A session has costs:

* The first answer took 13.6 s. In a quieter run it took 10.7 s, and `nixlean
  eval` took 7.7 to 8.1 s.
* After each answer it spends about 0.5 s on an index for the next one. An edit
  that arrives during that time waits.
* It needs 2.0 GB. `nixlean eval` needs 1.5 GB and Nix 0.6 GB. Values that are
  no longer needed are not freed, and the records of values that ran again only
  grow.

```sh
python3 Benchmarks/reuse/session.py --nixpkgs "$NIXLEAN_NIXPKGS"
```

These are single runs on one machine and one small system. Other edits can
reach further.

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

The [bottom-up phase](../NixLean/Semantics/Sweep.lean) has its own model. It
visits addresses in a given order and settles a value only from settled values
that come earlier. If that fails or takes too many steps, the value and its
readers stay in doubt. The [proofs](../NixLean/Proofs/Sweep.lean) cover a whole
session:

* `session_correct`: change any work, run any part of the bottom-up phase, then
  demand the outer value. The answer is the only answer of a fresh evaluation,
  and the store is ready for the next edit. The phase may stop anywhere, give
  up on any address and run work that the new version does not need.
* `session_complete`: if the fresh evaluation finishes, the session answers.
* `Sweep.Sound.ahead`: a result above values that still wait is right if a
  search below it, down to settled results, meets nothing in doubt. This is the
  condition for looking ahead.
* `order_exists`: every finished version has an order with reads before
  readers, so the assumption about the order can always be met.

The order is essential. In a cycle, all saved results can agree with their
recorded reads although no value exists. The [audit](../Tests/SweepAudit.lean)
contains such a cycle, and a list that gets shorter. Both were defects that
testing found in the engine.

The theorems are about these models. They do not say that the interpreter is
such a program. A connected proof must also establish that:

* every observation is a recorded read, including files and directories
* addresses keep their names between versions, although running a value also
  creates new ones and can give a former address new work halfway through
* the index, the queue and the clock of the engine find every reader that the
  model puts in doubt
* a value that ran may have read a later one, after looking ahead. In the model
  a value only reads earlier ones when it is settled
* traces, warnings and resource limits behave as in a fresh evaluation, or
  force one

[Read-only cache validity](READ-CACHE.md) covers file observations for a smaller
language with a dependency list known in advance.
