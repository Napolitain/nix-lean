# First lazy interpreter checkpoint

This is a historical baseline before the VM. For the original implementation
use [the checkpoint revision](https://github.com/Napolitain/nix-lean/tree/41510b0a0b8e017b337b4b4ba029b18ab06b2195).
Run from the root of that checkout.

```sh
nix develop
lake build checkpoint
for i in 1 2 3 4 5 6 7 8 9; do .lake/build/bin/checkpoint 200; done
```

[Raw CSV](results/checkpoint-initial.csv) records the mean time per evaluation
within each 200-iteration batch. Medians across nine processes were 38.246 μs
for a dormant throw, 39.840 μs for a curried closure, 40.572 μs for a shared
argument, 42.608 μs for function identity and 388.401 μs for a recursive sum
through 100. All outputs were checked each iteration. The last case recorded
1,109 expression visits, 101 forces of suspended cells, 301 reads of already
evaluated cells, 101 applications and 218 heap cells. Ready reads include
constants. They are not a cache hit rate.

Native release Lake build, no extra compiler flags, Lean 4.35.0, Apple M4
arm64, 16 GiB RAM, macOS 27.3. Normal interactive load, no cache flushing or
CPU isolation. The timer includes fresh globals, heap, interpreter, JSON output
and result checking. It excludes process launch, parsing and validation. Blank
work already pays for 116 global entries, making global setup a profiling
candidate. No claim is made about other evaluators. Missing primitives in this
early snapshot still raise unsupported errors.
