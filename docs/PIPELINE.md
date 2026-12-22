# What each runtime change saved on Linux

Six consecutive source states, each a release build of the same program,
ran 14 whole commands on logical CPU 2 of a four-core Intel Core i3-9100T.
[Every configuration](../Benchmarks/results/linux-pipeline.md) ·
[Distributions](../Benchmarks/results/linux-pipeline.summary.csv) ·
[Raw observations](../Benchmarks/results/linux-pipeline.json.gz)

| Label | Commit | Change |
|---|---|---|
| corrected | `9eb02c6` | Starting point after the compatibility fixes |
| front | `11a6031` | Fused scanning and import symbols |
| calls | `69f523f` | Compact lazy applications and simple frames |
| state | `8efe051` | Fused machine state and diagnostic results |
| packed | `599e7db` | Job fields stored directly in heap cells |
| digest | `3d6b802` | Scalar working state in the digest provider |

## User-mode instructions

Median millions of retired instructions per command. The seven repetitions
of each configuration agree to within 0.04%.

| Program | corrected | front | calls | state | packed | digest | Total change |
|---|---:|---:|---:|---:|---:|---:|---:|
| Hello derivation | 16,568.3 | 15,205.8 | 15,042.3 | 14,518.5 | 14,467.8 | 10,295.2 | -37.9% |
| Hello metadata | 4,187.3 | 3,522.2 | 3,442.1 | 3,230.0 | 3,180.3 | 3,180.3 | -24.0% |
| Module evaluation | 588.8 | 487.9 | 468.8 | 405.5 | 405.0 | 405.0 | -31.2% |
| NixOS ID tables | 481.5 | 371.0 | 362.3 | 330.2 | 329.7 | 329.7 | -31.5% |
| Map and filter | 686.3 | 685.1 | 591.3 | 443.7 | 443.7 | 443.7 | -35.4% |
| Thunks | 449.9 | 449.8 | 410.2 | 309.8 | 309.0 | 309.0 | -31.3% |
| 10,000 closures | 327.0 | 326.9 | 286.6 | 214.5 | 214.5 | 214.5 | -34.4% |
| Long digest | 202.0 | 201.8 | 201.3 | 200.2 | 200.2 | 96.0 | -52.5% |
| Parse a list | 108.4 | 77.4 | 77.4 | 77.2 | 77.1 | 77.1 | -28.8% |
| Zipped fields | 213.8 | 213.5 | 199.1 | 158.7 | 158.6 | 158.6 | -25.8% |
| Mapped fields | 139.0 | 138.8 | 131.6 | 103.6 | 103.4 | 103.4 | -25.6% |
| Curried calls | 51.0 | 50.9 | 46.4 | 37.4 | 37.5 | 37.5 | -26.5% |
| Lazy spine | 18.3 | 18.2 | 12.0 | 12.0 | 11.6 | 11.6 | -36.6% |
| Literal | 9.7 | 9.6 | 9.6 | 9.6 | 9.6 | 9.6 | -0.1% |

**The full Hello derivation retires 38% fewer instructions.** The digest
change accounts for most of that, removing 4.17 of the 6.27 billion saved.
The scanner removed 1.36 billion, and the state and call changes 0.69
billion together. Peak memory for that command fell from 138 to 127 MiB.

**Interpreter-bound programs gain from the state change.** It removes a
quarter of the instructions in the closure, map/filter and thunk tests.
Compact calls remove a further 9 to 14% there. The digest change leaves these
programs unchanged, as expected.

**Packed cells had little effect.** They saved 1.5% on Hello's metadata and
0.3% on its derivation. The other programs moved by at most 0.3%, apart
from the small lazy-spine case at 3.2%.

**The scanner matters most where files are imported.** It removes 16 to 23%
of the instructions from Hello's metadata, module evaluation and the NixOS
ID tables, and 28.5% from parsing a list.

**Cache misses barely moved.** On the full derivation, last-level load misses
per thousand instructions rose from 0.65 to 0.99 as the instruction count
fell, which leaves about 10 to 11 million misses before and after.
Instructions per cycle fell from 1.94 to 1.77. Memory behavior is therefore
a larger share of what remains.

## Limits

* The host was busy. Logical CPU 2 was 67% busy before the run and the other
  three stayed above 90% during it. Wall times have long tails, so
  the tables report them but this page draws no conclusion from small
  differences in elapsed time.
* Upstream Nix ran only as an untimed answer check. These results say nothing
  about the remaining gap to Nix.
* Every build produced the expected answers. The six binaries have no
  separate graph and registration inventories. The
  [provenance check](GRAPH-PROVENANCE.md) covers an earlier build.
* Steps are cumulative and were measured in one order. A change could
  save a different amount in isolation.
* Later commits, including the position cursor and string folding, are
  not measured here.

## Reproduce the check

```sh
python3 scripts/stage_test.py -v
python3 scripts/stage_report.py --prefix Benchmarks/results/linux-pipeline --check \
  --revision corrected 9eb02c6 --revision front 11a6031 --revision calls 69f523f \
  --revision state 8efe051 --revision packed 599e7db --revision digest 3d6b802
```

The checker replays the randomized order, validates every counter group
and matches each build to the source digest of its commit.
