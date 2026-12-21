# Interpreter dispatch and mapped fields

Measured on an Apple M4 with 10 logical CPUs and 16 GiB RAM. Each row summarizes 9 shuffled rounds after one complete warm-up round. Times are milliseconds. All comparisons check the complete typed answer. Negative changes mean a reduction.

## Fresh processes

Median wall time includes launch, parsing, evaluation, serialization and shutdown. The previous and current builds show the middle 50% in parentheses. The last column compares current NixLean with upstream. Ratios above one are slower.

| Workload | Nix | Lix | Snix | Previous | Current | Change | Current / Nix |
|---|---:|---:|---:|---:|---:|---:|---:|
| literal | 41.23 | 39.60 | 8.36 | 21.92 (21.81–22.06) | 21.86 (21.47–22.53) | -0.3% | 0.53× |
| functions | 41.77 | 40.54 | 10.17 | 25.07 (24.91–25.24) | 24.85 (24.57–24.97) | -0.9% | 0.59× |
| closures-10000 | 42.03 | 40.38 | 23.31 | 45.85 (45.77–46.25) | 36.66 (36.40–36.83) | -20.1% | 0.87× |
| map-filter | 43.60 | 41.67 | 36.96 | 72.88 (72.64–73.03) | 54.34 (52.96–54.57) | -25.4% | 1.25× |
| thunks | 41.78 | 40.64 | 23.70 | 54.02 (53.61–56.04) | 43.85 (43.07–44.45) | -18.8% | 1.05× |
| lib-modules | 45.22 | 43.34 | 33.23 | 62.06 (61.71–62.48) | 54.35 (54.08–55.25) | -12.4% | 1.20× |
| nixos-ids | 45.65 | 44.93 | 24.13 | 52.56 (52.50–52.86) | 48.68 (48.45–48.86) | -7.4% | 1.07× |
| hello-x86_64-linux | 104.40 | 112.40 | 186.44 | 392.18 (390.56–402.60) | 329.29 (328.10–330.33) | -16.0% | 3.15× |
| hello-aarch64-darwin | 138.83 | 141.87 | 275.46 | 608.91 (603.21–626.09) | 530.48 (524.10–534.85) | -12.9% | 3.82× |
| mapped | 41.71 | 40.48 | 13.90 | 32.29 (31.99–32.56) | 28.92 (28.72–29.08) | -10.4% | 0.69× |
| zipped | 42.37 | 41.32 | 15.76 | 37.55 (37.46–37.76) | 32.25 (31.75–32.50) | -14.1% | 0.76× |

## Process memory and CPU

Peak RSS is measured per child in MiB. CPU is user plus system time.

| Workload | Nix RSS | Previous RSS | Current RSS | Change | Nix CPU | Previous CPU | Current CPU |
|---|---:|---:|---:|---:|---:|---:|---:|
| literal | 26.28 | 37.28 | 37.11 | -0.5% | 38.63 | 19.88 | 19.89 |
| functions | 26.56 | 38.20 | 38.00 | -0.5% | 38.93 | 23.02 | 22.92 |
| closures-10000 | 27.55 | 41.05 | 40.89 | -0.4% | 39.23 | 43.82 | 34.69 |
| map-filter | 28.98 | 41.61 | 41.61 | +0.0% | 40.71 | 70.73 | 52.58 |
| thunks | 28.03 | 42.89 | 42.72 | -0.4% | 39.14 | 51.83 | 41.91 |
| lib-modules | 28.58 | 42.38 | 42.31 | -0.1% | 42.47 | 60.01 | 52.29 |
| nixos-ids | 28.42 | 41.70 | 41.53 | -0.4% | 42.73 | 50.57 | 46.78 |
| hello-x86_64-linux | 66.73 | 137.44 | 120.27 | -12.5% | 101.61 | 389.28 | 326.76 |
| hello-aarch64-darwin | 89.48 | 181.34 | 159.27 | -12.2% | 134.67 | 604.69 | 527.46 |
| mapped | 27.11 | 39.45 | 39.30 | -0.4% | 38.95 | 30.16 | 26.99 |
| zipped | 27.38 | 39.58 | 39.70 | +0.3% | 39.69 | 35.49 | 30.29 |

## Repeated evaluation

Median microseconds per evaluation from internal timers. Each process parses and checks its input once. Each evaluation gets a fresh heap and forces the same result. Imports are read and parsed again. Disabled switches off all three changes. Other columns disable a single change in the current build.

| Workload | Previous | Disabled | No shared dispatch | No compact fields | No linear index | Current | Change vs previous |
|---|---:|---:|---:|---:|---:|---:|---:|
| literal | 0.496 | 0.571 | 0.567 | 0.605 | 0.611 | 0.603 | +21.7% |
| functions | 449.189 | 460.608 | 458.961 | 252.145 | 260.108 | 252.694 | -43.7% |
| closures-10000 | 24073.639 | 24160.083 | 24543.736 | 14998.458 | 14616.389 | 14859.667 | -38.3% |
| map-filter | 50563.472 | 50484.236 | 51991.597 | 31428.472 | 32802.278 | 31494.181 | -37.7% |
| thunks | 32069.736 | 32563.097 | 32510.042 | 21658.306 | 21660.694 | 21280.347 | -33.6% |
| lib-modules | 40057.597 | 40044.278 | 39794.875 | 31856.597 | 31768.486 | 31946.320 | -20.2% |
| nixos-ids | 30860.458 | 30728.639 | 30405.542 | 26427.889 | 26456.250 | 26150.722 | -15.3% |
| hello-x86_64-linux | 366999.688 | 375828.438 | 322921.459 | 311263.188 | 354531.521 | 305979.500 | -16.6% |
| hello-aarch64-darwin | 578287.688 | 589490.083 | 538024.917 | 500781.479 | 559192.312 | 501555.958 | -13.3% |
| mapped | 10049.930 | 10273.986 | 10120.181 | 6406.431 | 6863.931 | 6501.722 | -35.3% |
| zipped | 15421.264 | 15761.236 | 15443.736 | 9930.611 | 10624.778 | 10299.694 | -33.2% |

## Demand and retention

Every interpreter batch agreed on seven demand counters, including error-free reads and heap size. The census is a separate pure-globals observation of the same serialized answer. It counts references, including repeated references to shared objects. Bytes cover the main source plus successful text reads. They do not measure retained string allocation.

| Case | Timed cells | Forced | Applications | Imports | Hits | Pure cells | Captures | Frame references | Source bytes | Packed calls | Interned keys |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| nixos-ids | 10,538 | 5,440 | 10,649 | 9 | 0 | 10,536 | 2,274 | 15,771 | 375,605 | 15 | 248 |
| hello-x86_64-linux | 599,501 | 39,849 | 44,038 | 103 | 93 | 599,499 | 81,718 | 458,054 | 1,799,607 | 206,863 | 26,556 |
| hello-aarch64-darwin | 762,105 | 52,360 | 60,702 | 155 | 355 | 762,103 | 132,474 | 684,422 | 3,105,941 | 248,328 | 38,517 |

## Stack samples

Separate two-second macOS sample runs with a requested 2 ms interval. Each column gives the percentage of worker-thread stacks containing at least one matching symbol. Categories overlap. Forcing includes nested parsing and map operations. Inlining and stack truncation can hide frames. These are sampling observations, not CPU counter readings.

| Case | Build | Samples | Parser | Maps | RC | Force | Allocator | Filesystem |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| nixos-ids | previous | 578 | 53.1% | 5.7% | 22.8% | 97.2% | 25.4% | 0.7% |
| nixos-ids | current | 584 | 63.9% | 3.9% | 12.2% | 98.3% | 16.3% | 0.7% |
| hello-x86_64-linux | previous | 747 | 27.8% | 26.9% | 18.1% | 94.8% | 16.5% | 13.8% |
| hello-x86_64-linux | current | 748 | 32.6% | 24.6% | 14.3% | 95.2% | 18.2% | 17.5% |
| hello-aarch64-darwin | previous | 752 | 37.4% | 27.7% | 18.2% | 93.5% | 18.8% | 9.7% |
| hello-aarch64-darwin | current | 749 | 42.1% | 29.4% | 13.2% | 96.0% | 19.8% | 11.9% |

## Reproduction

The Hello programs demand nine metadata fields using the direct package entry. They do not demand a derivation. The IDs workload serializes 406 definitions. Mapped and zipped sum every result over 2,048 fields. See the [programs](../scripts/field_measure.py), [benchmark protocol](../BENCHMARKS.md) and [optimization proofs](FIELD-INDEX.md).

| Release | Commit | Build wall time (s) | Binary (MiB) | Version command (ms) |
|---|---|---:|---:|---:|
| previous | [1f2d49653](https://github.com/Napolitain/nix-lean/commit/1f2d4965389c57f93d362dc8ab9cace17c32561d) | 12.47 | 100.01 | 22.02 |
| current | [b4f00edc6](https://github.com/Napolitain/nix-lean/commit/b4f00edc6479aec804cf44726b8638c409bf2f5e) | 9.41 | 100.05 | 21.88 |

Build costs are individual clean Lake builds in order. The OS caches were warm. The runner makes no placement requests, does not flush caches and disables the Nix and Lix evaluation caches. Each version command is timed separately. The VM is measured only on the two accepted scalar cases. For all phases, CPU times, peak RSS, stage timings, ranges, quartiles and interpolated 95th percentiles see the [CSV summary](../Benchmarks/results/fields.summary.csv). With nine trials the upper tail is only descriptive.

Prepare the pinned [Snix checkout and release binary](DIFFERENTIAL.md), fetch both Git revisions and run from the project root.

~~~sh
nix develop --command python3 scripts/field_measure.py
nix develop --command python3 scripts/field_report.py --input .work/benchmarks/fields
nix develop --command python3 scripts/field_report.py --check
~~~

The first two commands create a local data set. The last verifies the [published rows](../Benchmarks/results/fields.csv), [metadata](../Benchmarks/results/fields.json) and tables. Full source and binary digests, compiler flags, platform, CPU cache geometry and the two heap inventories are in the metadata.
