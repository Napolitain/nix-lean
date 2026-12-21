# Switches observations on Linux

CPU 2 · 7 measured rounds · Intel(R) Core(TM) i3-9100T CPU @ 3.10GHz · perf version 7.3.9 · nix (Nix) 2.35.6

Times are median whole-command milliseconds. IQR gives the middle half of wall times. Memory and both PMU groups come from separate invocations. Counts are user-mode only. A measured difference alone does not establish a cause. Scale 1 uses one discarded round.

| Input | Engine | Runs | Wall | IQR | p95 | CPU | MiB | M instructions | IPC | L1D MPKI | LLC MPKI |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| arithmetic | no-fold | 1000 | 149.011 | 143.659–173.032 | 249.219 | 135.356 | 18.65 | 1053.019 | 2.34 | 10.35 | 0.05 |
| arithmetic | vm | 1000 | 12.164 | 11.938–12.571 | 24.637 | 11.580 | 18.56 | 58.423 | 2.00 | 3.82 | 0.26 |
| dead-arms | no-opt | 1000 | 63.667 | 62.595–66.705 | 72.137 | 60.287 | 18.57 | 487.983 | 2.51 | 9.16 | 0.10 |
| dead-arms | no-prune | 1000 | 45.882 | 45.493–52.292 | 77.145 | 44.337 | 18.65 | 338.729 | 2.42 | 9.34 | 0.10 |
| dead-arms | vm | 1000 | 11.027 | 10.854–12.555 | 13.495 | 10.610 | 18.65 | 49.402 | 1.89 | 4.09 | 0.27 |
| functions | no-opt | 1000 | 176.683 | 172.398–195.521 | 236.313 | 169.056 | 18.65 | 987.891 | 1.75 | 10.56 | 0.09 |
| functions | vm | 1000 | 174.813 | 170.476–213.775 | 363.281 | 168.262 | 18.56 | 988.169 | 1.76 | 10.59 | 0.06 |
| literal | current | 20000 | 29.833 | 26.983–32.950 | 40.708 | 25.868 | 16.61 | 172.378 | 2.27 | 0.96 | 0.07 |
| literal | no-globals-cache | 20000 | 1044.520 | 1010.760–1082.376 | 1698.480 | 965.117 | 18.63 | 7663.579 | 2.35 | 3.72 | 0.04 |
| map-filter | current | 3 | 338.381 | 303.878–397.850 | 561.285 | 277.256 | 26.63 | 2022.040 | 2.20 | 2.50 | 0.13 |
| map-filter | no-shared-ops | 3 | 484.209 | 421.532–520.056 | 695.794 | 405.558 | 28.55 | 3268.083 | 2.41 | 2.20 | 0.10 |
| mapped | current | 3 | 70.673 | 65.544–109.831 | 158.093 | 64.455 | 22.68 | 393.271 | 1.88 | 6.52 | 0.25 |
| mapped | no-linear-fields | 3 | 71.415 | 70.292–88.851 | 107.182 | 68.628 | 22.76 | 420.044 | 1.92 | 6.45 | 0.25 |
| mapped-spine | current | 3 | 46.190 | 45.186–57.034 | 79.128 | 44.988 | 24.67 | 241.926 | 1.72 | 8.32 | 0.31 |
| mapped-spine | no-compact-fields | 3 | 48.955 | 46.325–51.931 | 97.122 | 43.677 | 22.67 | 238.604 | 1.71 | 7.98 | 0.22 |
| recursion | current | 3 | 80.643 | 77.050–98.336 | 154.854 | 75.275 | 18.55 | 498.320 | 2.07 | 4.89 | 0.10 |
| recursion | no-shared-ops | 3 | 126.755 | 122.998–133.671 | 178.196 | 110.154 | 18.55 | 851.383 | 2.33 | 5.86 | 0.07 |
| reused-keys | current | 2 | 252.752 | 244.784–418.927 | 527.794 | 243.175 | 28.77 | 1594.767 | 1.98 | 5.19 | 0.19 |
| reused-keys | no-compact-fields | 2 | 247.278 | 244.199–257.813 | 400.896 | 242.435 | 28.77 | 1581.332 | 1.95 | 5.93 | 0.18 |
| scalar-strings | no-fold | 1000 | 129.510 | 125.829–142.544 | 204.767 | 121.363 | 18.57 | 719.442 | 1.80 | 10.98 | 0.08 |
| scalar-strings | vm | 1000 | 144.357 | 122.320–219.974 | 263.967 | 116.192 | 18.65 | 672.301 | 1.81 | 10.27 | 0.07 |
| short-circuit | no-prune | 1000 | 93.644 | 86.760–99.487 | 101.957 | 85.629 | 20.67 | 687.455 | 2.48 | 14.10 | 0.05 |
| short-circuit | vm | 1000 | 16.887 | 15.662–18.689 | 27.385 | 14.919 | 20.59 | 80.590 | 2.06 | 3.67 | 0.25 |
| sparse-intersection | current | 3 | 174.813 | 165.299–196.712 | 225.648 | 156.632 | 26.56 | 903.594 | 1.74 | 7.38 | 0.32 |
| sparse-intersection | no-fast-intersect | 3 | 304.636 | 291.106–336.416 | 672.007 | 278.475 | 26.56 | 1744.901 | 1.89 | 8.31 | 0.52 |
| zipped | current | 3 | 126.089 | 118.773–144.217 | 219.799 | 99.974 | 24.76 | 615.493 | 1.91 | 6.76 | 0.22 |
| zipped | no-linear-fields | 3 | 115.032 | 111.172–118.750 | 145.651 | 103.184 | 24.77 | 647.616 | 1.91 | 6.71 | 0.19 |

## Hypotheses and counts

Predictions are recorded with the inputs. Some concern future changes. The metric columns show whole-command medians. A cost per operation would also include process startup, parsing and output. Units describe the source workload.

| Input | Units per run | Hypothesis | Event | Engine | Count |
|---|---|---|---|---|---:|
| arithmetic | 512 terms | VM constant folding should reduce executed instructions in repeated runs. | instructions | no-fold | 1,053,018,749 |
| arithmetic | 512 terms | VM constant folding should reduce executed instructions in repeated runs. | instructions | vm | 58,422,617 |
| dead-arms | 256 conditionals | Pruning constant branches should save VM dispatches with fixed inputs. | instructions | no-opt | 487,983,303 |
| dead-arms | 256 conditionals | Pruning constant branches should save VM dispatches with fixed inputs. | instructions | no-prune | 338,728,679 |
| dead-arms | 256 conditionals | Pruning constant branches should save VM dispatches with fixed inputs. | instructions | vm | 49,402,104 |
| functions | 256 calls | Lexical VM slots should reduce branching relative to interpreter name lookup. | branches | no-opt | 223,600,120 |
| functions | 256 calls | Lexical VM slots should reduce branching relative to interpreter name lookup. | branches | vm | 223,651,187 |
| literal | 1 process | Initializing globals once should save instructions across repeated runs. | instructions | current | 172,377,529 |
| literal | 1 process | Initializing globals once should save instructions across repeated runs. | instructions | no-globals-cache | 7,663,579,461 |
| map-filter | 16000 input items | Sharing interpreter dispatch should lower the cost of the chained callbacks. | instructions | current | 2,022,039,739 |
| map-filter | 16000 input items | Sharing interpreter dispatch should lower the cost of the chained callbacks. | instructions | no-shared-ops | 3,268,082,586 |
| mapped | 2048 fields | Building the index in order should save instructions over individual inserts. | instructions | current | 393,271,413 |
| mapped | 2048 fields | Building the index in order should save instructions over individual inserts. | instructions | no-linear-fields | 420,043,524 |
| mapped-spine | 2048 delayed fields | Compact key cells should reduce the working set when results stay suspended. | LLC-load-misses | current | 74,470 |
| mapped-spine | 2048 delayed fields | Compact key cells should reduce the working set when results stay suspended. | LLC-load-misses | no-compact-fields | 52,215 |
| recursion | 6176 calls including base cases | Sharing dispatch functions should save setup on each recursive descent. | instructions | current | 498,319,920 |
| recursion | 6176 calls including base cases | Sharing dispatch functions should save setup on each recursive descent. | instructions | no-shared-ops | 851,383,193 |
| reused-keys | 16384 mapped values | Sharing evaluated key payloads across eight maps should reduce last-level misses. | LLC-load-misses | current | 295,680 |
| reused-keys | 16384 mapped values | Sharing evaluated key payloads across eight maps should reduce last-level misses. | LLC-load-misses | no-compact-fields | 285,656 |
| scalar-strings | 256 comparisons | Folding closed strings should save repeated comparison work. | instructions | no-fold | 719,442,054 |
| scalar-strings | 256 comparisons | Folding closed strings should save repeated comparison work. | instructions | vm | 672,301,154 |
| short-circuit | 256 conditions | Pruning unreachable error paths should reduce VM branches. | branches | no-prune | 165,564,198 |
| short-circuit | 256 conditions | Pruning unreachable error paths should reduce VM branches. | branches | vm | 17,198,310 |
| sparse-intersection | 128 intersections | Probing only the three left keys should beat scanning 8192 right keys. | instructions | current | 903,594,485 |
| sparse-intersection | 128 intersections | Probing only the three left keys should beat scanning 8192 right keys. | instructions | no-fast-intersect | 1,744,901,282 |
| zipped | 2048 field pairs | Compact delayed two-argument calls should reduce misses per joined field. | L1-dcache-load-misses | current | 4,162,393 |
| zipped | 2048 field pairs | Compact delayed two-argument calls should reduce misses per joined field. | L1-dcache-load-misses | no-linear-fields | 4,343,095 |
