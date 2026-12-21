# Linux counter tables

Times are medians from fresh, uninstrumented processes. Times include command startup. The two PMU groups use separate processes. Counts are user-mode only. MPKI divides median cache misses by median instructions in thousands. The [full distributions](linux.summary.csv) include the 25th, 75th and 95th percentiles. Raw wait4 RSS is excluded because the original run had a launcher memory floor.

| Workload | Engine | Wall ms | CPU ms | M cycles | M instructions | IPC | Branch miss % | L1D MPKI | LLC MPKI |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| literal | previous | 49.19 | 48.61 | 135.11 | 194.92 | 1.44 | 2.54 | 12.22 | 0.27 |
| literal | current | 51.20 | 50.38 | 136.34 | 194.92 | 1.43 | 2.53 | 12.25 | 0.33 |
| literal | nix | 26.73 | 26.11 | 52.79 | 68.48 | 1.30 | 2.37 | 49.28 | 0.72 |
| literal | lix | 24.40 | 23.84 | 49.35 | 70.52 | 1.43 | 2.20 | 35.32 | 0.66 |
| closures-10000 | previous | 109.27 | 108.53 | 341.34 | 710.72 | 2.08 | 0.92 | 5.04 | 0.16 |
| closures-10000 | current | 91.95 | 91.25 | 273.75 | 508.72 | 1.86 | 1.22 | 6.51 | 0.19 |
| closures-10000 | nix | 29.92 | 29.28 | 59.12 | 86.39 | 1.46 | 1.89 | 39.88 | 0.49 |
| closures-10000 | lix | 26.77 | 26.26 | 55.90 | 86.53 | 1.55 | 1.89 | 29.21 | 0.54 |
| mapped | previous | 78.36 | 77.39 | 228.82 | 402.72 | 1.76 | 1.48 | 8.09 | 0.17 |
| mapped | current | 72.03 | 71.21 | 201.40 | 323.39 | 1.61 | 1.76 | 9.32 | 0.27 |
| mapped | nix | 29.58 | 28.96 | 58.91 | 81.05 | 1.38 | 2.07 | 43.08 | 0.61 |
| mapped | lix | 26.38 | 25.74 | 55.02 | 84.94 | 1.54 | 1.96 | 30.90 | 0.52 |
| zipped | previous | 94.39 | 93.42 | 280.01 | 516.44 | 1.84 | 1.24 | 7.46 | 0.17 |
| zipped | current | 81.97 | 81.22 | 234.16 | 397.55 | 1.70 | 1.52 | 9.05 | 0.22 |
| zipped | nix | 29.55 | 28.86 | 61.26 | 86.98 | 1.42 | 2.12 | 40.37 | 0.63 |
| zipped | lix | 27.82 | 27.00 | 58.68 | 90.62 | 1.54 | 1.88 | 29.45 | 0.43 |
| lib-modules | previous | 161.43 | 157.26 | 485.97 | 933.76 | 1.92 | 1.00 | 8.50 | 0.19 |
| lib-modules | current | 141.69 | 140.71 | 435.53 | 772.09 | 1.77 | 1.16 | 8.28 | 0.23 |
| lib-modules | nix | 36.22 | 35.64 | 81.37 | 120.06 | 1.48 | 2.22 | 31.92 | 0.61 |
| lib-modules | lix | 32.87 | 32.35 | 78.17 | 121.54 | 1.55 | 2.07 | 22.86 | 0.38 |
| nixos-ids | previous | 130.91 | 129.66 | 398.52 | 753.38 | 1.89 | 1.16 | 8.40 | 0.22 |
| nixos-ids | current | 117.64 | 116.57 | 370.37 | 667.22 | 1.80 | 1.29 | 7.85 | 0.23 |
| nixos-ids | nix | 36.31 | 35.68 | 78.22 | 115.31 | 1.47 | 2.35 | 32.83 | 0.58 |
| nixos-ids | lix | 34.41 | 33.80 | 76.75 | 117.79 | 1.53 | 2.19 | 23.44 | 0.42 |
| hello-x86_64-linux | previous | 976.54 | 965.87 | 2963.43 | 5766.87 | 1.95 | 1.06 | 6.34 | 0.69 |
| hello-x86_64-linux | current | 815.03 | 810.75 | 2567.35 | 4361.61 | 1.70 | 1.30 | 7.07 | 0.92 |
| hello-x86_64-linux | nix | 164.59 | 160.32 | 392.15 | 594.58 | 1.52 | 1.93 | 12.87 | 0.41 |
| hello-x86_64-linux | lix | 170.46 | 168.93 | 394.95 | 530.30 | 1.34 | 2.16 | 12.72 | 0.86 |
| hello-aarch64-darwin | previous | 1512.31 | 1499.93 | 4862.10 | 9168.79 | 1.89 | 1.17 | 6.34 | 0.87 |
| hello-aarch64-darwin | current | 1373.40 | 1366.00 | 4311.45 | 7389.51 | 1.71 | 1.38 | 6.85 | 1.00 |
| hello-aarch64-darwin | nix | 235.73 | 229.09 | 565.51 | 905.60 | 1.60 | 1.76 | 11.87 | 0.45 |
| hello-aarch64-darwin | lix | 253.24 | 250.77 | 611.00 | 821.99 | 1.35 | 1.94 | 11.10 | 0.96 |

## Exclusive cycle samples

Shares of all samples across the three profiles of the current build, in percent. Each symbol is classified once. Inlining and stripped symbols can change the category. A sample inside the allocator gives no information about its caller.

| Category | literal | closures-10000 | nixos-ids | hello-x86_64-linux | hello-aarch64-darwin |
|---|---:|---:|---:|---:|---:|
| referenceCounting | 31.98 | 28.28 | 18.31 | 14.90 | 14.81 |
| allocation | 15.88 | 22.58 | 20.27 | 18.25 | 18.20 |
| array | 0.26 | 0.22 | 0.14 | 0.36 | 0.29 |
| maps | 7.31 | 3.73 | 5.22 | 17.22 | 16.82 |
| strings | 1.34 | 0.99 | 4.93 | 9.31 | 9.37 |
| apply | 12.60 | 10.43 | 8.06 | 3.81 | 4.06 |
| lexer | 0.00 | 0.02 | 12.89 | 10.54 | 11.49 |
| parser | 0.07 | 0.04 | 4.66 | 4.57 | 5.12 |
| evaluator | 0.04 | 15.76 | 9.44 | 11.43 | 10.56 |
| compilerStartup | 13.12 | 6.61 | 4.61 | 0.70 | 0.43 |
| loader | 3.28 | 1.43 | 0.97 | 0.16 | 0.08 |
| other | 14.13 | 9.91 | 10.48 | 8.75 | 8.77 |
| Samples | 2683 | 5579 | 7701 | 51437 | 85168 |
