# User-mode cycle samples

CPU 2 · 3 captures per case · perf version 7.3.9

Pooled percentages within each column. Each sample has one leaf and one
nearest recognized project frame, which can be the leaf itself. The last
table conditions on the leaf. Unrecognized or truncated stacks remain in the totals.

## Sampled symbol

| Category | closures-10000 | map-filter | nixos-ids | hello-x86_64-linux | drv-x86_64-linux |
|---|---:|---:|---:|---:|---:|
| Samples | 851 | 1805 | 1367 | 3169 | 10755 |
| referenceCounting | 23.03 | 23.88 | 13.09 | 14.14 | 12.18 |
| allocation | 30.90 | 27.76 | 20.70 | 19.69 | 19.54 |
| array | 0.59 | 0.22 | 0.22 | 0.28 | 4.84 |
| maps | 0.94 | 1.99 | 2.93 | 16.22 | 7.51 |
| strings | 0.59 | 4.27 | 9.00 | 10.26 | 6.87 |
| apply | 6.93 | 6.15 | 4.61 | 3.79 | 3.66 |
| sha256 | 0.00 | 0.00 | 0.00 | 0.00 | 12.43 |
| store | 0.00 | 0.00 | 0.00 | 0.06 | 0.33 |
| lexer | 0.00 | 0.00 | 7.32 | 3.88 | 2.25 |
| parser | 0.00 | 0.00 | 4.39 | 3.63 | 2.32 |
| heap | 3.41 | 3.32 | 1.61 | 1.36 | 1.23 |
| accounting | 0.82 | 0.94 | 0.29 | 0.06 | 0.10 |
| force | 4.00 | 3.88 | 1.46 | 0.82 | 0.80 |
| dispatch | 4.00 | 3.49 | 1.02 | 0.38 | 0.36 |
| lookup | 2.23 | 2.33 | 0.88 | 0.25 | 0.56 |
| application | 2.59 | 3.16 | 0.73 | 0.60 | 0.53 |
| bindings | 0.00 | 0.00 | 0.15 | 0.95 | 0.31 |
| operators | 1.29 | 0.55 | 1.02 | 0.25 | 0.36 |
| evaluation | 6.70 | 5.65 | 2.71 | 1.14 | 1.44 |
| otherRuntime | 2.70 | 4.27 | 2.12 | 3.38 | 1.99 |
| otherProject | 1.06 | 1.22 | 1.10 | 0.73 | 0.82 |
| loader | 2.23 | 0.89 | 1.17 | 0.09 | 2.02 |
| unknown | 5.99 | 6.04 | 23.48 | 18.05 | 17.55 |

## Nearest project frame

| Category | closures-10000 | map-filter | nixos-ids | hello-x86_64-linux | drv-x86_64-linux |
|---|---:|---:|---:|---:|---:|
| Samples | 851 | 1805 | 1367 | 3169 | 10755 |
| sha256 | 0.00 | 0.00 | 0.00 | 0.00 | 28.96 |
| store | 0.00 | 0.00 | 0.00 | 0.38 | 4.60 |
| lexer | 0.00 | 0.00 | 33.07 | 20.01 | 12.12 |
| parser | 1.06 | 0.50 | 19.60 | 14.89 | 10.36 |
| heap | 11.05 | 8.42 | 3.73 | 4.20 | 2.58 |
| accounting | 4.94 | 4.93 | 1.39 | 0.69 | 0.57 |
| force | 10.93 | 13.52 | 3.00 | 2.40 | 1.99 |
| dispatch | 11.28 | 8.53 | 2.71 | 1.07 | 1.20 |
| lookup | 9.40 | 8.70 | 6.29 | 1.55 | 2.70 |
| application | 9.17 | 8.37 | 1.90 | 1.55 | 1.39 |
| bindings | 0.00 | 0.00 | 3.22 | 8.87 | 4.44 |
| operators | 2.23 | 1.39 | 2.19 | 5.62 | 2.91 |
| evaluation | 15.75 | 12.47 | 5.27 | 2.30 | 2.47 |
| otherRuntime | 17.86 | 28.59 | 10.53 | 28.68 | 15.20 |
| otherProject | 1.29 | 1.61 | 3.37 | 3.41 | 2.35 |
| helper | 0.00 | 0.00 | 0.00 | 0.00 | 3.12 |
| unknown | 5.05 | 2.99 | 3.73 | 4.39 | 3.02 |

## Nearest project frame for allocation or reference counting

| Category | closures-10000 | map-filter | nixos-ids | hello-x86_64-linux | drv-x86_64-linux |
|---|---:|---:|---:|---:|---:|
| Samples | 459 | 932 | 462 | 1072 | 3411 |
| sha256 | 0.00 | 0.00 | 0.00 | 0.00 | 24.71 |
| store | 0.00 | 0.00 | 0.00 | 0.28 | 3.11 |
| lexer | 0.00 | 0.00 | 14.94 | 10.63 | 8.33 |
| parser | 1.31 | 0.64 | 26.41 | 21.46 | 17.77 |
| heap | 12.85 | 9.76 | 5.19 | 6.81 | 3.61 |
| accounting | 5.01 | 4.29 | 1.73 | 1.31 | 0.94 |
| force | 11.76 | 15.24 | 3.68 | 3.82 | 3.37 |
| dispatch | 10.24 | 8.26 | 3.03 | 1.49 | 2.08 |
| lookup | 10.89 | 10.09 | 7.79 | 1.49 | 1.99 |
| application | 11.33 | 9.76 | 3.25 | 1.31 | 1.06 |
| bindings | 0.00 | 0.00 | 4.33 | 5.97 | 3.52 |
| operators | 0.65 | 1.18 | 3.03 | 1.40 | 1.58 |
| evaluation | 14.81 | 11.16 | 6.93 | 3.08 | 2.61 |
| otherRuntime | 19.39 | 28.22 | 17.75 | 37.59 | 22.10 |
| otherProject | 0.00 | 0.11 | 0.22 | 1.96 | 1.11 |
| unknown | 1.74 | 1.29 | 1.73 | 1.40 | 2.11 |
