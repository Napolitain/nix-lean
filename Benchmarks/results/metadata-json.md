# Metadata observations on Linux

CPU 2 · 7 measured rounds · Intel(R) Core(TM) i3-9100T CPU @ 3.10GHz · perf version 7.3.9 · nix (Nix) 2.35.6

Times are median whole-command milliseconds. IQR gives the middle half of wall times. Memory and both PMU groups come from separate invocations. Counts are user-mode only. A measured difference alone does not establish a cause. Scale 1 uses one discarded round.

| Input | Engine | Runs | Wall | IQR | p95 | CPU | MiB | M instructions | IPC | L1D MPKI | LLC MPKI |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| hello-aarch64-darwin | current | 1 | 1743.483 | 1680.684–1920.074 | 2161.747 | 1405.683 | 141.75 | 7203.765 | 1.61 | 6.84 | 1.36 |
| hello-aarch64-darwin | lix | 1 | 345.615 | 311.652–473.342 | 514.054 | 264.594 | 109.88 | 821.987 | 1.26 | 11.29 | 1.16 |
| hello-aarch64-darwin | nix | 1 | 407.986 | 347.218–409.251 | 450.190 | 249.027 | 119.11 | 905.598 | 1.52 | 12.04 | 0.66 |
| hello-aarch64-darwin | previous | 1 | 1864.877 | 1599.003–2116.998 | 2224.332 | 1424.835 | 205.27 | 7389.513 | 1.64 | 6.92 | 1.33 |
| hello-x86_64-linux | current | 1 | 1095.347 | 998.104–1169.721 | 1206.205 | 829.710 | 106.80 | 4176.040 | 1.65 | 6.97 | 1.18 |
| hello-x86_64-linux | lix | 1 | 239.612 | 205.874–300.834 | 341.984 | 177.765 | 81.89 | 530.305 | 1.25 | 12.91 | 0.95 |
| hello-x86_64-linux | nix | 1 | 267.240 | 191.331–289.205 | 291.330 | 169.072 | 94.00 | 594.580 | 1.47 | 13.04 | 0.63 |
| hello-x86_64-linux | previous | 1 | 1163.997 | 1038.459–1292.571 | 1633.868 | 865.212 | 165.22 | 4361.658 | 1.66 | 7.14 | 1.09 |
| lib-modules | current | 1 | 108.219 | 100.773–127.268 | 157.363 | 99.232 | 28.73 | 586.623 | 1.76 | 7.20 | 0.30 |
| lib-modules | lix | 1 | 46.914 | 38.768–62.716 | 87.805 | 36.228 | 31.20 | 121.539 | 1.46 | 23.11 | 0.68 |
| lib-modules | nix | 1 | 40.831 | 39.289–47.481 | 81.751 | 38.240 | 55.22 | 120.062 | 1.34 | 32.21 | 0.69 |
| lib-modules | previous | 1 | 165.865 | 151.444–182.399 | 277.535 | 144.477 | 91.21 | 772.098 | 1.66 | 8.36 | 0.34 |
| nixos-ids | current | 1 | 84.643 | 81.760–107.949 | 130.804 | 80.210 | 28.73 | 481.229 | 1.88 | 6.29 | 0.28 |
| nixos-ids | lix | 1 | 43.028 | 37.788–72.814 | 87.710 | 37.128 | 30.82 | 117.795 | 1.44 | 23.67 | 0.67 |
| nixos-ids | nix | 1 | 48.782 | 41.752–55.269 | 79.926 | 38.013 | 54.88 | 115.306 | 1.30 | 33.09 | 0.86 |
| nixos-ids | previous | 1 | 132.954 | 127.564–146.706 | 244.168 | 123.762 | 91.21 | 667.219 | 1.69 | 7.98 | 0.31 |
