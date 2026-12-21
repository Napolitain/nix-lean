# Micro observations on Linux

CPU 2 · 7 measured rounds · Intel(R) Core(TM) i3-9100T CPU @ 3.10GHz · perf version 7.3.9 · nix (Nix) 2.35.6

Times are median whole-command milliseconds. IQR gives the middle half of wall times. Memory and both PMU groups come from separate invocations. Counts are user-mode only. A measured difference alone does not establish a cause. Scale 1 uses one discarded round.

| Input | Engine | Runs | Wall | IQR | p95 | CPU | MiB | M instructions | IPC | L1D MPKI | LLC MPKI |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| arithmetic | current | 1 | 12.522 | 12.415–12.876 | 14.668 | 12.125 | 17.98 | 61.354 | 2.07 | 3.49 | 0.22 |
| arithmetic | lix | 1 | 25.667 | 24.703–29.473 | 32.915 | 25.163 | 28.30 | 77.458 | 1.51 | 32.09 | 0.52 |
| arithmetic | nix | 1 | 28.491 | 27.503–30.696 | 34.201 | 27.792 | 45.79 | 75.780 | 1.33 | 45.14 | 0.71 |
| arithmetic | previous | 1 | 55.964 | 55.466–56.567 | 85.073 | 54.858 | 85.47 | 246.787 | 1.55 | 10.11 | 0.30 |
| arithmetic | vm | 1 | 11.791 | 11.393–12.073 | 16.922 | 11.422 | 17.87 | 57.548 | 2.02 | 3.73 | 0.21 |
| attr-values | current | 1 | 21.982 | 21.043–23.144 | 26.521 | 21.419 | 20.10 | 107.888 | 1.79 | 5.56 | 0.23 |
| attr-values | lix | 1 | 27.597 | 26.655–28.222 | 28.905 | 27.010 | 29.02 | 83.426 | 1.48 | 31.37 | 0.65 |
| attr-values | nix | 1 | 27.868 | 27.427–33.551 | 35.461 | 27.059 | 46.34 | 79.103 | 1.39 | 44.12 | 0.60 |
| attr-values | previous | 1 | 65.835 | 62.682–66.751 | 74.683 | 65.039 | 87.46 | 293.328 | 1.59 | 9.72 | 0.22 |
| bits | current | 1 | 27.049 | 25.871–29.688 | 54.878 | 26.055 | 22.10 | 157.911 | 1.99 | 2.44 | 0.10 |
| bits | lix | 1 | 27.111 | 24.489–28.304 | 35.826 | 25.934 | 28.46 | 77.586 | 1.51 | 32.43 | 0.66 |
| bits | nix | 1 | 28.841 | 28.340–30.036 | 32.335 | 28.187 | 46.28 | 76.766 | 1.40 | 44.71 | 0.61 |
| bits | previous | 1 | 71.488 | 68.489–72.444 | 80.621 | 70.185 | 89.41 | 343.392 | 1.63 | 7.65 | 0.22 |
| closures-10000 | current | 1 | 49.920 | 47.837–50.798 | 51.391 | 48.224 | 24.10 | 323.281 | 2.13 | 3.40 | 0.16 |
| closures-10000 | lix | 1 | 27.263 | 26.350–27.938 | 30.567 | 26.611 | 29.46 | 86.527 | 1.54 | 29.24 | 0.47 |
| closures-10000 | nix | 1 | 29.430 | 29.208–30.359 | 30.659 | 28.930 | 47.03 | 86.388 | 1.49 | 39.86 | 0.56 |
| closures-10000 | previous | 1 | 92.964 | 90.704–94.340 | 122.760 | 91.429 | 91.46 | 508.724 | 1.84 | 6.51 | 0.23 |
| concat | current | 1 | 29.796 | 29.270–31.223 | 32.568 | 29.307 | 22.10 | 191.237 | 2.21 | 3.45 | 0.16 |
| concat | lix | 1 | 26.075 | 24.728–26.676 | 42.161 | 25.192 | 28.96 | 79.438 | 1.53 | 31.81 | 0.49 |
| concat | nix | 1 | 29.895 | 28.226–30.009 | 30.447 | 28.544 | 46.53 | 78.541 | 1.38 | 43.86 | 0.56 |
| concat | previous | 1 | 72.713 | 71.301–76.117 | 87.535 | 71.583 | 89.46 | 376.676 | 1.78 | 7.66 | 0.19 |
| context-union | current | 1 | 16.077 | 15.875–16.380 | 19.238 | 15.590 | 20.10 | 87.276 | 1.96 | 4.08 | 0.15 |
| context-union | lix | 1 | 29.380 | 27.468–30.195 | 30.938 | 28.770 | 28.93 | 102.376 | 1.69 | 24.95 | 0.37 |
| context-union | nix | 1 | 31.953 | 31.297–32.923 | 52.141 | 31.343 | 46.51 | 101.233 | 1.56 | 34.75 | 0.42 |
| context-union | previous | 1 | 59.761 | 58.676–61.966 | 64.275 | 58.982 | 87.40 | 272.750 | 1.61 | 9.51 | 0.24 |
| dead-arms | current | 1 | 10.339 | 10.226–11.686 | 25.808 | 10.016 | 17.94 | 50.242 | 1.89 | 3.88 | 0.18 |
| dead-arms | lix | 1 | 24.646 | 24.017–26.510 | 27.602 | 23.934 | 28.30 | 76.534 | 1.41 | 33.11 | 0.69 |
| dead-arms | nix | 1 | 28.428 | 27.456–30.622 | 34.146 | 27.822 | 45.86 | 73.820 | 1.29 | 46.55 | 0.66 |
| dead-arms | previous | 1 | 54.686 | 53.117–56.812 | 58.488 | 54.037 | 85.43 | 235.682 | 1.54 | 10.44 | 0.28 |
| dead-arms | vm | 1 | 10.938 | 10.810–11.174 | 13.848 | 10.517 | 17.87 | 48.543 | 1.92 | 4.11 | 0.19 |
| decode | current | 1 | 9.717 | 9.008–9.905 | 10.166 | 9.316 | 20.07 | 35.802 | 1.85 | 4.92 | 0.27 |
| decode | lix | 1 | 24.416 | 24.188–25.795 | 26.890 | 23.792 | 28.21 | 74.218 | 1.45 | 34.28 | 0.67 |
| decode | nix | 1 | 27.260 | 26.201–29.694 | 47.557 | 26.742 | 45.92 | 72.549 | 1.30 | 47.89 | 0.77 |
| decode | previous | 1 | 51.027 | 49.832–53.368 | 61.951 | 50.458 | 87.44 | 221.229 | 1.51 | 11.00 | 0.26 |
| deep-seq | current | 1 | 81.298 | 80.473–89.559 | 95.924 | 80.521 | 22.10 | 444.066 | 1.72 | 8.31 | 0.11 |
| deep-seq | lix | 1 | 179.078 | 178.822–187.986 | 205.393 | 177.783 | 29.88 | 1307.814 | 2.28 | 3.81 | 0.05 |
| deep-seq | nix | 1 | 151.129 | 143.373–154.706 | 163.408 | 148.130 | 53.52 | 961.234 | 2.14 | 8.17 | 0.12 |
| deep-seq | previous | 1 | 124.893 | 123.620–130.493 | 137.577 | 123.688 | 89.46 | 629.576 | 1.58 | 9.30 | 0.19 |
| division | current | 1 | 24.408 | 22.618–25.348 | 26.345 | 23.827 | 20.11 | 141.739 | 2.08 | 2.68 | 0.10 |
| division | lix | 1 | 25.528 | 23.842–26.799 | 28.785 | 24.890 | 28.58 | 79.767 | 1.57 | 31.54 | 0.45 |
| division | nix | 1 | 29.650 | 28.911–31.183 | 38.688 | 29.002 | 46.28 | 79.353 | 1.35 | 43.34 | 0.53 |
| division | previous | 1 | 65.258 | 63.346–66.841 | 68.869 | 64.325 | 89.46 | 327.174 | 1.70 | 7.99 | 0.24 |
| dynamic | current | 1 | 45.177 | 43.496–45.696 | 51.114 | 44.622 | 20.10 | 236.348 | 1.66 | 6.56 | 0.13 |
| dynamic | lix | 1 | 28.048 | 27.331–34.384 | 41.895 | 27.435 | 29.58 | 92.824 | 1.57 | 28.27 | 0.54 |
| dynamic | nix | 1 | 30.031 | 28.638–31.482 | 33.383 | 29.284 | 46.78 | 88.427 | 1.42 | 39.73 | 0.54 |
| dynamic | previous | 1 | 87.431 | 85.469–90.967 | 98.976 | 86.524 | 89.46 | 421.780 | 1.56 | 8.89 | 0.18 |
| encode | current | 1 | 9.680 | 9.422–9.850 | 11.084 | 9.223 | 20.10 | 29.672 | 1.49 | 6.02 | 0.31 |
| encode | lix | 1 | 25.815 | 24.847–26.004 | 45.330 | 25.124 | 28.39 | 76.499 | 1.42 | 32.92 | 0.53 |
| encode | nix | 1 | 27.194 | 26.000–28.083 | 29.273 | 26.439 | 47.91 | 72.502 | 1.29 | 47.25 | 0.56 |
| encode | previous | 1 | 51.542 | 50.854–52.932 | 54.947 | 50.725 | 87.46 | 215.784 | 1.49 | 11.34 | 0.25 |
| fallback | current | 1 | 38.168 | 35.531–39.911 | 40.280 | 37.225 | 22.09 | 211.978 | 1.85 | 2.56 | 0.07 |
| fallback | lix | 1 | 26.592 | 25.188–27.165 | 28.265 | 25.302 | 28.83 | 79.197 | 1.53 | 31.94 | 0.56 |
| fallback | nix | 1 | 28.036 | 26.721–29.701 | 30.504 | 27.378 | 46.53 | 78.942 | 1.42 | 43.88 | 0.70 |
| fallback | previous | 1 | 79.798 | 78.797–83.088 | 86.080 | 79.013 | 89.41 | 397.417 | 1.65 | 6.99 | 0.14 |
| filter | current | 1 | 27.343 | 27.191–29.198 | 36.211 | 26.834 | 20.06 | 161.092 | 2.03 | 2.47 | 0.10 |
| filter | lix | 1 | 25.321 | 23.711–26.347 | 26.960 | 24.574 | 28.46 | 78.315 | 1.52 | 32.18 | 0.45 |
| filter | nix | 1 | 28.521 | 27.605–33.621 | 34.074 | 27.723 | 46.16 | 77.655 | 1.36 | 44.21 | 0.63 |
| filter | previous | 1 | 72.170 | 70.045–78.405 | 88.608 | 71.337 | 89.46 | 346.570 | 1.65 | 7.54 | 0.15 |
| float | current | 1 | 33.217 | 31.234–33.806 | 34.518 | 32.420 | 22.22 | 188.982 | 1.98 | 4.01 | 0.11 |
| float | lix | 1 | 26.306 | 24.317–28.973 | 39.559 | 25.599 | 28.89 | 82.372 | 1.52 | 30.65 | 0.54 |
| float | nix | 1 | 30.056 | 29.035–34.376 | 44.270 | 29.389 | 46.41 | 81.362 | 1.38 | 42.34 | 0.84 |
| float | previous | 1 | 78.301 | 74.703–85.879 | 89.165 | 77.189 | 89.58 | 374.463 | 1.61 | 8.00 | 0.19 |
| fold | current | 1 | 18.322 | 17.598–19.358 | 20.006 | 17.830 | 22.10 | 99.578 | 2.09 | 2.46 | 0.14 |
| fold | lix | 1 | 25.168 | 23.807–28.753 | 44.779 | 24.453 | 28.46 | 74.523 | 1.49 | 33.67 | 0.64 |
| fold | nix | 1 | 27.641 | 27.203–28.994 | 29.408 | 26.965 | 46.28 | 73.276 | 1.32 | 46.71 | 0.57 |
| fold | previous | 1 | 59.271 | 57.272–68.230 | 74.904 | 58.431 | 89.41 | 285.013 | 1.69 | 8.80 | 0.19 |
| forward-refs | current | 1 | 8.594 | 8.116–8.700 | 14.919 | 8.153 | 17.98 | 25.452 | 1.62 | 7.19 | 0.39 |
| forward-refs | lix | 1 | 25.205 | 24.936–26.683 | 27.896 | 24.654 | 28.27 | 72.426 | 1.44 | 34.89 | 0.50 |
| forward-refs | nix | 1 | 28.314 | 26.375–29.360 | 33.617 | 27.280 | 45.85 | 70.083 | 1.32 | 49.08 | 0.64 |
| forward-refs | previous | 1 | 51.511 | 49.503–52.692 | 55.435 | 50.665 | 85.41 | 210.886 | 1.47 | 11.59 | 0.24 |
| forward-refs | vm | 1 | 9.453 | 9.090–9.683 | 14.441 | 8.997 | 17.80 | 35.156 | 1.82 | 7.66 | 0.24 |
| functions | current | 1 | 13.261 | 12.563–13.997 | 14.341 | 12.850 | 17.95 | 67.994 | 2.02 | 3.63 | 0.19 |
| functions | lix | 1 | 25.563 | 25.422–27.425 | 29.497 | 24.929 | 28.30 | 78.990 | 1.46 | 32.06 | 0.45 |
| functions | nix | 1 | 27.315 | 26.610–30.545 | 31.449 | 26.551 | 45.86 | 76.134 | 1.38 | 45.17 | 0.75 |
| functions | previous | 1 | 58.296 | 57.243–65.220 | 67.750 | 57.020 | 85.48 | 253.431 | 1.59 | 9.89 | 0.18 |
| functions | vm | 1 | 13.503 | 13.283–13.687 | 14.980 | 13.071 | 17.82 | 66.352 | 2.09 | 4.04 | 0.17 |
| independent | current | 1 | 75.822 | 73.025–78.478 | 78.583 | 75.168 | 24.11 | 516.153 | 2.13 | 2.02 | 0.08 |
| independent | lix | 1 | 27.214 | 26.886–28.923 | 30.173 | 26.423 | 29.83 | 91.792 | 1.61 | 27.70 | 0.44 |
| independent | nix | 1 | 30.897 | 28.591–31.688 | 35.338 | 30.242 | 47.53 | 93.189 | 1.53 | 37.24 | 0.57 |
| independent | previous | 1 | 114.965 | 112.778–123.080 | 159.735 | 113.889 | 91.41 | 701.588 | 1.91 | 4.63 | 0.12 |
| interpolate | current | 1 | 22.915 | 21.836–27.528 | 32.891 | 22.156 | 22.04 | 129.840 | 2.10 | 4.89 | 0.14 |
| interpolate | lix | 1 | 26.917 | 25.374–27.841 | 29.626 | 26.333 | 28.96 | 81.461 | 1.53 | 31.21 | 0.56 |
| interpolate | nix | 1 | 30.415 | 28.368–35.879 | 43.936 | 29.052 | 48.43 | 79.501 | 1.37 | 43.52 | 0.77 |
| interpolate | previous | 1 | 64.132 | 63.251–85.096 | 110.556 | 63.274 | 89.45 | 315.276 | 1.64 | 9.11 | 0.18 |
| lazy-spine | current | 1 | 6.575 | 6.388–7.283 | 8.665 | 6.169 | 18.09 | 17.421 | 1.47 | 8.29 | 0.57 |
| lazy-spine | lix | 1 | 24.219 | 23.087–25.487 | 27.167 | 23.517 | 28.21 | 70.766 | 1.38 | 35.44 | 0.54 |
| lazy-spine | nix | 1 | 26.122 | 25.414–30.176 | 46.561 | 25.373 | 45.91 | 69.042 | 1.28 | 49.10 | 0.80 |
| lazy-spine | previous | 1 | 50.072 | 48.897–50.546 | 51.818 | 49.105 | 87.40 | 202.852 | 1.50 | 11.89 | 0.30 |
| literal | current | 1 | 5.769 | 5.479–6.661 | 9.964 | 5.372 | 15.78 | 9.487 | 1.10 | 11.85 | 0.94 |
| literal | lix | 1 | 23.806 | 22.399–25.714 | 26.865 | 23.107 | 27.99 | 70.521 | 1.44 | 35.36 | 0.67 |
| literal | nix | 1 | 26.747 | 25.510–28.332 | 28.875 | 25.959 | 45.72 | 68.483 | 1.30 | 49.38 | 0.85 |
| literal | previous | 1 | 47.674 | 46.664–49.754 | 50.786 | 47.032 | 83.23 | 194.919 | 1.48 | 12.21 | 0.34 |
| literal | vm | 1 | 6.004 | 5.802–6.669 | 11.398 | 5.626 | 15.83 | 9.469 | 1.11 | 11.89 | 0.87 |
| map | current | 1 | 24.041 | 23.064–25.322 | 33.154 | 23.571 | 20.10 | 145.183 | 2.11 | 2.43 | 0.10 |
| map | lix | 1 | 25.085 | 23.610–28.200 | 30.920 | 24.480 | 28.71 | 76.746 | 1.50 | 32.79 | 0.49 |
| map | nix | 1 | 28.663 | 27.269–28.900 | 29.351 | 27.961 | 46.41 | 75.781 | 1.38 | 45.34 | 0.75 |
| map | previous | 1 | 67.455 | 66.240–68.291 | 69.364 | 66.525 | 89.41 | 330.619 | 1.74 | 7.91 | 0.16 |
| map-filter | current | 1 | 94.068 | 92.349–97.897 | 153.068 | 93.400 | 26.10 | 680.597 | 2.27 | 2.34 | 0.08 |
| map-filter | lix | 1 | 31.065 | 30.198–34.380 | 43.704 | 30.443 | 30.96 | 112.173 | 1.73 | 23.15 | 0.46 |
| map-filter | nix | 1 | 34.238 | 32.116–35.782 | 46.192 | 33.224 | 48.41 | 116.625 | 1.62 | 30.05 | 0.38 |
| map-filter | previous | 1 | 137.901 | 133.680–151.996 | 199.045 | 136.542 | 93.41 | 866.038 | 2.03 | 4.27 | 0.13 |
| mapped | current | 1 | 25.134 | 24.165–26.767 | 27.126 | 24.515 | 22.23 | 137.958 | 1.90 | 5.67 | 0.20 |
| mapped | lix | 1 | 28.375 | 27.722–28.947 | 30.765 | 27.011 | 29.27 | 84.936 | 1.50 | 30.96 | 0.63 |
| mapped | nix | 1 | 29.459 | 29.005–30.667 | 30.849 | 28.590 | 46.59 | 81.053 | 1.38 | 43.08 | 0.65 |
| mapped | previous | 1 | 70.492 | 65.702–72.681 | 75.464 | 69.296 | 89.46 | 323.397 | 1.62 | 9.31 | 0.21 |
| mapped-spine | current | 1 | 19.161 | 18.094–19.497 | 20.028 | 18.690 | 22.23 | 87.418 | 1.73 | 7.54 | 0.21 |
| mapped-spine | lix | 1 | 27.952 | 27.004–28.213 | 29.776 | 26.817 | 29.02 | 82.194 | 1.53 | 32.03 | 0.60 |
| mapped-spine | nix | 1 | 29.742 | 27.672–30.027 | 32.263 | 28.097 | 46.34 | 77.420 | 1.40 | 44.93 | 0.71 |
| mapped-spine | previous | 1 | 60.240 | 58.616–70.053 | 100.106 | 59.401 | 89.41 | 272.854 | 1.55 | 10.63 | 0.31 |
| merge | current | 1 | 59.705 | 57.076–61.264 | 67.417 | 58.980 | 24.11 | 354.557 | 1.89 | 1.76 | 0.09 |
| merge | lix | 1 | 28.297 | 27.094–31.439 | 33.863 | 27.604 | 30.33 | 89.074 | 1.54 | 28.91 | 0.53 |
| merge | nix | 1 | 31.873 | 30.330–33.838 | 44.382 | 30.750 | 47.91 | 94.665 | 1.50 | 36.93 | 0.49 |
| merge | previous | 1 | 99.454 | 96.462–108.688 | 111.603 | 98.489 | 91.41 | 539.990 | 1.72 | 5.30 | 0.15 |
| parse-comments | current | 1 | 7.947 | 7.927–8.254 | 8.431 | 7.622 | 18.00 | 27.418 | 1.76 | 5.00 | 0.31 |
| parse-comments | lix | 1 | 25.856 | 24.147–27.519 | 29.586 | 25.203 | 28.21 | 71.870 | 1.46 | 34.71 | 0.67 |
| parse-comments | nix | 1 | 26.686 | 26.100–27.655 | 30.318 | 25.972 | 45.80 | 70.305 | 1.29 | 48.60 | 0.73 |
| parse-comments | previous | 1 | 53.038 | 50.262–56.710 | 70.018 | 50.982 | 85.43 | 212.849 | 1.50 | 11.30 | 0.26 |
| parse-integers | current | 1 | 7.247 | 7.211–7.584 | 8.001 | 6.899 | 17.93 | 21.852 | 1.60 | 6.31 | 0.44 |
| parse-integers | lix | 1 | 25.515 | 23.549–26.097 | 30.148 | 24.775 | 28.21 | 71.706 | 1.43 | 34.88 | 0.47 |
| parse-integers | nix | 1 | 28.170 | 26.944–30.116 | 32.023 | 27.559 | 45.79 | 70.034 | 1.24 | 48.97 | 0.79 |
| parse-integers | previous | 1 | 50.133 | 47.864–58.281 | 83.097 | 49.420 | 85.46 | 207.287 | 1.46 | 11.60 | 0.31 |
| parse-list | current | 1 | 18.737 | 18.548–20.694 | 23.153 | 18.333 | 24.04 | 108.065 | 2.11 | 2.93 | 0.21 |
| parse-list | lix | 1 | 25.953 | 25.039–27.494 | 29.191 | 25.371 | 28.58 | 81.261 | 1.52 | 31.10 | 0.48 |
| parse-list | nix | 1 | 29.888 | 27.868–30.372 | 30.583 | 28.963 | 47.89 | 81.405 | 1.40 | 42.40 | 0.54 |
| parse-list | previous | 1 | 62.279 | 60.163–62.895 | 64.102 | 61.162 | 91.46 | 293.510 | 1.66 | 8.76 | 0.18 |
| parse-strings | current | 1 | 13.220 | 12.523–14.755 | 20.894 | 12.566 | 19.97 | 64.772 | 2.06 | 3.47 | 0.24 |
| parse-strings | lix | 1 | 26.577 | 25.580–26.851 | 27.244 | 25.290 | 28.58 | 79.352 | 1.48 | 32.00 | 0.49 |
| parse-strings | nix | 1 | 27.513 | 26.901–29.422 | 31.117 | 26.736 | 47.89 | 77.157 | 1.39 | 45.09 | 0.71 |
| parse-strings | previous | 1 | 57.674 | 53.033–64.526 | 74.149 | 56.285 | 87.45 | 250.207 | 1.60 | 9.93 | 0.25 |
| pattern | current | 1 | 39.643 | 38.456–43.571 | 52.164 | 39.198 | 24.11 | 238.607 | 1.94 | 4.74 | 0.13 |
| pattern | lix | 1 | 26.420 | 25.211–27.679 | 29.387 | 25.901 | 29.08 | 83.115 | 1.56 | 30.71 | 0.61 |
| pattern | nix | 1 | 27.145 | 27.043–30.446 | 34.438 | 26.549 | 46.78 | 82.118 | 1.45 | 42.27 | 0.57 |
| pattern | previous | 1 | 82.387 | 81.456–86.789 | 96.848 | 81.525 | 89.46 | 424.044 | 1.65 | 7.90 | 0.25 |
| recursion | current | 1 | 29.110 | 28.745–30.895 | 31.901 | 28.474 | 18.09 | 173.164 | 2.06 | 4.20 | 0.09 |
| recursion | lix | 1 | 26.916 | 24.935–28.312 | 30.835 | 25.888 | 28.46 | 80.285 | 1.47 | 34.12 | 0.55 |
| recursion | nix | 1 | 28.090 | 26.187–30.105 | 32.056 | 27.364 | 46.16 | 79.456 | 1.43 | 46.76 | 0.57 |
| recursion | previous | 1 | 71.933 | 70.374–73.970 | 76.062 | 71.158 | 85.45 | 358.603 | 1.68 | 8.33 | 0.15 |
| recursive-set | current | 1 | 33.600 | 32.740–36.963 | 41.712 | 33.074 | 22.06 | 199.943 | 1.98 | 2.76 | 0.09 |
| recursive-set | lix | 1 | 27.527 | 25.858–29.925 | 33.475 | 26.837 | 28.96 | 79.318 | 1.54 | 31.97 | 0.64 |
| recursive-set | nix | 1 | 29.987 | 29.200–30.383 | 32.257 | 29.349 | 46.78 | 79.136 | 1.37 | 43.84 | 0.59 |
| recursive-set | previous | 1 | 76.151 | 74.954–79.941 | 89.804 | 75.078 | 89.46 | 385.376 | 1.71 | 7.26 | 0.16 |
| regex | current | 1 | 23.186 | 22.814–23.544 | 24.064 | 22.666 | 18.23 | 109.029 | 1.63 | 5.46 | 0.10 |
| regex | lix | 1 | 30.862 | 25.493–42.102 | 72.075 | 26.004 | 28.27 | 76.428 | 1.46 | 33.25 | 0.57 |
| regex | nix | 1 | 27.834 | 25.715–31.328 | 47.436 | 27.253 | 45.97 | 74.400 | 1.34 | 46.77 | 0.72 |
| regex | previous | 1 | 66.094 | 63.885–67.275 | 70.609 | 64.945 | 85.59 | 294.482 | 1.55 | 9.71 | 0.20 |
| replace | current | 1 | 15.402 | 15.309–15.541 | 15.732 | 14.950 | 20.10 | 77.389 | 1.97 | 3.81 | 0.13 |
| replace | lix | 1 | 25.793 | 25.290–27.124 | 27.889 | 25.183 | 28.58 | 76.767 | 1.47 | 32.85 | 0.61 |
| replace | nix | 1 | 28.949 | 26.193–29.448 | 30.457 | 27.853 | 48.11 | 74.917 | 1.35 | 45.96 | 0.60 |
| replace | previous | 1 | 59.773 | 56.651–64.306 | 68.621 | 58.956 | 87.46 | 262.836 | 1.60 | 9.71 | 0.21 |
| reused-keys | current | 1 | 119.846 | 118.182–134.496 | 137.378 | 118.904 | 26.19 | 802.754 | 2.01 | 4.34 | 0.15 |
| reused-keys | lix | 1 | 35.105 | 34.528–36.126 | 37.995 | 34.278 | 31.52 | 134.488 | 1.77 | 22.53 | 0.57 |
| reused-keys | nix | 1 | 38.019 | 36.507–38.869 | 41.667 | 37.247 | 48.59 | 137.725 | 1.74 | 26.59 | 0.44 |
| reused-keys | previous | 1 | 170.950 | 157.710–175.389 | 184.836 | 166.273 | 93.42 | 988.056 | 1.87 | 5.68 | 0.16 |
| scalar-strings | current | 1 | 11.998 | 11.844–12.924 | 13.548 | 11.504 | 17.98 | 59.076 | 1.99 | 3.86 | 0.24 |
| scalar-strings | lix | 1 | 25.454 | 24.612–27.543 | 33.023 | 24.900 | 28.24 | 77.115 | 1.50 | 33.20 | 0.60 |
| scalar-strings | nix | 1 | 27.061 | 26.344–31.707 | 38.579 | 26.330 | 45.86 | 74.778 | 1.38 | 46.46 | 0.65 |
| scalar-strings | previous | 1 | 56.040 | 54.141–56.886 | 76.998 | 55.153 | 85.42 | 244.518 | 1.60 | 10.13 | 0.19 |
| scalar-strings | vm | 1 | 11.708 | 11.463–13.210 | 13.335 | 11.270 | 17.87 | 58.857 | 1.97 | 4.28 | 0.20 |
| selection | current | 1 | 46.110 | 45.194–47.799 | 50.880 | 45.551 | 22.10 | 310.602 | 2.16 | 1.54 | 0.10 |
| selection | lix | 1 | 26.065 | 24.950–28.759 | 34.554 | 25.378 | 29.21 | 84.971 | 1.59 | 29.84 | 0.57 |
| selection | nix | 1 | 27.463 | 27.284–31.470 | 38.020 | 26.843 | 46.91 | 86.104 | 1.45 | 40.20 | 0.48 |
| selection | previous | 1 | 86.863 | 85.201–92.121 | 97.941 | 85.947 | 89.46 | 496.035 | 1.85 | 5.60 | 0.19 |
| short-circuit | current | 1 | 15.174 | 14.905–15.657 | 19.221 | 14.711 | 19.96 | 81.544 | 2.09 | 3.34 | 0.22 |
| short-circuit | lix | 1 | 25.951 | 24.871–26.849 | 27.403 | 25.405 | 28.24 | 80.917 | 1.50 | 31.13 | 0.59 |
| short-circuit | nix | 1 | 29.543 | 27.202–29.690 | 33.036 | 28.372 | 45.86 | 77.634 | 1.35 | 44.41 | 0.59 |
| short-circuit | previous | 1 | 56.224 | 54.820–61.316 | 64.938 | 55.220 | 87.50 | 266.994 | 1.64 | 9.47 | 0.24 |
| short-circuit | vm | 1 | 14.800 | 14.568–15.947 | 20.221 | 14.301 | 19.89 | 79.730 | 2.07 | 3.57 | 0.18 |
| sort | current | 1 | 27.379 | 25.430–27.723 | 28.305 | 25.219 | 18.21 | 152.302 | 2.10 | 3.50 | 0.15 |
| sort | lix | 1 | 24.897 | 23.498–25.795 | 27.188 | 24.431 | 28.33 | 76.744 | 1.47 | 32.81 | 0.74 |
| sort | nix | 1 | 27.720 | 26.984–29.002 | 29.970 | 26.987 | 46.03 | 74.975 | 1.39 | 45.88 | 0.66 |
| sort | previous | 1 | 70.308 | 69.881–72.082 | 76.252 | 68.973 | 87.46 | 337.738 | 1.72 | 8.28 | 0.15 |
| sparse-intersection | current | 1 | 58.361 | 56.176–58.525 | 60.711 | 56.745 | 26.10 | 308.098 | 1.73 | 6.94 | 0.26 |
| sparse-intersection | lix | 1 | 32.002 | 30.935–36.972 | 59.181 | 31.162 | 31.01 | 110.844 | 1.52 | 25.74 | 0.45 |
| sparse-intersection | nix | 1 | 30.796 | 30.058–32.354 | 32.936 | 30.005 | 47.59 | 97.698 | 1.51 | 36.53 | 0.55 |
| sparse-intersection | previous | 1 | 97.079 | 94.517–104.879 | 108.956 | 96.186 | 93.47 | 493.539 | 1.62 | 8.82 | 0.32 |
| thunks | current | 1 | 69.931 | 68.223–70.524 | 97.216 | 69.107 | 26.11 | 445.441 | 2.06 | 3.39 | 0.14 |
| thunks | lix | 1 | 27.143 | 25.811–28.596 | 31.559 | 26.611 | 29.83 | 88.774 | 1.50 | 28.73 | 0.48 |
| thunks | nix | 1 | 29.967 | 29.333–31.691 | 47.272 | 29.120 | 47.53 | 90.148 | 1.52 | 38.65 | 0.48 |
| thunks | previous | 1 | 106.771 | 103.085–110.486 | 152.310 | 105.793 | 91.41 | 630.877 | 1.86 | 5.86 | 0.15 |
| try-eval | current | 1 | 53.370 | 51.540–54.824 | 56.613 | 51.938 | 22.05 | 284.829 | 1.73 | 8.48 | 0.10 |
| try-eval | lix | 1 | 63.136 | 59.684–65.471 | 81.407 | 62.365 | 29.26 | 363.552 | 2.12 | 8.56 | 0.17 |
| try-eval | nix | 1 | 55.303 | 54.190–58.753 | 62.903 | 54.442 | 51.27 | 282.182 | 1.88 | 16.31 | 0.17 |
| try-eval | previous | 1 | 98.333 | 95.176–98.809 | 103.813 | 96.656 | 89.46 | 470.305 | 1.60 | 9.78 | 0.18 |
| utf8 | current | 1 | 12.317 | 12.059–12.578 | 14.944 | 11.905 | 20.10 | 52.585 | 1.82 | 5.08 | 0.23 |
| utf8 | lix | 1 | 25.733 | 24.857–26.963 | 35.430 | 25.047 | 28.39 | 75.456 | 1.43 | 33.50 | 0.71 |
| utf8 | nix | 1 | 27.965 | 26.860–30.356 | 32.952 | 27.265 | 46.03 | 73.308 | 1.32 | 46.97 | 0.52 |
| utf8 | previous | 1 | 55.679 | 53.215–58.015 | 60.852 | 54.747 | 87.41 | 238.017 | 1.54 | 10.60 | 0.20 |
| versions | current | 1 | 27.621 | 25.472–28.354 | 29.721 | 26.639 | 20.05 | 139.316 | 1.80 | 7.06 | 0.13 |
| versions | lix | 1 | 26.888 | 25.647–27.752 | 39.308 | 26.325 | 28.46 | 83.912 | 1.54 | 30.13 | 0.52 |
| versions | nix | 1 | 29.595 | 28.737–29.808 | 31.617 | 28.873 | 46.26 | 82.211 | 1.38 | 42.02 | 0.54 |
| versions | previous | 1 | 73.307 | 68.972–75.729 | 80.957 | 70.945 | 87.46 | 324.776 | 1.56 | 9.96 | 0.20 |
| with-scope | current | 1 | 28.968 | 27.342–29.624 | 49.457 | 28.420 | 22.11 | 160.260 | 1.86 | 4.29 | 0.12 |
| with-scope | lix | 1 | 24.821 | 23.755–27.293 | 33.715 | 24.292 | 28.96 | 77.788 | 1.51 | 32.56 | 0.54 |
| with-scope | nix | 1 | 28.160 | 28.093–29.825 | 31.203 | 27.574 | 46.66 | 77.307 | 1.40 | 44.66 | 0.52 |
| with-scope | previous | 1 | 73.009 | 72.613–76.672 | 78.526 | 71.711 | 89.46 | 345.697 | 1.67 | 8.56 | 0.24 |
| zipped | current | 1 | 35.212 | 34.491–38.016 | 60.512 | 34.503 | 24.24 | 212.078 | 1.94 | 6.57 | 0.19 |
| zipped | lix | 1 | 29.349 | 26.403–29.777 | 32.142 | 28.347 | 29.39 | 90.621 | 1.50 | 29.37 | 0.42 |
| zipped | nix | 1 | 30.456 | 29.355–31.904 | 39.817 | 29.501 | 46.84 | 86.983 | 1.41 | 40.40 | 0.49 |
| zipped | previous | 1 | 80.965 | 77.723–91.798 | 111.367 | 78.927 | 91.46 | 397.553 | 1.64 | 9.03 | 0.17 |

## Hypotheses and counts

Predictions are recorded with the inputs. Some concern future changes. The metric columns show whole-command medians. A cost per operation would also include process startup, parsing and output. Units describe the source workload.

| Input | Units per run | Hypothesis | Event | Engine | Count |
|---|---|---|---|---|---:|
| arithmetic | 512 terms | VM constant folding should reduce executed instructions in repeated runs. | instructions | current | 61,354,117 |
| arithmetic | 512 terms | VM constant folding should reduce executed instructions in repeated runs. | instructions | lix | 77,457,892 |
| arithmetic | 512 terms | VM constant folding should reduce executed instructions in repeated runs. | instructions | nix | 75,779,645 |
| arithmetic | 512 terms | VM constant folding should reduce executed instructions in repeated runs. | instructions | previous | 246,787,044 |
| arithmetic | 512 terms | VM constant folding should reduce executed instructions in repeated runs. | instructions | vm | 57,547,524 |
| attr-values | 2048 fields | Removing the mapAttrs callback should reduce work relative to the mapped case. | instructions | current | 107,888,331 |
| attr-values | 2048 fields | Removing the mapAttrs callback should reduce work relative to the mapped case. | instructions | lix | 83,426,242 |
| attr-values | 2048 fields | Removing the mapAttrs callback should reduce work relative to the mapped case. | instructions | nix | 79,103,210 |
| attr-values | 2048 fields | Removing the mapAttrs callback should reduce work relative to the mapped case. | instructions | previous | 293,327,557 |
| bits | 4096 input items | Specializing integer-only operations should save conversions per element. | instructions | current | 157,911,231 |
| bits | 4096 input items | Specializing integer-only operations should save conversions per element. | instructions | lix | 77,585,558 |
| bits | 4096 input items | Specializing integer-only operations should save conversions per element. | instructions | nix | 76,766,404 |
| bits | 4096 input items | Specializing integer-only operations should save conversions per element. | instructions | previous | 343,392,042 |
| closures-10000 | 10000 closures | Keeping captured arguments near their closures should reduce cache misses. | L1-dcache-load-misses | current | 1,098,864 |
| closures-10000 | 10000 closures | Keeping captured arguments near their closures should reduce cache misses. | L1-dcache-load-misses | lix | 2,530,232 |
| closures-10000 | 10000 closures | Keeping captured arguments near their closures should reduce cache misses. | L1-dcache-load-misses | nix | 3,443,461 |
| closures-10000 | 10000 closures | Keeping captured arguments near their closures should reduce cache misses. | L1-dcache-load-misses | previous | 3,312,628 |
| concat | 4096 lists | Reserving a contiguous result array should reduce misses per joined list. | L1-dcache-load-misses | current | 660,068 |
| concat | 4096 lists | Reserving a contiguous result array should reduce misses per joined list. | L1-dcache-load-misses | lix | 2,527,012 |
| concat | 4096 lists | Reserving a contiguous result array should reduce misses per joined list. | L1-dcache-load-misses | nix | 3,444,674 |
| concat | 4096 lists | Reserving a contiguous result array should reduce misses per joined list. | L1-dcache-load-misses | previous | 2,886,817 |
| context-union | 2048 contextual strings | Merging repeated dependencies once should save work per contextual string. | instructions | current | 87,276,283 |
| context-union | 2048 contextual strings | Merging repeated dependencies once should save work per contextual string. | instructions | lix | 102,375,607 |
| context-union | 2048 contextual strings | Merging repeated dependencies once should save work per contextual string. | instructions | nix | 101,233,248 |
| context-union | 2048 contextual strings | Merging repeated dependencies once should save work per contextual string. | instructions | previous | 272,750,382 |
| dead-arms | 256 conditionals | Pruning constant branches should save VM dispatches with fixed inputs. | instructions | current | 50,241,947 |
| dead-arms | 256 conditionals | Pruning constant branches should save VM dispatches with fixed inputs. | instructions | lix | 76,534,307 |
| dead-arms | 256 conditionals | Pruning constant branches should save VM dispatches with fixed inputs. | instructions | nix | 73,819,593 |
| dead-arms | 256 conditionals | Pruning constant branches should save VM dispatches with fixed inputs. | instructions | previous | 235,681,912 |
| dead-arms | 256 conditionals | Pruning constant branches should save VM dispatches with fixed inputs. | instructions | vm | 48,542,546 |
| decode | 512 records | Scanning numeric tokens once should lower work per decoded record. | instructions | current | 35,802,083 |
| decode | 512 records | Scanning numeric tokens once should lower work per decoded record. | instructions | lix | 74,217,861 |
| decode | 512 records | Scanning numeric tokens once should lower work per decoded record. | instructions | nix | 72,549,209 |
| decode | 512 records | Scanning numeric tokens once should lower work per decoded record. | instructions | previous | 221,228,527 |
| deep-seq | 4096 input items | Traversing nested fields should cause more misses than shallow tryEval. | L1-dcache-load-misses | current | 3,692,216 |
| deep-seq | 4096 input items | Traversing nested fields should cause more misses than shallow tryEval. | L1-dcache-load-misses | lix | 4,985,558 |
| deep-seq | 4096 input items | Traversing nested fields should cause more misses than shallow tryEval. | L1-dcache-load-misses | nix | 7,854,257 |
| deep-seq | 4096 input items | Traversing nested fields should cause more misses than shallow tryEval. | L1-dcache-load-misses | previous | 5,853,441 |
| division | 4096 input items | Signed quotient checks should increase cycles above the plain fold. | cycles | current | 68,008,471 |
| division | 4096 input items | Signed quotient checks should increase cycles above the plain fold. | cycles | lix | 50,812,699 |
| division | 4096 input items | Signed quotient checks should increase cycles above the plain fold. | cycles | nix | 58,611,454 |
| division | 4096 input items | Signed quotient checks should increase cycles above the plain fold. | cycles | previous | 192,266,262 |
| dynamic | 4096 input items | Reusing the computed key should reduce comparisons in dynamic selection. | instructions | current | 236,347,655 |
| dynamic | 4096 input items | Reusing the computed key should reduce comparisons in dynamic selection. | instructions | lix | 92,824,029 |
| dynamic | 4096 input items | Reusing the computed key should reduce comparisons in dynamic selection. | instructions | nix | 88,427,417 |
| dynamic | 4096 input items | Reusing the computed key should reduce comparisons in dynamic selection. | instructions | previous | 421,780,410 |
| encode | 512 records | A direct encoder should save intermediate allocations per serialized record. | instructions | current | 29,672,438 |
| encode | 512 records | A direct encoder should save intermediate allocations per serialized record. | instructions | lix | 76,499,173 |
| encode | 512 records | A direct encoder should save intermediate allocations per serialized record. | instructions | nix | 72,502,006 |
| encode | 512 records | A direct encoder should save intermediate allocations per serialized record. | instructions | previous | 215,784,038 |
| fallback | 4096 input items | Repeated predictable misses should scale better than mixed hits and misses. | branch-misses | current | 186,756 |
| fallback | 4096 input items | Repeated predictable misses should scale better than mixed hits and misses. | branch-misses | lix | 296,947 |
| fallback | 4096 input items | Repeated predictable misses should scale better than mixed hits and misses. | branch-misses | nix | 316,172 |
| fallback | 4096 input items | Repeated predictable misses should scale better than mixed hits and misses. | branch-misses | previous | 1,300,566 |
| filter | 4096 predicates | Alternating predicate results should cause more branch misses than an unconditional map. | branch-misses | current | 122,237 |
| filter | 4096 predicates | Alternating predicate results should cause more branch misses than an unconditional map. | branch-misses | lix | 295,934 |
| filter | 4096 predicates | Alternating predicate results should cause more branch misses than an unconditional map. | branch-misses | nix | 320,371 |
| filter | 4096 predicates | Alternating predicate results should cause more branch misses than an unconditional map. | branch-misses | previous | 1,250,929 |
| float | 4096 input items | Converting and rounding should increase instructions above the plain fold. | instructions | current | 188,982,484 |
| float | 4096 input items | Converting and rounding should increase instructions above the plain fold. | instructions | lix | 82,372,021 |
| float | 4096 input items | Converting and rounding should increase instructions above the plain fold. | instructions | nix | 81,362,485 |
| float | 4096 input items | Converting and rounding should increase instructions above the plain fold. | instructions | previous | 374,463,398 |
| fold | 4096 input items | A fold without a transform should retire fewer instructions than a mapped fold. | instructions | current | 99,577,860 |
| fold | 4096 input items | A fold without a transform should retire fewer instructions than a mapped fold. | instructions | lix | 74,522,726 |
| fold | 4096 input items | A fold without a transform should retire fewer instructions than a mapped fold. | instructions | nix | 73,276,336 |
| fold | 4096 input items | A fold without a transform should retire fewer instructions than a mapped fold. | instructions | previous | 285,013,427 |
| forward-refs | 192 dependencies | Doubling independent chains should roughly double scheduled dependencies. | instructions | current | 25,451,586 |
| forward-refs | 192 dependencies | Doubling independent chains should roughly double scheduled dependencies. | instructions | lix | 72,425,638 |
| forward-refs | 192 dependencies | Doubling independent chains should roughly double scheduled dependencies. | instructions | nix | 70,083,278 |
| forward-refs | 192 dependencies | Doubling independent chains should roughly double scheduled dependencies. | instructions | previous | 210,885,710 |
| forward-refs | 192 dependencies | Doubling independent chains should roughly double scheduled dependencies. | instructions | vm | 35,155,749 |
| functions | 256 calls | Lexical VM slots should reduce branching relative to interpreter name lookup. | branches | current | 14,583,735 |
| functions | 256 calls | Lexical VM slots should reduce branching relative to interpreter name lookup. | branches | lix | 14,977,751 |
| functions | 256 calls | Lexical VM slots should reduce branching relative to interpreter name lookup. | branches | nix | 14,503,760 |
| functions | 256 calls | Lexical VM slots should reduce branching relative to interpreter name lookup. | branches | previous | 59,856,277 |
| functions | 256 calls | Lexical VM slots should reduce branching relative to interpreter name lookup. | branches | vm | 14,273,997 |
| independent | 10000 pairs of bindings | Two forced expressions should cost more than one shared let. | instructions | current | 516,153,114 |
| independent | 10000 pairs of bindings | Two forced expressions should cost more than one shared let. | instructions | lix | 91,792,320 |
| independent | 10000 pairs of bindings | Two forced expressions should cost more than one shared let. | instructions | nix | 93,188,696 |
| independent | 10000 pairs of bindings | Two forced expressions should cost more than one shared let. | instructions | previous | 701,587,645 |
| interpolate | 4000 strings | Appending contiguous pieces should reduce work per rendered input string. | instructions | current | 129,840,378 |
| interpolate | 4000 strings | Appending contiguous pieces should reduce work per rendered input string. | instructions | lix | 81,461,345 |
| interpolate | 4000 strings | Appending contiguous pieces should reduce work per rendered input string. | instructions | nix | 79,501,154 |
| interpolate | 4000 strings | Appending contiguous pieces should reduce work per rendered input string. | instructions | previous | 315,275,850 |
| lazy-spine | 4096 delayed items | A compact pending-call representation should lower misses before any element is forced. | L1-dcache-load-misses | current | 144,363 |
| lazy-spine | 4096 delayed items | A compact pending-call representation should lower misses before any element is forced. | L1-dcache-load-misses | lix | 2,507,797 |
| lazy-spine | 4096 delayed items | A compact pending-call representation should lower misses before any element is forced. | L1-dcache-load-misses | nix | 3,390,046 |
| lazy-spine | 4096 delayed items | A compact pending-call representation should lower misses before any element is forced. | L1-dcache-load-misses | previous | 2,411,007 |
| literal | 1 process | Initializing globals once should save instructions across repeated runs. | instructions | current | 9,487,374 |
| literal | 1 process | Initializing globals once should save instructions across repeated runs. | instructions | lix | 70,521,364 |
| literal | 1 process | Initializing globals once should save instructions across repeated runs. | instructions | nix | 68,482,514 |
| literal | 1 process | Initializing globals once should save instructions across repeated runs. | instructions | previous | 194,918,827 |
| literal | 1 process | Initializing globals once should save instructions across repeated runs. | instructions | vm | 9,469,227 |
| map | 4096 calls | Sharing the function across delayed calls should save work per mapped element. | instructions | current | 145,182,994 |
| map | 4096 calls | Sharing the function across delayed calls should save work per mapped element. | instructions | lix | 76,746,442 |
| map | 4096 calls | Sharing the function across delayed calls should save work per mapped element. | instructions | nix | 75,780,953 |
| map | 4096 calls | Sharing the function across delayed calls should save work per mapped element. | instructions | previous | 330,618,541 |
| map-filter | 16000 input items | Sharing interpreter dispatch should lower the cost of the chained callbacks. | instructions | current | 680,596,883 |
| map-filter | 16000 input items | Sharing interpreter dispatch should lower the cost of the chained callbacks. | instructions | lix | 112,173,105 |
| map-filter | 16000 input items | Sharing interpreter dispatch should lower the cost of the chained callbacks. | instructions | nix | 116,624,990 |
| map-filter | 16000 input items | Sharing interpreter dispatch should lower the cost of the chained callbacks. | instructions | previous | 866,038,440 |
| mapped | 2048 fields | Building the index in order should save instructions over individual inserts. | instructions | current | 137,957,741 |
| mapped | 2048 fields | Building the index in order should save instructions over individual inserts. | instructions | lix | 84,936,408 |
| mapped | 2048 fields | Building the index in order should save instructions over individual inserts. | instructions | nix | 81,052,644 |
| mapped | 2048 fields | Building the index in order should save instructions over individual inserts. | instructions | previous | 323,397,275 |
| mapped-spine | 2048 delayed fields | Compact key cells should reduce the working set when results stay suspended. | LLC-load-misses | current | 18,414 |
| mapped-spine | 2048 delayed fields | Compact key cells should reduce the working set when results stay suspended. | LLC-load-misses | lix | 49,077 |
| mapped-spine | 2048 delayed fields | Compact key cells should reduce the working set when results stay suspended. | LLC-load-misses | nix | 55,289 |
| mapped-spine | 2048 delayed fields | Compact key cells should reduce the working set when results stay suspended. | LLC-load-misses | previous | 84,863 |
| merge | 10000 updates | Reusing unmodified bindings should reduce misses per single-key update. | L1-dcache-load-misses | current | 623,527 |
| merge | 10000 updates | Reusing unmodified bindings should reduce misses per single-key update. | L1-dcache-load-misses | lix | 2,575,008 |
| merge | 10000 updates | Reusing unmodified bindings should reduce misses per single-key update. | L1-dcache-load-misses | nix | 3,495,732 |
| merge | 10000 updates | Reusing unmodified bindings should reduce misses per single-key update. | L1-dcache-load-misses | previous | 2,862,229 |
| parse-comments | 17341 source bytes | Skipping ASCII comment spans should save instructions per input byte. | instructions | current | 27,417,816 |
| parse-comments | 17341 source bytes | Skipping ASCII comment spans should save instructions per input byte. | instructions | lix | 71,869,886 |
| parse-comments | 17341 source bytes | Skipping ASCII comment spans should save instructions per input byte. | instructions | nix | 70,304,999 |
| parse-comments | 17341 source bytes | Skipping ASCII comment spans should save instructions per input byte. | instructions | previous | 212,849,343 |
| parse-integers | 4029 source bytes | A specialized digit scan should reduce instructions per input byte. | instructions | current | 21,851,775 |
| parse-integers | 4029 source bytes | A specialized digit scan should reduce instructions per input byte. | instructions | lix | 71,705,543 |
| parse-integers | 4029 source bytes | A specialized digit scan should reduce instructions per input byte. | instructions | nix | 70,033,578 |
| parse-integers | 4029 source bytes | A specialized digit scan should reduce instructions per input byte. | instructions | previous | 207,286,944 |
| parse-list | 28519 source bytes | Reusing punctuation tokens should reduce instructions per input byte. | instructions | current | 108,064,973 |
| parse-list | 28519 source bytes | Reusing punctuation tokens should reduce instructions per input byte. | instructions | lix | 81,261,186 |
| parse-list | 28519 source bytes | Reusing punctuation tokens should reduce instructions per input byte. | instructions | nix | 81,404,849 |
| parse-list | 28519 source bytes | Reusing punctuation tokens should reduce instructions per input byte. | instructions | previous | 293,510,183 |
| parse-strings | 23485 source bytes | Fast literal runs should save work between escapes and interpolation boundaries. | instructions | current | 64,771,635 |
| parse-strings | 23485 source bytes | Fast literal runs should save work between escapes and interpolation boundaries. | instructions | lix | 79,352,009 |
| parse-strings | 23485 source bytes | Fast literal runs should save work between escapes and interpolation boundaries. | instructions | nix | 77,156,617 |
| parse-strings | 23485 source bytes | Fast literal runs should save work between escapes and interpolation boundaries. | instructions | previous | 250,207,241 |
| pattern | 4096 input items | Sharing default-argument frames should reduce misses per pattern call. | L1-dcache-load-misses | current | 1,130,147 |
| pattern | 4096 input items | Sharing default-argument frames should reduce misses per pattern call. | L1-dcache-load-misses | lix | 2,552,613 |
| pattern | 4096 input items | Sharing default-argument frames should reduce misses per pattern call. | L1-dcache-load-misses | nix | 3,471,301 |
| pattern | 4096 input items | Sharing default-argument frames should reduce misses per pattern call. | L1-dcache-load-misses | previous | 3,351,351 |
| recursion | 6176 calls including base cases | Sharing dispatch functions should save setup on each recursive descent. | instructions | current | 173,163,592 |
| recursion | 6176 calls including base cases | Sharing dispatch functions should save setup on each recursive descent. | instructions | lix | 80,284,717 |
| recursion | 6176 calls including base cases | Sharing dispatch functions should save setup on each recursive descent. | instructions | nix | 79,456,218 |
| recursion | 6176 calls including base cases | Sharing dispatch functions should save setup on each recursive descent. | instructions | previous | 358,603,142 |
| recursive-set | 4096 input items | Allocating the cycle together should reduce misses on repeated selection. | L1-dcache-load-misses | current | 551,780 |
| recursive-set | 4096 input items | Allocating the cycle together should reduce misses on repeated selection. | L1-dcache-load-misses | lix | 2,536,136 |
| recursive-set | 4096 input items | Allocating the cycle together should reduce misses on repeated selection. | L1-dcache-load-misses | nix | 3,469,326 |
| recursive-set | 4096 input items | Allocating the cycle together should reduce misses on repeated selection. | L1-dcache-load-misses | previous | 2,798,980 |
| regex | 512 matches | Reusing compiled patterns should save instructions per capture. | instructions | current | 109,029,457 |
| regex | 512 matches | Reusing compiled patterns should save instructions per capture. | instructions | lix | 76,428,356 |
| regex | 512 matches | Reusing compiled patterns should save instructions per capture. | instructions | nix | 74,399,518 |
| regex | 512 matches | Reusing compiled patterns should save instructions per capture. | instructions | previous | 294,482,112 |
| replace | 2048 joined strings | Checking only candidate bytes should save per-character work. | instructions | current | 77,389,481 |
| replace | 2048 joined strings | Checking only candidate bytes should save per-character work. | instructions | lix | 76,766,678 |
| replace | 2048 joined strings | Checking only candidate bytes should save per-character work. | instructions | nix | 74,917,406 |
| replace | 2048 joined strings | Checking only candidate bytes should save per-character work. | instructions | previous | 262,835,663 |
| reused-keys | 16384 mapped values | Sharing evaluated key payloads across eight maps should reduce last-level misses. | LLC-load-misses | current | 118,651 |
| reused-keys | 16384 mapped values | Sharing evaluated key payloads across eight maps should reduce last-level misses. | LLC-load-misses | lix | 76,550 |
| reused-keys | 16384 mapped values | Sharing evaluated key payloads across eight maps should reduce last-level misses. | LLC-load-misses | nix | 60,838 |
| reused-keys | 16384 mapped values | Sharing evaluated key payloads across eight maps should reduce last-level misses. | LLC-load-misses | previous | 153,862 |
| scalar-strings | 256 comparisons | Folding closed strings should save repeated comparison work. | instructions | current | 59,075,871 |
| scalar-strings | 256 comparisons | Folding closed strings should save repeated comparison work. | instructions | lix | 77,115,033 |
| scalar-strings | 256 comparisons | Folding closed strings should save repeated comparison work. | instructions | nix | 74,777,613 |
| scalar-strings | 256 comparisons | Folding closed strings should save repeated comparison work. | instructions | previous | 244,517,943 |
| scalar-strings | 256 comparisons | Folding closed strings should save repeated comparison work. | instructions | vm | 58,856,788 |
| selection | 10000 selections | Reusing resolved field names should reduce work per three-level selection. | instructions | current | 310,601,842 |
| selection | 10000 selections | Reusing resolved field names should reduce work per three-level selection. | instructions | lix | 84,970,879 |
| selection | 10000 selections | Reusing resolved field names should reduce work per three-level selection. | instructions | nix | 86,104,446 |
| selection | 10000 selections | Reusing resolved field names should reduce work per three-level selection. | instructions | previous | 496,034,570 |
| short-circuit | 256 conditions | Pruning unreachable error paths should reduce VM branches. | branches | current | 17,401,539 |
| short-circuit | 256 conditions | Pruning unreachable error paths should reduce VM branches. | branches | lix | 15,340,459 |
| short-circuit | 256 conditions | Pruning unreachable error paths should reduce VM branches. | branches | nix | 14,693,291 |
| short-circuit | 256 conditions | Pruning unreachable error paths should reduce VM branches. | branches | previous | 62,677,603 |
| short-circuit | 256 conditions | Pruning unreachable error paths should reduce VM branches. | branches | vm | 17,020,534 |
| sort | 1024 input items | A specialized comparator should reduce branching across the full permutation. | branches | current | 32,048,896 |
| sort | 1024 input items | A specialized comparator should reduce branching across the full permutation. | branches | lix | 14,337,398 |
| sort | 1024 input items | A specialized comparator should reduce branching across the full permutation. | branches | nix | 14,520,507 |
| sort | 1024 input items | A specialized comparator should reduce branching across the full permutation. | branches | previous | 77,320,523 |
| sparse-intersection | 128 intersections | Probing only the three left keys should beat scanning 8192 right keys. | instructions | current | 308,098,349 |
| sparse-intersection | 128 intersections | Probing only the three left keys should beat scanning 8192 right keys. | instructions | lix | 110,844,451 |
| sparse-intersection | 128 intersections | Probing only the three left keys should beat scanning 8192 right keys. | instructions | nix | 97,697,840 |
| sparse-intersection | 128 intersections | Probing only the three left keys should beat scanning 8192 right keys. | instructions | previous | 493,539,297 |
| thunks | 10000 bindings demanded twice | Repeated access should execute fewer additions than forcing two independent thunks. | instructions | current | 445,440,812 |
| thunks | 10000 bindings demanded twice | Repeated access should execute fewer additions than forcing two independent thunks. | instructions | lix | 88,773,668 |
| thunks | 10000 bindings demanded twice | Repeated access should execute fewer additions than forcing two independent thunks. | instructions | nix | 90,147,955 |
| thunks | 10000 bindings demanded twice | Repeated access should execute fewer additions than forcing two independent thunks. | instructions | previous | 630,877,133 |
| try-eval | 4096 input items | Handling one failure per two items should exceed the plain fold instruction count. | instructions | current | 284,829,150 |
| try-eval | 4096 input items | Handling one failure per two items should exceed the plain fold instruction count. | instructions | lix | 363,551,644 |
| try-eval | 4096 input items | Handling one failure per two items should exceed the plain fold instruction count. | instructions | nix | 282,181,877 |
| try-eval | 4096 input items | Handling one failure per two items should exceed the plain fold instruction count. | instructions | previous | 470,305,229 |
| utf8 | 2048 joined strings | Byte-oriented operations should avoid scanning Unicode scalars. | instructions | current | 52,585,165 |
| utf8 | 2048 joined strings | Byte-oriented operations should avoid scanning Unicode scalars. | instructions | lix | 75,456,381 |
| utf8 | 2048 joined strings | Byte-oriented operations should avoid scanning Unicode scalars. | instructions | nix | 73,308,143 |
| utf8 | 2048 joined strings | Byte-oriented operations should avoid scanning Unicode scalars. | instructions | previous | 238,016,838 |
| versions | 2048 comparisons | Comparing numeric runs without allocating substrings should reduce instructions. | instructions | current | 139,316,095 |
| versions | 2048 comparisons | Comparing numeric runs without allocating substrings should reduce instructions. | instructions | lix | 83,912,303 |
| versions | 2048 comparisons | Comparing numeric runs without allocating substrings should reduce instructions. | instructions | nix | 82,210,829 |
| versions | 2048 comparisons | Comparing numeric runs without allocating substrings should reduce instructions. | instructions | previous | 324,776,321 |
| with-scope | 4096 input items | A fallback scope search should add branches to the fold. | branches | current | 32,725,608 |
| with-scope | 4096 input items | A fallback scope search should add branches to the fold. | branches | lix | 14,437,566 |
| with-scope | 4096 input items | A fallback scope search should add branches to the fold. | branches | nix | 14,939,514 |
| with-scope | 4096 input items | A fallback scope search should add branches to the fold. | branches | previous | 77,997,298 |
| zipped | 2048 field pairs | Compact delayed two-argument calls should reduce misses per joined field. | L1-dcache-load-misses | current | 1,393,986 |
| zipped | 2048 field pairs | Compact delayed two-argument calls should reduce misses per joined field. | L1-dcache-load-misses | lix | 2,661,859 |
| zipped | 2048 field pairs | Compact delayed two-argument calls should reduce misses per joined field. | L1-dcache-load-misses | nix | 3,513,723 |
| zipped | 2048 field pairs | Compact delayed two-argument calls should reduce misses per joined field. | L1-dcache-load-misses | previous | 3,589,258 |
