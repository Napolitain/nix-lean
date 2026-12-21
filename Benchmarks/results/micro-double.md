# Micro observations on Linux

CPU 2 · 7 measured rounds · Intel(R) Core(TM) i3-9100T CPU @ 3.10GHz · perf version 7.3.9 · nix (Nix) 2.35.6

Times are median whole-command milliseconds. IQR gives the middle half of wall times. Memory and both PMU groups come from separate invocations. Counts are user-mode only. A measured difference alone does not establish a cause. Scale 2 uses one discarded round.

| Input | Engine | Runs | Wall | IQR | p95 | CPU | MiB | M instructions | IPC | L1D MPKI | LLC MPKI |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| arithmetic | current | 1 | 19.373 | 19.331–19.382 | 19.618 | 18.894 | 21.95 | 113.193 | 2.16 | 2.71 | 0.21 |
| arithmetic | lix | 1 | 27.787 | 27.143–28.487 | 37.648 | 26.854 | 28.79 | 84.394 | 1.43 | 30.51 | 0.76 |
| arithmetic | nix | 1 | 32.272 | 30.395–33.258 | 35.722 | 30.120 | 45.90 | 83.080 | 1.36 | 42.47 | 0.77 |
| arithmetic | previous | 1 | 64.111 | 62.777–68.262 | 112.655 | 62.518 | 86.58 | 298.627 | 1.66 | 8.60 | 0.28 |
| arithmetic | vm | 1 | 18.783 | 18.670–19.042 | 20.352 | 18.191 | 21.88 | 105.613 | 2.19 | 3.04 | 0.21 |
| attr-values | current | 1 | 39.834 | 38.935–40.182 | 40.762 | 38.458 | 22.11 | 210.954 | 1.78 | 4.70 | 0.20 |
| attr-values | lix | 1 | 30.832 | 30.134–35.375 | 47.545 | 29.950 | 30.00 | 98.044 | 1.52 | 28.67 | 0.65 |
| attr-values | nix | 1 | 32.905 | 31.900–36.211 | 42.008 | 31.343 | 47.05 | 91.764 | 1.42 | 38.71 | 0.60 |
| attr-values | previous | 1 | 85.611 | 83.610–88.013 | 92.893 | 82.833 | 86.55 | 396.387 | 1.59 | 8.22 | 0.27 |
| bits | current | 1 | 51.501 | 48.800–52.682 | 77.182 | 49.428 | 22.18 | 305.989 | 2.02 | 2.11 | 0.13 |
| bits | lix | 1 | 27.611 | 25.975–28.117 | 29.494 | 26.104 | 29.06 | 84.695 | 1.52 | 29.75 | 0.59 |
| bits | nix | 1 | 32.034 | 30.018–35.330 | 42.268 | 29.835 | 46.74 | 85.106 | 1.42 | 40.59 | 0.83 |
| bits | previous | 1 | 94.541 | 94.244–94.743 | 102.282 | 93.438 | 88.55 | 491.516 | 1.74 | 5.96 | 0.21 |
| closures-10000 | current | 1 | 93.993 | 91.378–105.844 | 119.144 | 92.596 | 26.19 | 635.614 | 2.10 | 3.12 | 0.16 |
| closures-10000 | lix | 1 | 30.826 | 28.956–33.248 | 38.371 | 29.779 | 30.94 | 102.607 | 1.65 | 24.98 | 0.44 |
| closures-10000 | nix | 1 | 33.883 | 32.650–34.172 | 34.837 | 32.467 | 48.36 | 104.368 | 1.55 | 33.51 | 0.67 |
| closures-10000 | previous | 1 | 141.057 | 134.535–144.584 | 153.149 | 137.086 | 92.64 | 821.047 | 1.92 | 5.04 | 0.22 |
| concat | current | 1 | 56.512 | 55.107–58.905 | 71.846 | 54.729 | 28.19 | 372.645 | 2.17 | 3.05 | 0.11 |
| concat | lix | 1 | 28.257 | 27.721–28.583 | 30.655 | 27.549 | 29.94 | 88.389 | 1.55 | 28.94 | 0.69 |
| concat | nix | 1 | 31.830 | 30.954–32.591 | 33.314 | 30.234 | 47.36 | 88.641 | 1.44 | 39.24 | 0.62 |
| concat | previous | 1 | 97.228 | 96.216–98.046 | 98.860 | 96.260 | 90.55 | 558.081 | 1.90 | 5.94 | 0.21 |
| context-union | current | 1 | 27.724 | 27.223–28.544 | 39.413 | 27.147 | 22.11 | 163.829 | 2.03 | 3.84 | 0.14 |
| context-union | lix | 1 | 34.109 | 33.145–34.186 | 34.401 | 33.368 | 29.91 | 134.028 | 1.78 | 19.27 | 0.41 |
| context-union | nix | 1 | 36.652 | 36.417–36.944 | 37.188 | 35.677 | 47.34 | 133.831 | 1.62 | 26.99 | 0.49 |
| context-union | previous | 1 | 71.181 | 69.892–73.619 | 74.879 | 70.393 | 86.55 | 349.329 | 1.65 | 8.17 | 0.24 |
| dead-arms | current | 1 | 16.577 | 16.280–17.402 | 22.520 | 16.152 | 20.11 | 90.459 | 2.09 | 3.06 | 0.17 |
| dead-arms | lix | 1 | 28.744 | 28.113–29.625 | 31.553 | 26.975 | 28.54 | 82.549 | 1.48 | 30.91 | 0.78 |
| dead-arms | nix | 1 | 30.099 | 29.268–36.720 | 47.019 | 28.894 | 47.89 | 79.041 | 1.36 | 43.68 | 0.75 |
| dead-arms | previous | 1 | 62.146 | 59.382–63.520 | 64.283 | 60.111 | 84.60 | 275.899 | 1.62 | 9.19 | 0.30 |
| dead-arms | vm | 1 | 16.581 | 16.253–16.930 | 17.918 | 15.870 | 19.90 | 87.067 | 2.07 | 3.34 | 0.20 |
| decode | current | 1 | 13.271 | 12.845–13.365 | 13.674 | 12.571 | 20.14 | 62.310 | 2.01 | 4.14 | 0.26 |
| decode | lix | 1 | 26.391 | 25.934–26.861 | 27.870 | 25.536 | 28.44 | 77.918 | 1.44 | 32.56 | 0.66 |
| decode | nix | 1 | 29.211 | 28.798–30.587 | 31.115 | 28.596 | 48.08 | 76.628 | 1.30 | 45.21 | 0.86 |
| decode | previous | 1 | 58.660 | 57.558–59.943 | 73.714 | 57.834 | 84.60 | 247.735 | 1.57 | 10.16 | 0.25 |
| deep-seq | current | 1 | 160.149 | 158.036–164.361 | 167.692 | 159.163 | 26.11 | 877.735 | 1.67 | 8.33 | 0.14 |
| deep-seq | lix | 1 | 349.758 | 346.125–353.390 | 365.334 | 342.902 | 31.33 | 2545.076 | 2.26 | 2.95 | 0.07 |
| deep-seq | nix | 1 | 285.479 | 279.122–299.253 | 330.871 | 278.182 | 53.77 | 1870.043 | 2.14 | 6.81 | 0.17 |
| deep-seq | previous | 1 | 215.847 | 212.809–219.812 | 222.084 | 209.933 | 90.64 | 1063.317 | 1.57 | 8.89 | 0.18 |
| division | current | 1 | 42.787 | 41.702–43.571 | 55.263 | 41.918 | 22.10 | 273.455 | 2.13 | 2.32 | 0.11 |
| division | lix | 1 | 28.242 | 27.269–28.323 | 28.653 | 26.726 | 29.19 | 89.056 | 1.54 | 28.40 | 0.66 |
| division | nix | 1 | 31.745 | 30.786–33.420 | 38.280 | 30.257 | 46.86 | 90.274 | 1.44 | 38.23 | 0.68 |
| division | previous | 1 | 87.029 | 85.537–87.570 | 94.019 | 85.937 | 86.56 | 458.891 | 1.80 | 6.22 | 0.22 |
| dynamic | current | 1 | 86.358 | 85.604–89.084 | 90.848 | 85.370 | 26.11 | 462.344 | 1.68 | 6.62 | 0.15 |
| dynamic | lix | 1 | 33.363 | 33.207–33.415 | 34.140 | 32.696 | 30.91 | 115.172 | 1.56 | 23.85 | 0.60 |
| dynamic | nix | 1 | 33.551 | 32.898–43.244 | 50.380 | 32.867 | 47.86 | 108.372 | 1.52 | 33.17 | 0.59 |
| dynamic | previous | 1 | 138.822 | 132.591–174.599 | 223.290 | 132.073 | 88.55 | 647.779 | 1.54 | 8.05 | 0.18 |
| encode | current | 1 | 13.327 | 13.194–13.828 | 20.460 | 12.783 | 20.10 | 49.528 | 1.58 | 5.53 | 0.27 |
| encode | lix | 1 | 27.699 | 26.814–27.949 | 29.013 | 26.512 | 28.75 | 82.485 | 1.45 | 30.66 | 0.55 |
| encode | nix | 1 | 29.648 | 29.168–30.165 | 30.713 | 28.589 | 48.03 | 76.499 | 1.32 | 45.06 | 0.82 |
| encode | previous | 1 | 58.389 | 57.810–58.982 | 59.757 | 57.266 | 84.55 | 236.363 | 1.50 | 10.80 | 0.37 |
| fallback | current | 1 | 68.704 | 68.010–69.628 | 72.179 | 67.768 | 22.18 | 414.031 | 1.88 | 2.32 | 0.11 |
| fallback | lix | 1 | 28.626 | 28.539–29.364 | 31.730 | 27.610 | 29.56 | 87.892 | 1.53 | 28.97 | 0.61 |
| fallback | nix | 1 | 31.513 | 30.958–32.190 | 33.428 | 30.582 | 47.47 | 89.416 | 1.44 | 39.01 | 0.73 |
| fallback | previous | 1 | 112.380 | 111.491–114.512 | 121.170 | 111.289 | 86.55 | 599.469 | 1.69 | 5.37 | 0.17 |
| filter | current | 1 | 49.857 | 48.860–50.794 | 54.250 | 48.531 | 20.10 | 312.136 | 2.08 | 2.24 | 0.12 |
| filter | lix | 1 | 27.219 | 26.896–27.794 | 28.502 | 26.164 | 29.06 | 86.106 | 1.52 | 29.43 | 0.64 |
| filter | nix | 1 | 30.718 | 30.564–31.981 | 42.806 | 29.928 | 46.74 | 86.825 | 1.39 | 39.81 | 0.64 |
| filter | previous | 1 | 98.019 | 93.313–106.038 | 186.895 | 95.993 | 88.55 | 497.666 | 1.77 | 5.78 | 0.20 |
| float | current | 1 | 60.949 | 59.895–71.404 | 85.641 | 59.904 | 24.22 | 368.063 | 1.93 | 3.68 | 0.11 |
| float | lix | 1 | 28.925 | 28.451–28.999 | 29.308 | 28.047 | 29.62 | 94.252 | 1.55 | 27.03 | 0.63 |
| float | nix | 1 | 31.819 | 30.747–34.366 | 36.862 | 31.101 | 46.99 | 94.286 | 1.45 | 36.74 | 0.59 |
| float | previous | 1 | 109.080 | 108.651–111.137 | 119.610 | 107.059 | 86.67 | 553.593 | 1.69 | 6.64 | 0.19 |
| fold | current | 1 | 31.429 | 31.047–37.295 | 58.223 | 30.039 | 22.10 | 189.347 | 2.14 | 2.05 | 0.15 |
| fold | lix | 1 | 27.030 | 26.413–28.207 | 29.763 | 25.954 | 29.06 | 78.577 | 1.43 | 32.07 | 0.71 |
| fold | nix | 1 | 29.814 | 28.828–30.558 | 31.135 | 28.200 | 46.74 | 78.130 | 1.35 | 44.05 | 0.70 |
| fold | previous | 1 | 75.935 | 73.404–78.935 | 100.513 | 74.885 | 86.55 | 374.780 | 1.74 | 7.09 | 0.24 |
| forward-refs | current | 1 | 10.612 | 10.472–12.419 | 14.651 | 10.092 | 17.98 | 39.865 | 1.76 | 6.35 | 0.32 |
| forward-refs | lix | 1 | 25.880 | 25.168–26.659 | 28.894 | 24.993 | 28.38 | 74.139 | 1.36 | 34.10 | 0.63 |
| forward-refs | nix | 1 | 29.731 | 28.664–30.520 | 30.615 | 28.509 | 45.94 | 71.666 | 1.24 | 48.06 | 0.95 |
| forward-refs | previous | 1 | 55.073 | 54.388–57.789 | 59.415 | 54.169 | 82.56 | 225.304 | 1.51 | 11.18 | 0.30 |
| forward-refs | vm | 1 | 12.870 | 12.706–13.067 | 13.254 | 12.256 | 17.86 | 60.706 | 1.99 | 9.66 | 0.20 |
| functions | current | 1 | 21.339 | 21.202–21.791 | 23.512 | 20.728 | 20.11 | 126.684 | 2.15 | 2.93 | 0.22 |
| functions | lix | 1 | 28.468 | 27.792–39.507 | 48.770 | 27.827 | 28.79 | 87.460 | 1.46 | 29.20 | 0.65 |
| functions | nix | 1 | 31.138 | 30.508–31.531 | 62.228 | 30.272 | 47.96 | 83.672 | 1.33 | 41.40 | 0.85 |
| functions | previous | 1 | 68.423 | 67.126–70.403 | 75.089 | 65.870 | 84.60 | 312.130 | 1.65 | 8.42 | 0.30 |
| functions | vm | 1 | 20.937 | 20.603–21.196 | 21.278 | 20.425 | 19.98 | 123.383 | 2.17 | 3.47 | 0.20 |
| independent | current | 1 | 146.850 | 144.819–149.437 | 153.263 | 145.772 | 26.11 | 1015.069 | 2.07 | 2.62 | 0.12 |
| independent | lix | 1 | 32.208 | 31.453–32.801 | 41.181 | 30.667 | 31.69 | 113.134 | 1.76 | 22.94 | 0.47 |
| independent | nix | 1 | 35.012 | 34.932–35.668 | 36.465 | 34.287 | 49.36 | 117.966 | 1.65 | 29.95 | 0.57 |
| independent | previous | 1 | 203.125 | 198.440–212.088 | 245.273 | 194.248 | 88.64 | 1200.505 | 1.94 | 4.06 | 0.16 |
| interpolate | current | 1 | 40.998 | 39.858–43.310 | 52.219 | 40.084 | 22.10 | 250.534 | 2.08 | 4.76 | 0.18 |
| interpolate | lix | 1 | 29.467 | 29.136–30.005 | 47.661 | 28.517 | 29.94 | 92.457 | 1.52 | 27.90 | 0.55 |
| interpolate | nix | 1 | 32.606 | 32.072–32.954 | 33.339 | 31.171 | 49.14 | 90.563 | 1.41 | 38.45 | 0.75 |
| interpolate | previous | 1 | 85.716 | 84.024–88.344 | 95.341 | 84.358 | 88.55 | 435.971 | 1.75 | 7.87 | 0.25 |
| lazy-spine | current | 1 | 8.277 | 8.194–8.368 | 8.471 | 7.867 | 20.04 | 25.109 | 1.63 | 6.85 | 0.60 |
| lazy-spine | lix | 1 | 25.672 | 24.901–26.799 | 28.089 | 24.933 | 28.56 | 70.999 | 1.34 | 35.35 | 0.80 |
| lazy-spine | nix | 1 | 28.157 | 28.127–28.398 | 31.152 | 27.493 | 46.24 | 69.608 | 1.25 | 48.73 | 0.90 |
| lazy-spine | previous | 1 | 52.474 | 52.341–52.845 | 55.042 | 51.753 | 86.54 | 210.548 | 1.46 | 11.60 | 0.33 |
| literal | current | 1 | 6.301 | 6.025–6.572 | 6.922 | 5.861 | 15.91 | 9.487 | 1.02 | 11.89 | 0.95 |
| literal | lix | 1 | 25.666 | 25.125–25.887 | 41.657 | 24.532 | 28.10 | 70.521 | 1.33 | 35.42 | 0.77 |
| literal | nix | 1 | 28.124 | 27.376–28.822 | 30.372 | 27.372 | 45.80 | 68.483 | 1.22 | 49.30 | 0.87 |
| literal | previous | 1 | 51.506 | 50.087–52.291 | 94.411 | 49.450 | 80.32 | 194.922 | 1.43 | 12.20 | 0.36 |
| literal | vm | 1 | 6.114 | 6.042–6.245 | 6.388 | 5.709 | 15.82 | 9.473 | 1.05 | 11.86 | 0.91 |
| map | current | 1 | 43.363 | 42.716–46.778 | 51.442 | 41.975 | 22.18 | 280.699 | 2.21 | 2.09 | 0.11 |
| map | lix | 1 | 27.711 | 27.252–29.380 | 30.927 | 27.016 | 29.56 | 82.970 | 1.47 | 30.59 | 0.65 |
| map | nix | 1 | 32.646 | 31.833–34.888 | 44.445 | 30.408 | 47.11 | 83.088 | 1.36 | 41.62 | 0.80 |
| map | previous | 1 | 88.002 | 86.764–91.212 | 96.471 | 86.754 | 88.64 | 466.136 | 1.81 | 6.12 | 0.21 |
| map-filter | current | 1 | 186.606 | 183.745–187.732 | 192.537 | 185.009 | 28.10 | 1348.335 | 2.22 | 2.55 | 0.13 |
| map-filter | lix | 1 | 38.341 | 37.330–38.934 | 40.355 | 36.856 | 33.94 | 153.880 | 1.87 | 17.34 | 0.37 |
| map-filter | nix | 1 | 41.819 | 39.949–42.978 | 44.447 | 41.057 | 51.12 | 164.819 | 1.83 | 21.75 | 0.34 |
| map-filter | previous | 1 | 244.548 | 232.371–250.127 | 256.303 | 231.491 | 92.55 | 1533.777 | 2.06 | 3.65 | 0.16 |
| mapped | current | 1 | 47.142 | 45.714–47.973 | 49.477 | 46.541 | 24.19 | 266.224 | 1.87 | 4.83 | 0.22 |
| mapped | lix | 1 | 30.480 | 30.118–30.524 | 31.710 | 29.349 | 30.12 | 96.931 | 1.52 | 27.93 | 0.66 |
| mapped | nix | 1 | 32.207 | 32.051–33.100 | 34.525 | 31.405 | 47.30 | 93.433 | 1.44 | 38.02 | 0.66 |
| mapped | previous | 1 | 91.607 | 89.821–92.218 | 122.827 | 89.783 | 88.67 | 451.696 | 1.65 | 7.68 | 0.27 |
| mapped-spine | current | 1 | 33.894 | 32.941–35.169 | 58.043 | 32.981 | 24.24 | 166.920 | 1.70 | 7.18 | 0.34 |
| mapped-spine | lix | 1 | 31.856 | 30.360–32.198 | 32.429 | 29.903 | 30.00 | 95.862 | 1.45 | 29.58 | 0.60 |
| mapped-spine | nix | 1 | 32.849 | 31.322–33.292 | 40.870 | 30.817 | 47.05 | 87.748 | 1.41 | 40.22 | 0.72 |
| mapped-spine | previous | 1 | 78.693 | 77.847–83.245 | 116.990 | 77.748 | 88.62 | 352.359 | 1.55 | 9.62 | 0.34 |
| merge | current | 1 | 115.323 | 115.057–115.776 | 116.430 | 114.044 | 24.19 | 689.387 | 1.89 | 2.12 | 0.12 |
| merge | lix | 1 | 32.088 | 31.408–33.523 | 52.670 | 31.344 | 32.69 | 107.680 | 1.64 | 24.47 | 0.55 |
| merge | nix | 1 | 38.351 | 36.567–45.868 | 57.963 | 36.058 | 49.99 | 120.892 | 1.60 | 29.45 | 0.47 |
| merge | previous | 1 | 161.146 | 157.250–162.664 | 163.269 | 159.589 | 88.55 | 874.822 | 1.75 | 4.36 | 0.17 |
| parse-comments | current | 1 | 10.957 | 10.749–11.078 | 12.068 | 10.159 | 20.04 | 45.604 | 1.99 | 3.64 | 0.28 |
| parse-comments | lix | 1 | 26.014 | 25.609–26.294 | 26.881 | 25.164 | 28.44 | 73.207 | 1.42 | 34.76 | 0.77 |
| parse-comments | nix | 1 | 30.117 | 29.302–35.441 | 50.728 | 28.188 | 46.02 | 72.124 | 1.25 | 48.09 | 0.84 |
| parse-comments | previous | 1 | 55.036 | 54.130–67.604 | 83.716 | 54.237 | 84.61 | 231.039 | 1.52 | 10.53 | 0.33 |
| parse-integers | current | 1 | 9.307 | 8.783–9.320 | 12.655 | 8.886 | 17.99 | 34.804 | 1.85 | 4.56 | 0.32 |
| parse-integers | lix | 1 | 25.738 | 25.027–26.052 | 39.409 | 24.545 | 28.31 | 72.891 | 1.42 | 34.18 | 0.79 |
| parse-integers | nix | 1 | 28.269 | 27.920–28.865 | 35.348 | 27.663 | 46.00 | 71.619 | 1.31 | 47.69 | 0.86 |
| parse-integers | previous | 1 | 53.972 | 52.770–56.495 | 59.066 | 52.845 | 82.51 | 220.237 | 1.52 | 11.04 | 0.31 |
| parse-list | current | 1 | 33.119 | 32.848–33.875 | 37.749 | 32.522 | 24.18 | 207.855 | 2.16 | 2.59 | 0.22 |
| parse-list | lix | 1 | 29.189 | 28.782–32.023 | 33.168 | 28.556 | 29.31 | 92.035 | 1.48 | 28.12 | 0.63 |
| parse-list | nix | 1 | 32.414 | 30.855–35.529 | 42.892 | 31.440 | 48.04 | 94.398 | 1.45 | 37.69 | 0.66 |
| parse-list | previous | 1 | 78.762 | 77.368–79.961 | 80.388 | 76.573 | 90.61 | 393.310 | 1.75 | 7.07 | 0.23 |
| parse-strings | current | 1 | 21.313 | 20.513–21.750 | 23.270 | 20.299 | 22.15 | 120.503 | 2.13 | 2.79 | 0.25 |
| parse-strings | lix | 1 | 28.608 | 28.294–29.204 | 29.747 | 27.496 | 29.19 | 88.204 | 1.48 | 29.03 | 0.65 |
| parse-strings | nix | 1 | 30.982 | 30.240–31.596 | 32.966 | 29.870 | 48.02 | 85.871 | 1.42 | 41.03 | 0.74 |
| parse-strings | previous | 1 | 64.658 | 64.440–65.994 | 69.978 | 63.823 | 88.59 | 305.941 | 1.65 | 8.49 | 0.28 |
| pattern | current | 1 | 79.014 | 76.161–79.875 | 90.114 | 76.708 | 24.11 | 466.839 | 1.87 | 4.94 | 0.18 |
| pattern | lix | 1 | 29.565 | 29.142–30.522 | 39.151 | 28.696 | 30.31 | 95.717 | 1.57 | 26.95 | 0.59 |
| pattern | nix | 1 | 32.410 | 32.302–32.650 | 32.866 | 31.672 | 47.99 | 95.768 | 1.49 | 36.60 | 0.63 |
| pattern | previous | 1 | 124.688 | 121.377–131.724 | 172.451 | 122.582 | 88.64 | 652.275 | 1.72 | 6.84 | 0.21 |
| recursion | current | 1 | 66.881 | 65.087–67.953 | 68.207 | 66.112 | 20.12 | 443.526 | 2.12 | 3.83 | 0.11 |
| recursion | lix | 1 | 29.838 | 28.550–31.034 | 33.345 | 28.882 | 28.94 | 96.482 | 1.58 | 32.46 | 0.54 |
| recursion | nix | 1 | 31.503 | 30.647–32.246 | 37.274 | 30.792 | 46.74 | 97.704 | 1.49 | 42.94 | 0.70 |
| recursion | previous | 1 | 115.468 | 113.351–118.150 | 152.160 | 112.653 | 84.65 | 628.966 | 1.80 | 6.32 | 0.14 |
| recursive-set | current | 1 | 62.496 | 61.970–63.211 | 63.476 | 61.371 | 24.19 | 389.730 | 1.98 | 2.63 | 0.11 |
| recursive-set | lix | 1 | 28.976 | 28.352–29.430 | 43.952 | 28.181 | 30.06 | 88.133 | 1.51 | 29.06 | 0.60 |
| recursive-set | nix | 1 | 31.559 | 31.181–32.067 | 34.098 | 30.722 | 47.86 | 89.820 | 1.44 | 38.86 | 0.68 |
| recursive-set | previous | 1 | 108.651 | 105.873–109.231 | 111.452 | 105.113 | 86.55 | 575.168 | 1.77 | 5.55 | 0.19 |
| regex | current | 1 | 41.971 | 41.402–42.637 | 44.882 | 40.862 | 18.22 | 209.283 | 1.66 | 5.30 | 0.08 |
| regex | lix | 1 | 27.738 | 27.169–28.766 | 48.984 | 27.085 | 28.62 | 82.306 | 1.48 | 31.17 | 0.76 |
| regex | nix | 1 | 29.942 | 28.797–32.236 | 34.642 | 29.233 | 46.18 | 80.262 | 1.36 | 43.80 | 0.66 |
| regex | previous | 1 | 87.418 | 84.440–91.317 | 95.074 | 83.766 | 82.68 | 394.751 | 1.54 | 8.53 | 0.19 |
| replace | current | 1 | 25.221 | 25.062–25.977 | 33.966 | 24.674 | 22.10 | 146.761 | 2.09 | 3.08 | 0.15 |
| replace | lix | 1 | 28.103 | 27.042–28.694 | 29.119 | 26.716 | 28.94 | 83.133 | 1.53 | 30.49 | 0.62 |
| replace | nix | 1 | 29.655 | 29.265–30.481 | 32.396 | 28.788 | 48.39 | 81.467 | 1.37 | 42.45 | 0.79 |
| replace | previous | 1 | 69.321 | 68.246–81.406 | 105.818 | 67.927 | 86.56 | 332.226 | 1.67 | 8.11 | 0.23 |
| reused-keys | current | 1 | 250.417 | 244.296–257.741 | 283.923 | 245.085 | 28.19 | 1600.791 | 2.02 | 3.96 | 0.18 |
| reused-keys | lix | 1 | 47.363 | 46.473–47.907 | 52.602 | 46.568 | 35.00 | 211.439 | 1.92 | 19.72 | 0.38 |
| reused-keys | nix | 1 | 49.772 | 49.141–50.939 | 55.083 | 48.504 | 51.30 | 223.233 | 1.94 | 17.78 | 0.30 |
| reused-keys | previous | 1 | 292.859 | 283.988–297.908 | 351.545 | 287.689 | 92.62 | 1785.969 | 1.93 | 4.69 | 0.18 |
| scalar-strings | current | 1 | 19.658 | 19.127–19.795 | 20.002 | 19.125 | 20.02 | 108.790 | 2.11 | 3.11 | 0.21 |
| scalar-strings | lix | 1 | 26.973 | 26.838–27.945 | 28.397 | 26.299 | 28.60 | 83.702 | 1.40 | 30.23 | 0.72 |
| scalar-strings | nix | 1 | 29.752 | 29.538–31.544 | 34.608 | 29.149 | 47.90 | 81.065 | 1.39 | 42.44 | 0.85 |
| scalar-strings | previous | 1 | 63.803 | 61.896–67.497 | 71.088 | 62.822 | 84.60 | 294.228 | 1.66 | 8.84 | 0.30 |
| scalar-strings | vm | 1 | 19.244 | 18.931–19.559 | 31.716 | 18.590 | 19.90 | 108.378 | 2.13 | 3.69 | 0.19 |
| selection | current | 1 | 89.074 | 86.868–93.037 | 103.058 | 86.703 | 24.19 | 604.157 | 2.15 | 1.60 | 0.11 |
| selection | lix | 1 | 29.134 | 28.948–29.659 | 30.177 | 28.532 | 30.31 | 99.480 | 1.60 | 25.89 | 0.58 |
| selection | nix | 1 | 32.890 | 32.684–33.945 | 35.540 | 31.988 | 47.99 | 103.791 | 1.56 | 33.75 | 0.69 |
| selection | previous | 1 | 133.846 | 131.841–134.702 | 143.025 | 132.245 | 88.55 | 789.591 | 1.92 | 4.05 | 0.13 |
| short-circuit | current | 1 | 25.799 | 25.032–27.628 | 29.039 | 24.558 | 22.06 | 153.638 | 2.18 | 2.85 | 0.21 |
| short-circuit | lix | 1 | 27.966 | 27.497–28.499 | 29.286 | 27.040 | 28.72 | 91.313 | 1.47 | 28.13 | 0.72 |
| short-circuit | nix | 1 | 30.007 | 29.921–30.372 | 31.913 | 29.329 | 45.91 | 86.798 | 1.45 | 40.53 | 0.67 |
| short-circuit | previous | 1 | 71.196 | 70.772–72.671 | 75.087 | 69.223 | 88.64 | 339.096 | 1.73 | 7.95 | 0.25 |
| short-circuit | vm | 1 | 24.682 | 24.611–25.145 | 25.326 | 24.050 | 21.93 | 149.989 | 2.20 | 3.07 | 0.18 |
| sort | current | 1 | 45.387 | 44.022–46.084 | 48.718 | 44.381 | 22.17 | 290.531 | 2.09 | 2.62 | 0.13 |
| sort | lix | 1 | 27.266 | 26.813–28.477 | 29.641 | 26.415 | 28.56 | 83.220 | 1.50 | 30.31 | 0.64 |
| sort | nix | 1 | 30.530 | 29.968–41.343 | 59.277 | 29.494 | 48.20 | 81.342 | 1.34 | 42.48 | 0.80 |
| sort | previous | 1 | 89.623 | 86.813–93.904 | 101.336 | 88.705 | 86.60 | 475.967 | 1.74 | 6.40 | 0.23 |
| sparse-intersection | current | 1 | 108.721 | 107.149–110.705 | 112.821 | 107.829 | 28.11 | 603.268 | 1.74 | 6.75 | 0.30 |
| sparse-intersection | lix | 1 | 40.743 | 39.447–40.942 | 46.525 | 39.794 | 32.41 | 141.513 | 1.60 | 21.37 | 0.67 |
| sparse-intersection | nix | 1 | 38.507 | 37.506–41.377 | 45.950 | 37.041 | 49.18 | 125.966 | 1.55 | 29.31 | 0.57 |
| sparse-intersection | previous | 1 | 152.522 | 150.957–156.717 | 168.068 | 151.170 | 92.56 | 788.779 | 1.66 | 7.89 | 0.31 |
| thunks | current | 1 | 140.138 | 135.720–144.567 | 170.702 | 131.664 | 28.11 | 881.660 | 2.05 | 3.59 | 0.15 |
| thunks | lix | 1 | 31.847 | 30.775–32.217 | 32.789 | 31.137 | 31.69 | 107.093 | 1.68 | 24.34 | 0.59 |
| thunks | nix | 1 | 35.147 | 34.717–35.352 | 35.501 | 34.028 | 49.36 | 111.886 | 1.58 | 31.48 | 0.47 |
| thunks | previous | 1 | 179.228 | 176.903–189.602 | 208.840 | 176.860 | 92.55 | 1067.097 | 1.89 | 4.99 | 0.17 |
| try-eval | current | 1 | 101.503 | 98.209–103.106 | 103.820 | 98.294 | 26.10 | 558.907 | 1.75 | 6.54 | 0.12 |
| try-eval | lix | 1 | 104.249 | 101.695–113.335 | 138.733 | 101.210 | 30.20 | 656.579 | 2.18 | 5.68 | 0.14 |
| try-eval | nix | 1 | 89.525 | 88.320–91.715 | 119.734 | 87.170 | 54.46 | 495.896 | 1.99 | 11.71 | 0.19 |
| try-eval | previous | 1 | 147.423 | 144.609–162.018 | 166.471 | 143.446 | 88.55 | 744.429 | 1.67 | 7.71 | 0.17 |
| utf8 | current | 1 | 18.703 | 18.348–18.850 | 19.240 | 18.154 | 22.10 | 95.419 | 1.88 | 4.16 | 0.21 |
| utf8 | lix | 1 | 27.348 | 26.981–27.651 | 33.532 | 26.640 | 28.88 | 80.394 | 1.45 | 31.54 | 0.67 |
| utf8 | nix | 1 | 29.903 | 29.171–32.482 | 53.483 | 28.595 | 46.24 | 78.111 | 1.31 | 44.24 | 0.85 |
| utf8 | previous | 1 | 64.066 | 62.008–65.214 | 96.447 | 63.161 | 86.64 | 280.855 | 1.55 | 9.47 | 0.29 |
| versions | current | 1 | 51.443 | 50.166–54.149 | 69.035 | 49.198 | 22.18 | 269.527 | 1.78 | 6.46 | 0.09 |
| versions | lix | 1 | 29.955 | 29.179–35.626 | 41.997 | 28.650 | 29.07 | 97.835 | 1.59 | 26.06 | 0.51 |
| versions | nix | 1 | 31.197 | 30.845–31.833 | 33.638 | 30.564 | 46.72 | 96.446 | 1.47 | 36.09 | 0.61 |
| versions | previous | 1 | 97.011 | 95.314–98.964 | 100.249 | 94.627 | 86.64 | 455.009 | 1.60 | 8.78 | 0.22 |
| with-scope | current | 1 | 52.741 | 52.467–57.293 | 69.966 | 51.940 | 24.10 | 310.311 | 1.91 | 4.41 | 0.19 |
| with-scope | lix | 1 | 27.910 | 27.733–29.717 | 38.967 | 27.101 | 29.81 | 85.078 | 1.50 | 30.00 | 0.63 |
| with-scope | nix | 1 | 31.001 | 30.699–31.972 | 38.867 | 30.302 | 47.74 | 86.166 | 1.39 | 40.38 | 0.76 |
| with-scope | previous | 1 | 97.089 | 95.560–97.580 | 104.924 | 95.475 | 90.64 | 495.751 | 1.72 | 7.34 | 0.25 |
| zipped | current | 1 | 68.209 | 66.067–71.883 | 77.843 | 67.361 | 24.25 | 412.027 | 1.92 | 5.92 | 0.21 |
| zipped | lix | 1 | 31.752 | 31.533–38.282 | 53.519 | 31.082 | 30.38 | 108.246 | 1.54 | 25.16 | 0.57 |
| zipped | nix | 1 | 34.694 | 34.353–35.968 | 58.774 | 33.672 | 47.55 | 105.091 | 1.44 | 34.06 | 0.61 |
| zipped | previous | 1 | 113.455 | 113.057–118.291 | 139.907 | 112.469 | 88.62 | 597.550 | 1.72 | 7.71 | 0.25 |

## Hypotheses and counts

Predictions are recorded with the inputs. Some concern future changes. The metric columns show whole-command medians. A cost per operation would also include process startup, parsing and output. Units describe the source workload.

| Input | Units per run | Hypothesis | Event | Engine | Count |
|---|---|---|---|---|---:|
| arithmetic | 1024 terms | VM constant folding should reduce executed instructions in repeated runs. | instructions | current | 113,193,183 |
| arithmetic | 1024 terms | VM constant folding should reduce executed instructions in repeated runs. | instructions | lix | 84,393,897 |
| arithmetic | 1024 terms | VM constant folding should reduce executed instructions in repeated runs. | instructions | nix | 83,080,226 |
| arithmetic | 1024 terms | VM constant folding should reduce executed instructions in repeated runs. | instructions | previous | 298,627,411 |
| arithmetic | 1024 terms | VM constant folding should reduce executed instructions in repeated runs. | instructions | vm | 105,613,006 |
| attr-values | 4096 fields | Removing the mapAttrs callback should reduce work relative to the mapped case. | instructions | current | 210,954,424 |
| attr-values | 4096 fields | Removing the mapAttrs callback should reduce work relative to the mapped case. | instructions | lix | 98,044,010 |
| attr-values | 4096 fields | Removing the mapAttrs callback should reduce work relative to the mapped case. | instructions | nix | 91,764,320 |
| attr-values | 4096 fields | Removing the mapAttrs callback should reduce work relative to the mapped case. | instructions | previous | 396,387,433 |
| bits | 8192 input items | Specializing integer-only operations should save conversions per element. | instructions | current | 305,988,904 |
| bits | 8192 input items | Specializing integer-only operations should save conversions per element. | instructions | lix | 84,694,955 |
| bits | 8192 input items | Specializing integer-only operations should save conversions per element. | instructions | nix | 85,105,759 |
| bits | 8192 input items | Specializing integer-only operations should save conversions per element. | instructions | previous | 491,515,661 |
| closures-10000 | 20000 closures | Keeping captured arguments near their closures should reduce cache misses. | L1-dcache-load-misses | current | 1,981,628 |
| closures-10000 | 20000 closures | Keeping captured arguments near their closures should reduce cache misses. | L1-dcache-load-misses | lix | 2,563,295 |
| closures-10000 | 20000 closures | Keeping captured arguments near their closures should reduce cache misses. | L1-dcache-load-misses | nix | 3,497,866 |
| closures-10000 | 20000 closures | Keeping captured arguments near their closures should reduce cache misses. | L1-dcache-load-misses | previous | 4,134,966 |
| concat | 8192 lists | Reserving a contiguous result array should reduce misses per joined list. | L1-dcache-load-misses | current | 1,135,422 |
| concat | 8192 lists | Reserving a contiguous result array should reduce misses per joined list. | L1-dcache-load-misses | lix | 2,557,767 |
| concat | 8192 lists | Reserving a contiguous result array should reduce misses per joined list. | L1-dcache-load-misses | nix | 3,477,934 |
| concat | 8192 lists | Reserving a contiguous result array should reduce misses per joined list. | L1-dcache-load-misses | previous | 3,315,670 |
| context-union | 4096 contextual strings | Merging repeated dependencies once should save work per contextual string. | instructions | current | 163,829,428 |
| context-union | 4096 contextual strings | Merging repeated dependencies once should save work per contextual string. | instructions | lix | 134,027,930 |
| context-union | 4096 contextual strings | Merging repeated dependencies once should save work per contextual string. | instructions | nix | 133,830,553 |
| context-union | 4096 contextual strings | Merging repeated dependencies once should save work per contextual string. | instructions | previous | 349,328,872 |
| dead-arms | 512 conditionals | Pruning constant branches should save VM dispatches with fixed inputs. | instructions | current | 90,458,943 |
| dead-arms | 512 conditionals | Pruning constant branches should save VM dispatches with fixed inputs. | instructions | lix | 82,548,817 |
| dead-arms | 512 conditionals | Pruning constant branches should save VM dispatches with fixed inputs. | instructions | nix | 79,041,124 |
| dead-arms | 512 conditionals | Pruning constant branches should save VM dispatches with fixed inputs. | instructions | previous | 275,898,765 |
| dead-arms | 512 conditionals | Pruning constant branches should save VM dispatches with fixed inputs. | instructions | vm | 87,067,461 |
| decode | 1024 records | Scanning numeric tokens once should lower work per decoded record. | instructions | current | 62,309,964 |
| decode | 1024 records | Scanning numeric tokens once should lower work per decoded record. | instructions | lix | 77,918,278 |
| decode | 1024 records | Scanning numeric tokens once should lower work per decoded record. | instructions | nix | 76,627,860 |
| decode | 1024 records | Scanning numeric tokens once should lower work per decoded record. | instructions | previous | 247,735,106 |
| deep-seq | 8192 input items | Traversing nested fields should cause more misses than shallow tryEval. | L1-dcache-load-misses | current | 7,312,734 |
| deep-seq | 8192 input items | Traversing nested fields should cause more misses than shallow tryEval. | L1-dcache-load-misses | lix | 7,511,185 |
| deep-seq | 8192 input items | Traversing nested fields should cause more misses than shallow tryEval. | L1-dcache-load-misses | nix | 12,730,911 |
| deep-seq | 8192 input items | Traversing nested fields should cause more misses than shallow tryEval. | L1-dcache-load-misses | previous | 9,450,569 |
| division | 8192 input items | Signed quotient checks should increase cycles above the plain fold. | cycles | current | 128,332,137 |
| division | 8192 input items | Signed quotient checks should increase cycles above the plain fold. | cycles | lix | 57,654,929 |
| division | 8192 input items | Signed quotient checks should increase cycles above the plain fold. | cycles | nix | 62,537,412 |
| division | 8192 input items | Signed quotient checks should increase cycles above the plain fold. | cycles | previous | 254,760,810 |
| dynamic | 8192 input items | Reusing the computed key should reduce comparisons in dynamic selection. | instructions | current | 462,343,708 |
| dynamic | 8192 input items | Reusing the computed key should reduce comparisons in dynamic selection. | instructions | lix | 115,171,535 |
| dynamic | 8192 input items | Reusing the computed key should reduce comparisons in dynamic selection. | instructions | nix | 108,372,429 |
| dynamic | 8192 input items | Reusing the computed key should reduce comparisons in dynamic selection. | instructions | previous | 647,779,280 |
| encode | 1024 records | A direct encoder should save intermediate allocations per serialized record. | instructions | current | 49,527,794 |
| encode | 1024 records | A direct encoder should save intermediate allocations per serialized record. | instructions | lix | 82,484,704 |
| encode | 1024 records | A direct encoder should save intermediate allocations per serialized record. | instructions | nix | 76,499,496 |
| encode | 1024 records | A direct encoder should save intermediate allocations per serialized record. | instructions | previous | 236,363,066 |
| fallback | 8192 input items | Repeated predictable misses should scale better than mixed hits and misses. | branch-misses | current | 299,214 |
| fallback | 8192 input items | Repeated predictable misses should scale better than mixed hits and misses. | branch-misses | lix | 298,298 |
| fallback | 8192 input items | Repeated predictable misses should scale better than mixed hits and misses. | branch-misses | nix | 316,832 |
| fallback | 8192 input items | Repeated predictable misses should scale better than mixed hits and misses. | branch-misses | previous | 1,423,936 |
| filter | 8192 predicates | Alternating predicate results should cause more branch misses than an unconditional map. | branch-misses | current | 169,497 |
| filter | 8192 predicates | Alternating predicate results should cause more branch misses than an unconditional map. | branch-misses | lix | 296,517 |
| filter | 8192 predicates | Alternating predicate results should cause more branch misses than an unconditional map. | branch-misses | nix | 323,636 |
| filter | 8192 predicates | Alternating predicate results should cause more branch misses than an unconditional map. | branch-misses | previous | 1,309,651 |
| float | 8192 input items | Converting and rounding should increase instructions above the plain fold. | instructions | current | 368,063,060 |
| float | 8192 input items | Converting and rounding should increase instructions above the plain fold. | instructions | lix | 94,251,774 |
| float | 8192 input items | Converting and rounding should increase instructions above the plain fold. | instructions | nix | 94,286,070 |
| float | 8192 input items | Converting and rounding should increase instructions above the plain fold. | instructions | previous | 553,592,808 |
| fold | 8192 input items | A fold without a transform should retire fewer instructions than a mapped fold. | instructions | current | 189,347,264 |
| fold | 8192 input items | A fold without a transform should retire fewer instructions than a mapped fold. | instructions | lix | 78,576,520 |
| fold | 8192 input items | A fold without a transform should retire fewer instructions than a mapped fold. | instructions | nix | 78,129,884 |
| fold | 8192 input items | A fold without a transform should retire fewer instructions than a mapped fold. | instructions | previous | 374,779,759 |
| forward-refs | 384 dependencies | Doubling independent chains should roughly double scheduled dependencies. | instructions | current | 39,865,102 |
| forward-refs | 384 dependencies | Doubling independent chains should roughly double scheduled dependencies. | instructions | lix | 74,138,836 |
| forward-refs | 384 dependencies | Doubling independent chains should roughly double scheduled dependencies. | instructions | nix | 71,665,728 |
| forward-refs | 384 dependencies | Doubling independent chains should roughly double scheduled dependencies. | instructions | previous | 225,304,384 |
| forward-refs | 384 dependencies | Doubling independent chains should roughly double scheduled dependencies. | instructions | vm | 60,705,557 |
| functions | 512 calls | Lexical VM slots should reduce branching relative to interpreter name lookup. | branches | current | 27,416,225 |
| functions | 512 calls | Lexical VM slots should reduce branching relative to interpreter name lookup. | branches | lix | 16,581,562 |
| functions | 512 calls | Lexical VM slots should reduce branching relative to interpreter name lookup. | branches | nix | 15,698,554 |
| functions | 512 calls | Lexical VM slots should reduce branching relative to interpreter name lookup. | branches | previous | 72,691,331 |
| functions | 512 calls | Lexical VM slots should reduce branching relative to interpreter name lookup. | branches | vm | 26,796,355 |
| independent | 20000 pairs of bindings | Two forced expressions should cost more than one shared let. | instructions | current | 1,015,069,470 |
| independent | 20000 pairs of bindings | Two forced expressions should cost more than one shared let. | instructions | lix | 113,133,993 |
| independent | 20000 pairs of bindings | Two forced expressions should cost more than one shared let. | instructions | nix | 117,965,568 |
| independent | 20000 pairs of bindings | Two forced expressions should cost more than one shared let. | instructions | previous | 1,200,504,804 |
| interpolate | 8000 strings | Appending contiguous pieces should reduce work per rendered input string. | instructions | current | 250,534,323 |
| interpolate | 8000 strings | Appending contiguous pieces should reduce work per rendered input string. | instructions | lix | 92,456,585 |
| interpolate | 8000 strings | Appending contiguous pieces should reduce work per rendered input string. | instructions | nix | 90,563,137 |
| interpolate | 8000 strings | Appending contiguous pieces should reduce work per rendered input string. | instructions | previous | 435,970,616 |
| lazy-spine | 8192 delayed items | A compact pending-call representation should lower misses before any element is forced. | L1-dcache-load-misses | current | 172,032 |
| lazy-spine | 8192 delayed items | A compact pending-call representation should lower misses before any element is forced. | L1-dcache-load-misses | lix | 2,509,855 |
| lazy-spine | 8192 delayed items | A compact pending-call representation should lower misses before any element is forced. | L1-dcache-load-misses | nix | 3,391,710 |
| lazy-spine | 8192 delayed items | A compact pending-call representation should lower misses before any element is forced. | L1-dcache-load-misses | previous | 2,441,660 |
| literal | 1 process | Initializing globals once should save instructions across repeated runs. | instructions | current | 9,487,374 |
| literal | 1 process | Initializing globals once should save instructions across repeated runs. | instructions | lix | 70,521,370 |
| literal | 1 process | Initializing globals once should save instructions across repeated runs. | instructions | nix | 68,482,527 |
| literal | 1 process | Initializing globals once should save instructions across repeated runs. | instructions | previous | 194,922,470 |
| literal | 1 process | Initializing globals once should save instructions across repeated runs. | instructions | vm | 9,472,813 |
| map | 8192 calls | Sharing the function across delayed calls should save work per mapped element. | instructions | current | 280,699,224 |
| map | 8192 calls | Sharing the function across delayed calls should save work per mapped element. | instructions | lix | 82,970,470 |
| map | 8192 calls | Sharing the function across delayed calls should save work per mapped element. | instructions | nix | 83,087,926 |
| map | 8192 calls | Sharing the function across delayed calls should save work per mapped element. | instructions | previous | 466,136,148 |
| map-filter | 32000 input items | Sharing interpreter dispatch should lower the cost of the chained callbacks. | instructions | current | 1,348,334,888 |
| map-filter | 32000 input items | Sharing interpreter dispatch should lower the cost of the chained callbacks. | instructions | lix | 153,880,038 |
| map-filter | 32000 input items | Sharing interpreter dispatch should lower the cost of the chained callbacks. | instructions | nix | 164,818,557 |
| map-filter | 32000 input items | Sharing interpreter dispatch should lower the cost of the chained callbacks. | instructions | previous | 1,533,777,240 |
| mapped | 4096 fields | Building the index in order should save instructions over individual inserts. | instructions | current | 266,224,321 |
| mapped | 4096 fields | Building the index in order should save instructions over individual inserts. | instructions | lix | 96,930,822 |
| mapped | 4096 fields | Building the index in order should save instructions over individual inserts. | instructions | nix | 93,432,546 |
| mapped | 4096 fields | Building the index in order should save instructions over individual inserts. | instructions | previous | 451,696,096 |
| mapped-spine | 4096 delayed fields | Compact key cells should reduce the working set when results stay suspended. | LLC-load-misses | current | 56,218 |
| mapped-spine | 4096 delayed fields | Compact key cells should reduce the working set when results stay suspended. | LLC-load-misses | lix | 57,900 |
| mapped-spine | 4096 delayed fields | Compact key cells should reduce the working set when results stay suspended. | LLC-load-misses | nix | 63,477 |
| mapped-spine | 4096 delayed fields | Compact key cells should reduce the working set when results stay suspended. | LLC-load-misses | previous | 118,976 |
| merge | 20000 updates | Reusing unmodified bindings should reduce misses per single-key update. | L1-dcache-load-misses | current | 1,461,898 |
| merge | 20000 updates | Reusing unmodified bindings should reduce misses per single-key update. | L1-dcache-load-misses | lix | 2,635,388 |
| merge | 20000 updates | Reusing unmodified bindings should reduce misses per single-key update. | L1-dcache-load-misses | nix | 3,560,168 |
| merge | 20000 updates | Reusing unmodified bindings should reduce misses per single-key update. | L1-dcache-load-misses | previous | 3,813,215 |
| parse-comments | 35773 source bytes | Skipping ASCII comment spans should save instructions per input byte. | instructions | current | 45,603,708 |
| parse-comments | 35773 source bytes | Skipping ASCII comment spans should save instructions per input byte. | instructions | lix | 73,206,934 |
| parse-comments | 35773 source bytes | Skipping ASCII comment spans should save instructions per input byte. | instructions | nix | 72,124,462 |
| parse-comments | 35773 source bytes | Skipping ASCII comment spans should save instructions per input byte. | instructions | previous | 231,039,233 |
| parse-integers | 9149 source bytes | A specialized digit scan should reduce instructions per input byte. | instructions | current | 34,804,403 |
| parse-integers | 9149 source bytes | A specialized digit scan should reduce instructions per input byte. | instructions | lix | 72,891,192 |
| parse-integers | 9149 source bytes | A specialized digit scan should reduce instructions per input byte. | instructions | nix | 71,619,440 |
| parse-integers | 9149 source bytes | A specialized digit scan should reduce instructions per input byte. | instructions | previous | 220,236,553 |
| parse-list | 59239 source bytes | Reusing punctuation tokens should reduce instructions per input byte. | instructions | current | 207,854,799 |
| parse-list | 59239 source bytes | Reusing punctuation tokens should reduce instructions per input byte. | instructions | lix | 92,035,017 |
| parse-list | 59239 source bytes | Reusing punctuation tokens should reduce instructions per input byte. | instructions | nix | 94,398,279 |
| parse-list | 59239 source bytes | Reusing punctuation tokens should reduce instructions per input byte. | instructions | previous | 393,309,600 |
| parse-strings | 48061 source bytes | Fast literal runs should save work between escapes and interpolation boundaries. | instructions | current | 120,502,927 |
| parse-strings | 48061 source bytes | Fast literal runs should save work between escapes and interpolation boundaries. | instructions | lix | 88,203,587 |
| parse-strings | 48061 source bytes | Fast literal runs should save work between escapes and interpolation boundaries. | instructions | nix | 85,870,588 |
| parse-strings | 48061 source bytes | Fast literal runs should save work between escapes and interpolation boundaries. | instructions | previous | 305,940,508 |
| pattern | 8192 input items | Sharing default-argument frames should reduce misses per pattern call. | L1-dcache-load-misses | current | 2,304,430 |
| pattern | 8192 input items | Sharing default-argument frames should reduce misses per pattern call. | L1-dcache-load-misses | lix | 2,579,944 |
| pattern | 8192 input items | Sharing default-argument frames should reduce misses per pattern call. | L1-dcache-load-misses | nix | 3,505,227 |
| pattern | 8192 input items | Sharing default-argument frames should reduce misses per pattern call. | L1-dcache-load-misses | previous | 4,462,908 |
| recursion | 16448 calls including base cases | Sharing dispatch functions should save setup on each recursive descent. | instructions | current | 443,525,538 |
| recursion | 16448 calls including base cases | Sharing dispatch functions should save setup on each recursive descent. | instructions | lix | 96,482,200 |
| recursion | 16448 calls including base cases | Sharing dispatch functions should save setup on each recursive descent. | instructions | nix | 97,703,510 |
| recursion | 16448 calls including base cases | Sharing dispatch functions should save setup on each recursive descent. | instructions | previous | 628,966,478 |
| recursive-set | 8192 input items | Allocating the cycle together should reduce misses on repeated selection. | L1-dcache-load-misses | current | 1,024,149 |
| recursive-set | 8192 input items | Allocating the cycle together should reduce misses on repeated selection. | L1-dcache-load-misses | lix | 2,560,963 |
| recursive-set | 8192 input items | Allocating the cycle together should reduce misses on repeated selection. | L1-dcache-load-misses | nix | 3,490,198 |
| recursive-set | 8192 input items | Allocating the cycle together should reduce misses on repeated selection. | L1-dcache-load-misses | previous | 3,193,756 |
| regex | 1024 matches | Reusing compiled patterns should save instructions per capture. | instructions | current | 209,283,242 |
| regex | 1024 matches | Reusing compiled patterns should save instructions per capture. | instructions | lix | 82,305,895 |
| regex | 1024 matches | Reusing compiled patterns should save instructions per capture. | instructions | nix | 80,262,396 |
| regex | 1024 matches | Reusing compiled patterns should save instructions per capture. | instructions | previous | 394,750,701 |
| replace | 4096 joined strings | Checking only candidate bytes should save per-character work. | instructions | current | 146,761,327 |
| replace | 4096 joined strings | Checking only candidate bytes should save per-character work. | instructions | lix | 83,133,125 |
| replace | 4096 joined strings | Checking only candidate bytes should save per-character work. | instructions | nix | 81,467,092 |
| replace | 4096 joined strings | Checking only candidate bytes should save per-character work. | instructions | previous | 332,225,733 |
| reused-keys | 32768 mapped values | Sharing evaluated key payloads across eight maps should reduce last-level misses. | LLC-load-misses | current | 281,341 |
| reused-keys | 32768 mapped values | Sharing evaluated key payloads across eight maps should reduce last-level misses. | LLC-load-misses | lix | 79,604 |
| reused-keys | 32768 mapped values | Sharing evaluated key payloads across eight maps should reduce last-level misses. | LLC-load-misses | nix | 66,169 |
| reused-keys | 32768 mapped values | Sharing evaluated key payloads across eight maps should reduce last-level misses. | LLC-load-misses | previous | 326,899 |
| scalar-strings | 512 comparisons | Folding closed strings should save repeated comparison work. | instructions | current | 108,790,148 |
| scalar-strings | 512 comparisons | Folding closed strings should save repeated comparison work. | instructions | lix | 83,701,964 |
| scalar-strings | 512 comparisons | Folding closed strings should save repeated comparison work. | instructions | nix | 81,065,445 |
| scalar-strings | 512 comparisons | Folding closed strings should save repeated comparison work. | instructions | previous | 294,227,652 |
| scalar-strings | 512 comparisons | Folding closed strings should save repeated comparison work. | instructions | vm | 108,378,471 |
| selection | 20000 selections | Reusing resolved field names should reduce work per three-level selection. | instructions | current | 604,156,822 |
| selection | 20000 selections | Reusing resolved field names should reduce work per three-level selection. | instructions | lix | 99,480,293 |
| selection | 20000 selections | Reusing resolved field names should reduce work per three-level selection. | instructions | nix | 103,791,066 |
| selection | 20000 selections | Reusing resolved field names should reduce work per three-level selection. | instructions | previous | 789,591,068 |
| short-circuit | 512 conditions | Pruning unreachable error paths should reduce VM branches. | branches | current | 33,034,356 |
| short-circuit | 512 conditions | Pruning unreachable error paths should reduce VM branches. | branches | lix | 17,307,200 |
| short-circuit | 512 conditions | Pruning unreachable error paths should reduce VM branches. | branches | nix | 16,083,863 |
| short-circuit | 512 conditions | Pruning unreachable error paths should reduce VM branches. | branches | previous | 78,313,789 |
| short-circuit | 512 conditions | Pruning unreachable error paths should reduce VM branches. | branches | vm | 32,268,774 |
| sort | 2048 input items | A specialized comparator should reduce branching across the full permutation. | branches | current | 61,267,643 |
| sort | 2048 input items | A specialized comparator should reduce branching across the full permutation. | branches | lix | 15,341,165 |
| sort | 2048 input items | A specialized comparator should reduce branching across the full permutation. | branches | nix | 15,711,897 |
| sort | 2048 input items | A specialized comparator should reduce branching across the full permutation. | branches | previous | 106,539,399 |
| sparse-intersection | 256 intersections | Probing only the three left keys should beat scanning 8192 right keys. | instructions | current | 603,267,963 |
| sparse-intersection | 256 intersections | Probing only the three left keys should beat scanning 8192 right keys. | instructions | lix | 141,512,765 |
| sparse-intersection | 256 intersections | Probing only the three left keys should beat scanning 8192 right keys. | instructions | nix | 125,965,918 |
| sparse-intersection | 256 intersections | Probing only the three left keys should beat scanning 8192 right keys. | instructions | previous | 788,778,766 |
| thunks | 20000 bindings demanded twice | Repeated access should execute fewer additions than forcing two independent thunks. | instructions | current | 881,660,229 |
| thunks | 20000 bindings demanded twice | Repeated access should execute fewer additions than forcing two independent thunks. | instructions | lix | 107,093,324 |
| thunks | 20000 bindings demanded twice | Repeated access should execute fewer additions than forcing two independent thunks. | instructions | nix | 111,886,224 |
| thunks | 20000 bindings demanded twice | Repeated access should execute fewer additions than forcing two independent thunks. | instructions | previous | 1,067,096,974 |
| try-eval | 8192 input items | Handling one failure per two items should exceed the plain fold instruction count. | instructions | current | 558,906,833 |
| try-eval | 8192 input items | Handling one failure per two items should exceed the plain fold instruction count. | instructions | lix | 656,578,603 |
| try-eval | 8192 input items | Handling one failure per two items should exceed the plain fold instruction count. | instructions | nix | 495,896,196 |
| try-eval | 8192 input items | Handling one failure per two items should exceed the plain fold instruction count. | instructions | previous | 744,428,977 |
| utf8 | 4096 joined strings | Byte-oriented operations should avoid scanning Unicode scalars. | instructions | current | 95,418,704 |
| utf8 | 4096 joined strings | Byte-oriented operations should avoid scanning Unicode scalars. | instructions | lix | 80,394,008 |
| utf8 | 4096 joined strings | Byte-oriented operations should avoid scanning Unicode scalars. | instructions | nix | 78,110,778 |
| utf8 | 4096 joined strings | Byte-oriented operations should avoid scanning Unicode scalars. | instructions | previous | 280,855,336 |
| versions | 4096 comparisons | Comparing numeric runs without allocating substrings should reduce instructions. | instructions | current | 269,527,312 |
| versions | 4096 comparisons | Comparing numeric runs without allocating substrings should reduce instructions. | instructions | lix | 97,834,699 |
| versions | 4096 comparisons | Comparing numeric runs without allocating substrings should reduce instructions. | instructions | nix | 96,445,804 |
| versions | 4096 comparisons | Comparing numeric runs without allocating substrings should reduce instructions. | instructions | previous | 455,008,873 |
| with-scope | 8192 input items | A fallback scope search should add branches to the fold. | branches | current | 63,519,779 |
| with-scope | 8192 input items | A fallback scope search should add branches to the fold. | branches | lix | 15,499,731 |
| with-scope | 8192 input items | A fallback scope search should add branches to the fold. | branches | nix | 16,575,734 |
| with-scope | 8192 input items | A fallback scope search should add branches to the fold. | branches | previous | 108,792,363 |
| zipped | 4096 field pairs | Compact delayed two-argument calls should reduce misses per joined field. | L1-dcache-load-misses | current | 2,440,451 |
| zipped | 4096 field pairs | Compact delayed two-argument calls should reduce misses per joined field. | L1-dcache-load-misses | lix | 2,723,475 |
| zipped | 4096 field pairs | Compact delayed two-argument calls should reduce misses per joined field. | L1-dcache-load-misses | nix | 3,579,165 |
| zipped | 4096 field pairs | Compact delayed two-argument calls should reduce misses per joined field. | L1-dcache-load-misses | previous | 4,608,493 |
