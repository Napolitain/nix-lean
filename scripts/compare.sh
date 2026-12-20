#!/usr/bin/env bash
# Full four-engine run. Prepare the external repositories first as described
# in docs/DIFFERENTIAL.md. This script never downloads sources or publishes data.
set -euo pipefail
cd "$(dirname "$0")/.."
: "${LIX:?run inside nix develop}" "${NIXLEAN_NIXPKGS:?run inside nix develop}"
snix=.work/snix-target/release/snix-eval
if [[ ! -x "$snix" || ! -d .work/nix-src/tests/functional/lang ]]; then
  echo "Prepare both fixture trees and snix-eval using docs/DIFFERENTIAL.md" >&2
  exit 2
fi
expected=a05e4a25ebd76e6995d4fe43f204157c63e114f4
if [[ $(git -C .work/snix rev-parse HEAD) != "$expected" || -n $(git -C .work/snix status --porcelain) ]]; then
  echo "The Snix checkout must be clean at $expected" >&2
  exit 2
fi
out=$(mktemp -d .work/comparison.XXXXXXXX)
echo "Writing local comparison evidence in $out"
lake build nixlean parse-corpus
python3 scripts/test_differential.py -v
python3 scripts/differential.py --vm --passes --extended --regressions --primitives \
  --nixpkgs "$NIXLEAN_NIXPKGS" --lix "$LIX" --snix "$snix" \
  --fuzz 1024 --seed 42 --timeout 20 --report "$out/main.json"
python3 Tests/Contexts.py --report "$out/contexts.json"
python3 Tests/Sharing.py --report "$out/sharing.json"
python3 scripts/upstream_sweep.py --nix-source .work/nix-src --snix-source .work/snix \
  --timeout 15 --report "$out/sweep.json"
python3 scripts/evidence.py --export "$out/main.json" "$out/contexts.json" \
  "$out/sweep.json" "$out/sharing.json" --out "$out/results"
python3 scripts/evidence.py --check --out "$out/results"
python3 scripts/builtin_matrix.py --oracle
python3 Tests/ScalarMatrix.py
python3 Tests/Versions.py
python3 Tests/SymbolOrder.py --all-pairs
python3 Tests/Regex.py --captures --nixpkgs "$NIXLEAN_NIXPKGS"
.lake/build/bin/parse-corpus "$NIXLEAN_NIXPKGS"
echo "Verified reports in $out/results"
