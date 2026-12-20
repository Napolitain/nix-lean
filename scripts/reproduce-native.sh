#!/usr/bin/env bash
# Compare the two original benchmark programs byte for byte on Apple silicon.
set -euo pipefail
cd "$(dirname "$0")/.."
if [[ $(uname -s) != Darwin || $(uname -m) != arm64 ]]; then
  echo 'The recorded executable hashes are for aarch64-darwin.' >&2
  exit 2
fi
root="$PWD"
revision=44de6762bfc5b0fa0f98083a674c9f51a7d0c7f6
if ! git cat-file -e "$revision^{commit}" 2>/dev/null; then
  echo "This check needs the measured commit. Fetch it with git fetch origin $revision" >&2
  exit 2
fi
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
git archive "$revision" | tar -xf - -C "$tmp"
(
  cd "$tmp"
  pkgs=$(nix eval --raw .#devShells.aarch64-darwin.default.NIXLEAN_NIXPKGS)
  nix shell --ignore-env --set-env-var HOME "$tmp" "$pkgs#lean4" "$pkgs#stdenv.cc" \
    --command lake build nixlean incremental
  shasum -a 256 -c "$root/Benchmarks/results/native.sha256"
)
