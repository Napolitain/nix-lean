#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
expected=$(sed 's/leanprover\/lean4:v//' lean-toolchain)
lean --version | grep -F "version $expected,"
lake build nixlean checkpoint incremental read-cache retention lexer-check import-check
.lake/build/bin/lexer-check
.lake/build/bin/import-check
lake env lean -DwarningAsError=true Tests/HeapEdges.lean
python3 -W error::SyntaxWarning -m compileall -q -f scripts Tests
python3 scripts/audit.py
python3 scripts/builtin_matrix.py --check
python3 scripts/test_cli.py -v
python3 Tests/Fields.py
python3 Tests/FieldUpdates.py
python3 scripts/test_child_limits.py -v
python3 Tests/Profiles.py --smoke
.lake/build/bin/retention 'builtins.mapAttrs (n: v: v) { x = 1; }' >/dev/null
python3 scripts/bench_test.py -v
python3 scripts/feature_test.py Integrity -v
python3 scripts/extra_cases_test.py Integrity -v
for suite in Tests/Parser.lean Tests/Fragments.lean Tests/Compiler.lean Tests/Cache.lean Tests/ReadCache.lean Tests/Runtime.lean Tests/Encoding.lean Tests/Digest.lean Tests/Description.lean Tests/Source.lean Tests/Metadata.lean Tests/Regex.lean Tests/Sort.lean; do
  lake env lean -DwarningAsError=true --run "$suite"
done
.lake/build/bin/checkpoint 5
.lake/build/bin/incremental --smoke > /dev/null
.lake/build/bin/read-cache --smoke > /dev/null
test "$(.lake/build/bin/nixlean eval --json --expr 'let f = x: x + 1; in f 41')" = 42
test "$(.lake/build/bin/nixlean eval --engine vm --expr 'let x = 20; in x + 22')" = 42
