# Regular expression builtins

The interpreter implements `builtins.match` and `builtins.split` with a
[pure Lean engine](../NixLean/Runtime/Regex.lean) and
[heap-aware primitives](../NixLean/Eval/Builtins/Regex.lean).
The compatibility target is the
[Nix 2.35.6 implementation](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/primops.cc#L4844).
Nix uses the host C++ library's extended regular expressions. The
observations below were checked on arm64 Darwin. Other C++ libraries can
differ on malformed input and ambiguous captures. This implementation
compiles patterns in Lean without invoking external tools or depending on
host locale. Both builtins are outside the verified scalar VM.

An evaluation keeps up to 256 compiled patterns and then starts again. Each
stored program carries a proof that it is the result of compiling its pattern,
and `compileCached_eq` states that a cached compilation has the same result.

| Expression | Result as JSON |
|---|---|
| `builtins.match "a" "ba"` | `null` |
| `builtins.match "a" "a"` | `[]` |
| `builtins.match "(a)?(b*)" ""` | `[null,""]` |
| `builtins.match "(a\|aa)(a?)" "aa"` | `["a","a"]` |
| `builtins.match "(..)" "é"` | `["é"]` |
| `builtins.split "(a)\|(c)" "abc"` | `["",["a",null],"b",[null,"c"],""]` |
| `builtins.split "x*" "ab"` | `["",[],"a",[],"b",[],""]` |

## What is observable

* Each operation forces the pattern first. It must be a context-free
  string and must compile before the subject is forced. Partial application
  alone forces neither argument.
* `match` requires a whole-string match. It returns one entry per capturing
  group in opening-parenthesis order. An absent group is `null` and a group
  matching zero bytes is the empty string.
* `split` selects successive leftmost, longest, non-overlapping matches.
  Prefixes and the final suffix alternate with lists of captured groups.
  After a zero-length match the next search starts one byte later. The
  skipped byte remains available to the next unmatched fragment.
* A split with no match retains the original subject address and its
  dependency context. Fresh substrings and captures have empty contexts.
  The pinned [nixpkgs splitString](https://github.com/NixOS/nixpkgs/blob/1e69be93f90631933f1b6cb823bc985c152d2575/lib/strings.nix#L1800)
  explicitly adds context back to the filtered string fragments.
* The engine operates on UTF-8 bytes. A dot consumes one byte, including
  newline. Two dots can therefore match `é`. Returning separate captures
  for those bytes would require invalid UTF-8 strings. The interpreter
  reports `unsupported` whenever an extracted span cannot be decoded.

## Grammar and matching

Supported syntax includes literals, escaped metacharacters, dot, absolute
`^` and `$` anchors, concatenation, capturing parentheses, alternation,
`?`, `*`, `+`, `{n}`, `{m,}`, `{m,n}`, bracket sets, negation, ASCII ranges
and named ASCII character classes. Backslash inside a bracket set is a
literal. The named classes are `alnum`, `alpha`, `blank`, `cntrl`, `digit`,
`graph`, `lower`, `print`, `punct`, `space`, `upper` and `xdigit`. Class names
are case insensitive. The tested implementation also recognizes `d`, `s`
and `w` as class names inside brackets such as `[[:w:]]`.

The compiler lowers the parsed grammar to a Thompson machine. Each thread
tracks its start offset and capture boundaries. At a given byte offset
the first visit to an instruction wins, since captures cannot affect
subsequent control flow in this subset. The order favors earlier starts,
then earlier alternatives and greedy repetition on equal-length matches.
Re-entering a group clears its nested captures. This avoids enumerating
exponentially many paths, even for `(a|aa)*b` against a long run of `a`.
A split can still revisit a suffix many times. All its searches share one
work budget.

Empty patterns, empty alternatives, invalid escapes, malformed groups and
reversed ranges can yield a `regex` diagnostic. Explicitly unsupported
constructs include backreferences to closed groups, collating symbols,
equivalence classes, non-ASCII ranges and unbounded repetition of a
nullable body such as `(a*)*`. These last repetitions can have observable
captures from a final empty iteration. The implementation declines them
instead of guessing the capture values.

## Limits per fully applied builtin

| Resource | Bound |
|---|---:|
| Pattern | 4,096 bytes |
| Capturing groups, also bounding parser depth | 64 |
| Repetition count | 4,096 |
| Compiler tree visits after expansion | 32,768 |
| Instructions including the accepting state | 4,096 |
| Subject | 1 MiB |
| Weighted search work | 2,000,000 units |
| Split result slots including nested captures | 65,536 |
| Copied result bytes including overlapping captures | 16 MiB |

Work charges include the instruction table size for each search, one unit
per pending thread processed, and the number of capture groups for each
group entry or exit. Reaching a bound can prevent processing an expression
that succeeds upstream. Budget failures report `resource` and remain
distinct from a non-match, an invalid pattern and an unsupported feature.
The interpreter's own heap and evaluation limits also apply.

## Reproduction and evidence

Run inside `nix develop` from the repository root.

```sh
lake build nixlean
lake env lean -DwarningAsError=true --run Tests/Regex.lean
python3 Tests/Regex.py --captures --nixpkgs "$NIXLEAN_NIXPKGS"
```

[The Python suite](../Tests/Regex.py) compares the native interpreter
with Nix 2.35.6. The Darwin run passed 4,449 value comparisons, 32 demand,
trace and error probes, and seven calls into the pinned nixpkgs library.
`--captures` adds 28,396 comparisons across 458 patterns, both builtins and
all 31 strings over `a` and `b` up to length four. Some inputs overlap
the base suite. Sixteen interpreter-only probes check unsupported features
and resource limits without exposing upstream to pathological workloads.
[The Lean test](../Tests/Regex.lean) inspects heap aliases and synthetic
dependency contexts directly. It performs no store operations.

With the pinned Nix and Snix source trees available locally, replay the
external fixtures with the paths adjusted to those trees.

```sh
python3 scripts/upstream_sweep.py --nix-source .work/nix-src --snix-source .work/snix \
  --case eval-okay-regex- --case eval-fail-match- --case eval-fail-split- \
  --case eval-okay-builtins-match- --case eval-okay-builtins-split- --details
```

The interpreter matched all nine selected Nix files, including all 218
cases in [the nixpkgs-derived fixture](https://github.com/NixOS/nix/blob/2.35.6/tests/functional/lang/eval-okay-regex-match2.nix),
and all five positive Snix fixtures. The remaining Snix fixture
`eval-fail-match-invalid-regex.nix` expects failure for `a(b))c`. Both Nix
2.35.6 on Darwin and NixLean interpret the final `)` literally, returning
`null` for `abc`. This sweep uses Snix test files with the Nix oracle.
The evidence is empirical and does not establish a formal preservation
theorem for the regex compiler or matcher.
