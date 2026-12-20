# Version and bitwise builtins

The [interpreter implementation](../NixLean/Eval/Builtins/Versions.lean)
targets the [Nix 2.35.6 primitives](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/primops.cc)
and [name comparison rules](https://github.com/NixOS/nix/blob/2.35.6/src/libstore/names.cc).
It uses Lean strings and signed 64-bit operations without store access.
These six builtins are outside the scalar VM fragment.

```nix
{
  order = builtins.compareVersions "2.3pre10" "2.3";  # -1
  parts = builtins.splitVersion "1.02-rc3";          # [ "1" "02" "rc" "3" ]
  package = builtins.parseDrvName "a-b-0.1";         # { name = "a-b"; version = "0.1"; }
  mask = builtins.bitAnd (-1) 255;                   # 255
  flags = builtins.bitOr 4 2;                        # 6
  flipped = builtins.bitXor (-1) 3;                  # -4
}
```

## Compatibility details

* Version components are runs of ASCII digits or runs of other characters.
  Dots and dashes separate components. Repeated separators produce no empty
  components. Splitting preserves leading zeros.
* Comparison examines corresponding components in order. The exact string
  `pre` sorts first, followed by a missing component, ordinary text in
  lexical order and then numbers in numeric order. Thus `1pre` precedes
  `1`, which precedes `1a`, which precedes `1.0`.
* Nix uses a signed 32-bit conversion for numeric version components on
  the tested platform. A digit run exceeding 2,147,483,647 compares as
  text. For example, `2147483648` sorts before `2`. Leading zeros do
  not count toward this bound.
* A package name ends at the first dash followed by a character outside
  `A–Z` and `a–z`. A final dash stays in the name. This matches the
  pinned CLI's treatment of valid UTF-8 input under the test locale.
* Version arguments must be strings with empty dependency contexts.
  Bitwise operands must be integers. Each fully applied primitive checks
  the first operand before demanding the second. The tests cover type
  failures and error order. They do not create store-backed contexts.

## Verification and reproduction

[`BitOp.apply_exact`](../Tests/VersionsAudit.lean) proves that for every
pair of signed 64-bit inputs the Lean helper returns a representable
integer, and each binary digit satisfies the corresponding Boolean truth
table. The specification defines digits by integer remainder modulo 2⁶⁴,
division by the place value and parity. It includes the sign bit. The
theorem concerns the arithmetic helper. Dispatch, argument forcing and
the version algorithms have differential tests.

```sh
lake build nixlean
lake env lean -DwarningAsError=true Tests/VersionsAudit.lean
python3 Tests/Versions.py
```

The [isolated differential test](../Tests/Versions.py) matched Nix 2.35.6
on 3,152 value comparisons and 30 separate demand probes.

| Check | Cases |
| --- | ---: |
| Ordered version pairs | 2,209 |
| Version splits | 47 |
| Package names | 23 |
| Three bitwise operations over 17 × 17 integers each | 867 |
| Global `__` aliases | 6 |
| Strictness, traces, partial applications and errors | 30 |

The test reports the native binary digest and uses the same sandboxed Nix
oracle as the [general differential suite](DIFFERENTIAL.md).
