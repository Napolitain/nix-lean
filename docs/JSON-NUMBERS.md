# JSON number spelling and derivation identity

A binary64 value can have several decimal encodings that parse to the same
number. The exact spelling matters for `builtins.toJSON`, structured
derivations and arguments that contain serialized JSON.

| Nix input | Former shortest encoding | Nix 2.35.6 and corrected NixLean |
| --- | --- | --- |
| `1.0e23` | `1e+23` | `9.999999999999999e+22` |
| `35.0 / 127` | `0.2755905511811024` | `0.27559055118110237` |

For example, the following observation changes if the JSON encoder chooses
the shorter spelling.

```nix
(derivation {
  name = "f";
  system = "x";
  builder = "unused";
  __structuredAttrs = true;
  v = 1.0e23;
}).drvPath
```

[Upstream Nix](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/value-to-json.cc#L10-L94)
passes floating-point values through nlohmann JSON. The
[Lean implementation](../NixLean/Runtime/Numbers.lean) independently
computes the interval used by Grisu2, described by Florian Loitsch in
*Printing Floating-Point Numbers Quickly and Accurately with Integers*
(PLDI 2010). It derives the scale factor from the binary exponent, rounds
the scaled value and its two boundaries, then moves the lower and upper
bounds inward by one unit each. An integer search selects the coarsest
decimal grid meeting this interval and the closest allowed grid point.
The search is bounded by the decimal width of the scaled upper bound.
Human-readable output and the fixed-precision `toString` conversion retain
their existing rules.

## Reproduction

```sh
lake build nixlean
python3 Tests/JSONNumbers.py --seed 1701
```

[The differential test](../Tests/JSONNumbers.py) keeps the CLI's decimal
tokens intact and checks them against both the upstream output and the
string from `builtins.toJSON`. Its 10,237 generated finite cases cover each
positive normal power of two and both neighbors, three boundary cases and
4,096 random finite binary64 patterns with either sign. Python generates
round-tripping input text. The pinned Nix oracle supplies the expected
output. Fourteen explicit cases cover rounding, format switches, signed
zero and the finite range. Six separate controls cover `toString` and
nonfinite arithmetic. Twelve read-only derivation checks compare both
paths and their contexts, including a plain coercion control.

Both evaluators run under the compatibility sandbox. Nix uses its dummy
store, with network access disabled. There are no registrations or builds.
These observations are empirical. The suite does not establish a proof for
all binary64 values or other versions of the upstream JSON library.
