"""Check exact binary64 JSON spelling and its effect on derivation identity."""
import argparse
import json
from pathlib import Path
from random import Random
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from nix_oracle import Engine, ROOT, normalized, snapshot


# Independent observations from Nix 2.35.6. A JSON parser comparing numeric
# values alone cannot detect alternate encodings of the same binary64 value.
EDGES = [
    ("1.0e23", "9.999999999999999e+22"),
    ("1.0e126", "9.999999999999999e+125"),
    ("2.17614245052418e-90", "2.1761424505241798e-90"),
    ("35.0 / 127", "0.27559055118110237"),
    ("(-35.0) / 127", "-0.27559055118110237"),
    ("0.1 + 0.2", "0.30000000000000004"),
    ("1.0e-5", "1e-05"),
    ("1.0e-4", "0.0001"),
    ("1.0e14", "100000000000000.0"),
    ("1.0e15", "1e+15"),
    ('builtins.fromJSON "-0.0"', "-0.0"),
    ('builtins.fromJSON "5e-324"', "5e-324"),
    ('builtins.fromJSON "2.2250738585072014e-308"', "2.2250738585072014e-308"),
    ("1.7976931348623157e308", "1.7976931348623157e+308"),
]


def samples(seed):
    # Cover each positive normal power of two and both adjacent numbers.
    # This includes the transition from subnormal to normal spacing.
    yield 0
    yield 1
    yield (2047 << 52) - 1
    for exponent in range(1, 2047):
        boundary = exponent << 52
        yield from (boundary - 1, boundary, boundary + 1)
    rng = Random(seed)
    for _ in range(4096):
        yield (rng.getrandbits(1) << 63) | rng.randrange(2047 << 52)


class NumberToken(str):
    """Keep JSON number spellings distinct from quoted strings."""


def evaluate(engine, expr):
    observation, proc = engine.eval(expr, read_only=True)
    if observation["exit"] or "value" not in observation or "trace" in observation:
        raise ValueError(f"{engine.name}: unexpected observation {observation!r} for {expr[:120]}")
    # Preserve the numeric token from the CLI as well as the string returned
    # by builtins.toJSON. The latter is embedded in derivation arguments.
    return json.loads(proc.out, parse_float=NumberToken, parse_int=NumberToken)


def check_rows(engines, expressions, expected=None):
    numbers = " ".join("(" + expr + ")" for expr in expressions)
    expr = "builtins.map (x: [ x (builtins.toJSON x) (toString x) ]) [ " + numbers + " ]"
    reference = None
    for engine in engines:
        rows = evaluate(engine, expr)
        if not isinstance(rows, list) or len(rows) != len(expressions):
            raise ValueError(f"{engine.name}: incorrect result length")
        for i, row in enumerate(rows):
            if (not isinstance(row, list) or len(row) != 3 or row[0] != row[1]
                    or not isinstance(row[0], NumberToken) or any(type(s) is not str for s in row[1:])):
                raise ValueError(f"{engine.name}: {expressions[i]}: malformed or inconsistent {row!r}")
            if expected is not None and row[1] != expected[i]:
                raise ValueError(f"{engine.name}: {expressions[i]}: expected {expected[i]}, got {row!r}")
            if reference is not None and row != reference[i]:
                raise ValueError(f"{expressions[i]}: expected {reference[i]!r}, got {row!r}")
        reference = rows


def controls(engines):
    # Pin fixed-width legacy string coercion independently of the JSON spellings.
    expr = ('[ (toString 1.0e23) (toString (35.0 / 127)) '
            '(toString (builtins.fromJSON "-0.0")) (toString (builtins.fromJSON "5e-324")) ]')
    expected = ["99999999999999991611392.000000", "0.275591", "-0.000000", "0.000000"]
    overflow = ('builtins.map (x: [ x (builtins.toJSON x) (toString x) ]) '
                '[ (1.0e307 * 1.0e307) ((-1.0e307) * 1.0e307) ]')
    for engine in engines:
        if evaluate(engine, expr) != expected:
            raise ValueError(f"{engine.name}: legacy coercion changed")
        if evaluate(engine, overflow) != [[None, "null", "inf"], [None, "null", "-inf"]]:
            raise ValueError(f"{engine.name}: unexpected overflow rendering")


def plans(engines):
    checked = 0
    for x, _ in EDGES[:4]:
        for field in ("__structuredAttrs = true; v = x;", "args = [ (builtins.toJSON x) ];",
                      "v = x; args = [ x ];"):
            expr = ('let x = (' + x + '); d = derivation { name = "f"; builder = "unused"; '
                    'system = "x"; ' + field + ' }; in [ d.drvPath d.outPath '
                    '(builtins.getContext d.drvPath) (builtins.getContext d.outPath) ]')
            a, b = [evaluate(engine, expr) for engine in engines]
            if normalized(a) != normalized(b):
                raise ValueError(f"plan mismatch for {expr}: expected {a!r}, got {b!r}")
            checked += 1
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / ".lake/build/bin/nixlean")
    parser.add_argument("--nix", default="nix")
    parser.add_argument("--seed", type=int, default=1701)
    args = parser.parse_args()
    nix = Engine("nix", args.nix, 8)
    with snapshot(args.binary) as binary:
        engines = (nix, Engine("interpreter", str(binary), 8))
        check_rows(engines, [x for x, _ in EDGES], [s for _, s in EDGES])
        controls(engines)
        patterns = list(samples(args.seed))
        for start in range(0, len(patterns), 256):
            numbers = [struct.unpack(">d", bits.to_bytes(8, "big"))[0]
                       for bits in patterns[start:start + 256]]
            # repr supplies round-tripping input only. Nix supplies all expected output.
            check_rows(engines, [f'builtins.fromJSON "{x!r}"' for x in numbers])
        checked = plans(engines)
    print(f"{nix.version}: {len(EDGES)} pinned edges, {len(patterns)} finite samples "
          f"(seed {args.seed}), 6 coercion and overflow controls, {checked} read-only derivation checks")


if __name__ == "__main__":
    main()
