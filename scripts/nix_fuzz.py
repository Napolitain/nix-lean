"""Small, bounded Nix grammar. Each seed and index names a reproducible program."""
import random
import re


class Grammar:
    def __init__(self, seed, index):
        self.rng = random.Random(f"nixlean-1:{seed}:{index}")
        self.pick = self.rng.choice

    def integer(self, depth, env=()):
        """Only integer variables are bound. Their types survive recursive descent."""
        if depth <= 0 or self.rng.randrange(6) == 0:
            return self.pick((*env, *env, str(self.rng.randrange(50)), "0", "(-3)", "1"))
        d = depth - 1
        branch = self.rng.randrange(7)
        if branch == 0:
            cond = self.boolean(d, env)
            return f"(if {cond} then {self.integer(d, env)} else {self.integer(d, env)})"
        if branch == 1:
            var = f"n{depth}"
            body = self.integer(d, env + (var,))
            return f"(let {var} = {self.integer(d, env)}; in {body})"
        if branch == 2:
            var = self.pick(("x", "y"))
            return f"(({var}: {self.integer(d, env + (var,))}) {self.integer(d, env)})"
        if branch == 3:
            return f"(-{self.integer(d, env)})"
        if branch == 4:
            return f"({self.integer(d, env)} / {self.rng.randrange(1, 10)})"
        return f"({self.integer(d, env)} {self.pick(('+', '-', '*'))} {self.integer(d, env)})"

    def boolean(self, depth, env=()):
        if depth == 0:
            return self.pick(("true", "false"))
        d = depth - 1
        branch = self.rng.randrange(4)
        if branch == 0:
            return f"(!{self.boolean(d, env)})"
        if branch == 1:
            op = self.pick(("&&", "||", "->"))
            return f"({self.boolean(d, env)} {op} {self.boolean(d, env)})"
        op = self.pick(("<", "<=", ">", ">=", "!=", "=="))
        return f"({self.integer(d, env)} {op} {self.integer(d, env)})"

    def string(self):
        chunks = ("雪", "λ", "é", "🍋", "e\u0301", " ", "s", r"\n", r"\t", r"\\", r'\"', r"\${x}")
        return '"' + "".join(self.pick(chunks) for _ in range(self.rng.randint(1, 10))) + '"'

    def program(self, kind):
        """Return (expression, within declared VM subset)."""
        num = self.integer(self.rng.randint(1, 4))
        other = self.integer(2)
        if kind == "arithmetic":
            return num, True
        if kind == "boolean":
            return self.boolean(self.rng.randint(2, 4)), True
        if kind == "shadow":
            return f"(let x = {num}; in (x: x + {other}) (x + 1))", True
        if kind == "illtyped":
            return self.pick((f"({num} + true)", f"(if {num} then 1 else 2)",
                              f"(!{num})", f"(false - {num})", f"(true && {other})")), True
        if kind == "boundary":
            x = self.pick(("9223372036854775807", "(-9223372036854775807 - 1)"))
            y = self.pick(("0", "1", "2", "(-1)", "(-2)", other))
            return f"({x} {self.pick(('+', '-', '*', '/'))} {y})", True
        if kind == "lazy":
            bad = self.pick(('throw "not forced"', 'abort "not forced"', '1 / 0', 'true + 1'))
            return self.pick((f"(let unused = {bad}; in {num})", f"(if false then {bad} else {num})",
                              f"((x: {num}) ({bad}))")), True
        if kind == "strings":
            return f"({self.string()} + {self.string()})", True
        if kind == "control":
            return f"(assert {self.boolean(3)}; {num})", True
        if kind == "closures":
            return f"let add = x: y: x + y; f = add {num}; in f {other}", False
        if kind == "recursive":
            depth = self.rng.randint(1, 8)
            return f"let f = n: if n == 0 then {num} else n + f (n - 1); in f {depth}", False
        if kind == "attributes":
            keys = ".".join(f"a{i}" for i in range(self.rng.randint(2, 12)))
            return f"let s = {{ {keys} = {num}; }}; in s.{keys} or (throw \"bad\")", False
        if kind == "patterns":
            return f"({{ x, y ? x + {other}, ... }}@s: [ y (s ? y) ]) {{ x = {num}; }}", False
        if kind == "lists":
            n = self.rng.randint(0, 10)
            return f"map (x: x + {num}) (builtins.genList (n: n * n) {n})", False
        if kind == "sharing":
            return f'let x = builtins.trace "once" {num}; in [ x x (x + {other}) ]', False
        if kind == "interpolation":
            return f'let s = {self.string()}; in "value=${{s}};${{toString {num}}}"', False
        if kind == "malformed":
            return self.pick((f"(1 + {num}", f"[ {num}", f"let q = {num}; in",
                              f"{{ k = {num} }}", f"({num} && )")), False
        raise ValueError(f"unknown generator: {kind}")


FAMILIES = (
    "arithmetic", "boolean", "shadow", "illtyped", "boundary", "lazy", "strings", "control",
    "closures", "recursive", "attributes", "patterns", "lists", "sharing", "interpolation",
    "malformed",
)


def generate(seed, count):
    for index in range(count):
        family = FAMILIES[index % len(FAMILIES)]
        expr, vm = Grammar(seed, index).program(family)
        yield {"id": f"generated.{seed}.{index}.{family}", "expr": expr, "vm": vm}


TOKEN = re.compile(r'"(?:[^"\\]|\\.)*"|[a-zA-Z_][\w\'-]*|[0-9]+|==|!=|<=|>=|->|&&|\|\||\S')


def reductions(expr):
    """Try replacing complete groups first, then deleting contiguous token spans."""
    tokens = list(TOKEN.finditer(expr))
    stack = []
    pairs = {")": "(", "]": "[", "}": "{"}
    groups = []
    for token in tokens:
        if token[0] in pairs.values():
            stack.append(token)
        elif token[0] in pairs and stack and stack[-1][0] == pairs[token[0]]:
            groups.append((stack.pop().start(), token.end()))
    for start, end in sorted(groups, key=lambda span: span[0] - span[1]):
        if end - start > 2:
            yield expr[start + 1:end - 1].strip()
        yield expr[:start] + "0" + expr[end:]
    span = len(tokens) // 2
    while span:
        for i in range(0, len(tokens) - span + 1, span):
            yield (expr[:tokens[i].start()] + " " + expr[tokens[i + span - 1].end():]).strip()
        span //= 2


def minimize(expr, preserves, budget):
    """Bound the oracle calls. A rejected candidate can never become the result."""
    seen = {expr}
    while budget > 0:
        for shorter in reductions(expr):
            if not shorter or shorter in seen or len(shorter) >= len(expr):
                continue
            seen.add(shorter)
            budget -= 1
            if preserves(shorter):
                expr = shorter
                break
            if budget == 0:
                return expr
        else:
            break
    return expr
