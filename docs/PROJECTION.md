# Function projections and retrying an error

Why does the [extra feature control](EXTRA-CASES.md) observe different
Booleans across Nix and Lix? The difference survives even with one
function and one field.

```nix
let a = { f = x: x; };
in [ (a.f == a.f) ([a.f] == [a.f]) ([a] == [a]) ]
```

| Expression | Nix 2.35.6 and NixLean | Lix 2.95.4 |
|---|---|---|
| `a.f == a.f` | false | true |
| `[a.f] == [a.f]` | false | true |
| `[a] == [a]` | true | true |
| `let g = a.f; in [g] == [g]` | true | true |

Nix evaluates [the operands of `==`](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/eval.cc#L1908-L1915)
into distinct result slots. Its [equality routine](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/eval.cc#L2928-L3009)
first forces both slots. Identical addresses then compare equal. Functions
in distinct slots compare unequal. A [selection](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/eval.cc#L1433-L1495)
copies the selected value into the result slot. Two separately suspended
selections still occupy distinct slots. By contrast, a [lexical
variable](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/eval.cc#L1057-L1074)
can reuse an initialized binding in a list. A [name supplied by
`with`](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/eval.cc#L924-L932)
does not get this shortcut.

NixLean models this distinction in [delay](../NixLean/Runtime/Types.lean)
and [nestedEqual](../NixLean/Eval/Operators.lean). In
[Lix 2.95.4](https://git.lix.systems/lix-project/lix), see
`lix/libexpr/eval.cc` at `EvalState::eqValues`. It compares
`pointerEqProxy()` for functions and short-circuits on matching proxies
for lists and sets. The proxy in `lix/libexpr/value.hh` uses the raw value.
Copying a function into a second slot can preserve this proxy.

## Observable forcing

```nix
let
  b = builtins;
  bad = b.trace "failure" (throw "bad");
  s = { inherit bad; };
in [ (b.tryEval bad) (b.tryEval s.bad) (b.tryEval bad) ]
```

All three attempts fail. The trace fires once under Nix and NixLean,
three times under Lix. Nix [records the failed force](https://github.com/NixOS/nix/blob/2.35.6/src/libexpr/eval.cc#L2214-L2267)
and rethrows an ordinary error on a subsequent demand. Its recovery
path distinguishes interruptions and recoverable failures. Lix restores
a suspended thunk on exception in `lix/libexpr/eval-inline.hh` at
`EvalState::forceValue`. The [NixLean force routine](../NixLean/Eval/Force.lean)
keeps language failures and treats resource limits separately.

With the same bindings, comparing `[s] == [s]` succeeds without demanding
`bad`. Comparing `s == s` in Nix descends into the field and forces it
before the address check. Lix can accept matching set proxies earlier.
These observations constrain optimizations such as eliminating a shared
binding or merging two selections.

## Regression suite

[Tests/Projection.py](../Tests/Projection.py) uses the existing
[differential sandbox](DIFFERENTIAL.md), one process at a time, with
a six-second timeout per invocation. It checks ordered traces, typed
results, errors and exit statuses against fixed expectations for each
reference version. The Lix expectations remain separate from the
authoritative Nix results.

```sh
nix develop
python3 Tests/Projection.py
python3 Tests/Projection.py --show pair.direct.child
python3 Tests/Projection.py --case ancestor. --case retry.
```

Repeat `--binary` to check two builds in the same run. Set `LIX` or
`--lix` for the Lix controls. Missing Lix is reported. The command prints
each binary digest and rejects changes during the run.

* 36 operand pairs × 3 payloads give 108 observations. The payload is
  a function, a set with a throwing child or a direct throw. Each
  expression returns seven `tryEval` records in order, for direct equality,
  equality inside a list, membership, equality inside a set, and deep
  forcing of the left, right and left operands. A caught error remains
  distinct from a successful Boolean false.
* 14 ancestor controls cover nested sets, lists, lexical bindings,
  projections, finite observations of recursive structures and
  functions. Six retry controls distinguish a shared failure, fresh
  calls, separate outer thunks and an unforced error path.
* Eight scalar cases check lexical scope, captured arguments, forward
  references and guarded or demanded errors. Four extra expressions and
  four ancestor cases must be rejected explicitly by the scalar VM.
  Both the supported and unsupported groups run in each of the four VM
  switch settings. A rejection is a scope check and contributes no
  evidence of VM support for compound equality.

On Darwin the release build agreed with Nix on all 140
interpreter cases. It also passed 32 supported VM observations
and 32 expected rejections. Lix differed from Nix on 112 cases, comprising
94 pair cases, all 14 ancestor controls and four retries. This includes
three explicit rejections of `__overrides`. The inputs deliberately expose
sharing and repeated failure. The proportion of different outcomes says
little about compatibility on ordinary programs. None of these tests
establishes a proof of evaluator equivalence.
