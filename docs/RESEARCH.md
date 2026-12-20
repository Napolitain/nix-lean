# Compatibility baseline and prior work

The oracle is **Nix 2.35.6** from the nixpkgs revision in [flake.lock](../flake.lock).
It takes precedence over examples in prose and other implementations.
Run `mkdir -p .work`, then `nix build --out-link .work/nix-src .#nix-source`
and `nix build --out-link .work/lix-src .#lix-source` to obtain the exact
sources. The [2.35 manual](https://nix.dev/manual/nix/2.35/language/)
is a useful guide to that release series. The [stable manual](https://nix.dev/manual/nix/stable/language/)
can change independently.

## Semantics to preserve

* [Dolstra, chapter 4, especially §4.3](https://edolstra.github.io/pubs/phd-thesis.pdf#page=79)
  describes reductions, substitution for recursive bindings, good normal
  forms, failures and nontermination. It also discusses maximal term sharing.
  An environment of addresses can implement deferred substitution without
  copying syntax. The modern implementation makes certain effects of sharing
  observable, which matters for subsequent optimizations.
* [Nix 2.35.6 libexpr](https://github.com/NixOS/nix/tree/2.35.6/src/libexpr)
  splits tokenization and grammar across lexer.l and parser.y. Compare
  ExprVar::maybeThunk, ExprAttrs::eval, ExprLet::eval, ExprSelect::eval,
  EvalState::eqValues and the forceValue inline code. The evaluator forces
  both operands before a nested pointer identity shortcut. It evaluates
  direct equality operands into separate values. Failed thunks can retain
  exceptions. primops.cc distinguishes catchable assertions and throws from
  type errors, recursion and abort.
* The [operator reference](https://nix.dev/manual/nix/2.35/language/operators)
  documents precedence, checked arithmetic and nested identity. The grammar
  and primitive implementations also determine demand order when multiple
  errors are possible. Upstream reuses shadowable names for some operators.
* [Lix 2.95.4](https://git.lix.systems/lix-project/lix) separates eval-expr.cc
  from eval.cc. Its eval-inline.hh saves a thunk, marks it as in progress and
  restores it on failure. Its dynamic attribute evaluation guards against
  observing a partially constructed set. These are reasons to compare the
  implementations separately.
* [Snix's draft specification](https://snix.dev/docs/reference/nix-language/language-spec/)
  emphasizes nixpkgs compatibility. Its [issues catalogue](https://snix.dev/docs/components/eval/nix-language-issues/)
  calls out merge order and dynamic attributes. Its [VM loop](https://snix.dev/docs/components/eval/vm-loop/)
  uses explicit execution frames to avoid host recursion during forcing.
  [Binding compilation](https://snix.dev/docs/components/eval/compilation-of-bindings/)
  suggests separating static nesting from runtime capture. Its
  [performance notes](https://snix.dev/docs/components/eval/known-optimisation-potential/)
  flag capture costs and opportunities to avoid needless allocation.
  We pinned the [VM implementation](https://git.snix.dev/snix/snix/src/commit/a05e4a25ebd76e6995d4fe43f204157c63e114f4/snix/eval/src/vm/mod.rs)
  at `a05e4a25` for the CLI comparison. The [fixture sweep](DIFFERENTIAL.md#optional-upstream-fixture-sweep)
  separates Snix's own cases from those based on Nix 2.3.16, and uses
  today's pinned Nix oracle to evaluate both sets.
* The [Lean reference](https://lean-lang.org/doc/reference/latest/) covers
  kernel checking, compilation and reference counting. Verify details with
  the pinned compiler. Passing a whole old heap across a write can lose
  uniqueness and cause array copies. Measure the scaling of actual code.

### Observations from the pinned executable

Run `nix eval --json --expr '…'` with the following inputs.

| Expression | Result or diagnostic | Design implication |
|---|---|---|
| `let x = throw "unused"; in 42` | 42 | Suspend RHSs |
| `if true then 42 else missing` | Undefined variable | Bind names before removing branches |
| `let x = x; in x` | Infinite recursion | Detect reentry, which the thesis models as lack of a normal form |
| `let ones = [1] ++ ones; in ones` | Infinite recursion | Both list spines are demanded |
| `let f = x: x; g = x: x; in [(f == f) ({a=f;} == {a=f;}) ({a=f;} == {a=g;})]` | [false,true,false] | Preserve nested identity |
| `let x = builtins.trace "once" (throw "fail"); in [(builtins.tryEval x) (builtins.tryEval x)]` | Two failures, one trace | Preserve memoized failures |
| `let true = 0; null = 2; in [true null]` | [0,2] | Resolve constants through scope |
| `(-5) / 2` | −2 | Truncate towards zero |
| `-9223372036854775808` | Invalid positive literal | Check the token before unary negation |
| `let x = 1; in with { x=2; }; x` | 1 | Static scope takes precedence over dynamic lookup |

## Related formalizations

[NixParserLean](https://github.com/kmrasmussen/nixparserlean) already
models syntax, validation, lowering and a small evaluator in Lean. Its README
lists proofs of semantic properties outside its current goals.
[Nix.lean](https://github.com/Anderssorby/Nix.lean) is another experimental
Lean implementation. [Garnix](https://github.com/Septias/garnix) explores a
parser, language server and type inference. These are useful comparisons.
The search does not establish that no other formalizations exist.

All implementation code here is independently written. The upstream projects
retain their own copyright and licenses. No upstream evaluator, compatibility
corpus or nixpkgs library tree is vendored into this project.
