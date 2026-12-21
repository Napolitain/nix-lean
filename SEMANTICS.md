# Semantics

The compatibility target is the behavior of Nix 2.35.6. A proof about a
Lean specification establishes a statement in that model. Relating the
model to upstream Nix also requires comparison with the pinned executable
and scrutiny of the specification. [Research notes](docs/RESEARCH.md)
summarize the language reference, the original calculus and several
implementation-dependent observations.

## What can a program observe?

For a closed expression, record a demanded value or diagnostic, together
with ordered traces when present. The observer matters. A function can
be applied to arguments. A recursive set can be observed through a finite
selection. A string's text, context and behavior under coercion are
different observations. A proof of one observation does not imply
indistinguishability under arbitrary Nix contexts.

| Input | Observation | Reason |
|---|---|---|
| `let x = throw "unused"; in 42` | `42` | Allocating an expression leaves its work suspended |
| `if true then 42 else missing` | Undefined variable | Static binding visits the unused branch |
| `let x = x; in x` | Recursive forcing | The second demand reaches an active cell |
| `let xs = [1] ++ xs; in xs` | Recursive forcing | Concatenation requires both list spines |
| `let x = { next = x; n = 42; }; in x.next.n` | `42` | A set can expose a field before its members are forced |
| `builtins.length [ (throw "bad") ]` | `1` | The list spine suffices |
| `let x = 1; in with { x = 2; }; x` | `1` | Lexical lookup precedes dynamic lookup |
| `let f = x: x; in [ (f == f) ([f] == [f]) ]` | `[false,true]` | A shared nested address is observable |
| `(-5) / 2` | `-2` | Integer division truncates toward zero |

[Examples and regression inputs](Tests) use observable expressions to
distinguish these outcomes, including the order of multiple errors.

## The interpreter contract

An environment contains lexical frames mapping names to heap addresses, a
separate chain of deferred `with` scopes, and a source directory. Closures
capture the environment of their definition. Application delays the argument
in the caller's environment. A pattern forces the argument to a set, checks
required and additional names, then installs defaults in the extended
environment. The alias denotes the original argument.

A recursive group creates all its lexical slots before evaluating its body.
A pending right-hand side closes over the whole group. Bare `inherit x`
refers to the outer scope. `inherit (e) x y` shares the source of the two
field lookups. A recursive set may also redirect lexical slots through
`__overrides`. A replacement field can have a different source site from
its old binding. Dynamic keys evaluate after static installation. A null
dynamic key contributes no member.

### Forcing

[Heap cells](NixLean/Runtime/Heap.lean) and [the actual forcing operation](NixLean/Eval/Force.lean)
implement these transitions. A completed outcome can be a value or a diagnostic.

| State at an address | What the demand does |
|---|---|
| Reserved | Report an internal error if observed before installation |
| Suspended work | Mark the cell active and execute the work |
| Active | Report recursive forcing |
| Completed outcome | Reuse the same outcome and increment the ready-read counter |

On success or a language failure, the active cell becomes completed.
Resource exhaustion restores the suspended job. The heap retains changes
that took place while the job was running. A retry in a test must supply
a sufficient new budget. The CLI ends the run when a resource error escapes.
An exception in a nested language computation differs from a host exception
outside the evaluator's diagnostic channel.

The pinned evaluator forces both nested values before its identity shortcut.
NixLean compares addresses at those same observation points. A top-level
function comparison is false. Selecting a field inside a list can create an
extra delayed computation. For example, with `f = x: x` and
`xs = { inherit f; }`, `[ xs.f ] == [ f ]` is false while
`builtins.attrValues xs == [ f ]` is true. These cases constrain alias
elimination and inlining. A field visited first in creation order can stop
an equality comparison before an error in a later field.

### Primitive values

* A source integer token describes a nonnegative decimal magnitude smaller
  than 2⁶³. Unary minus is separate. The interpreter checks arbitrary-precision
  intermediate results against −2⁶³ through 2⁶³−1. The scalar VM uses
  `Int64` values with checked operations. Division by zero and overflow
  have separate diagnostics.
* The wider interpreter uses Lean `Float` and a [decimal converter](NixLean/Runtime/Numbers.lean)
  with explicit rounding for input and JSON formatting. Mixed numeric
  operands use binary64. The [JSON numeral tests](docs/JSON-NUMBERS.md)
  compare exact decimal tokens and downstream derivation identities.
  Floating-point compatibility is tested empirically.
* Strings carry UTF-8 text and a set of dependencies represented as a list.
  A dependency names an opaque store object, all outputs of a derivation,
  or one named output. Concatenation unions these dependencies. Empty
  substrings retain the original context. Names used for selection must
  be context-free. The [read-only profile](docs/CONTEXTS.md) checks key
  syntax without claiming that objects exist.
* Ordinary paths normalize components relative to their defining source.
  [Interpolation](docs/PATH-INTERPOLATION.md) resolves the initial token and
  then normalizes the final join. A static `~/` path preserves its spelling
  after impure home expansion. The file provider normalizes it on access.
  A coercion requiring a store copy fails by default. In the explicit
  [read-only profile](docs/SOURCE-PATHS.md), successful encoding yields
  the computed path and its opaque dependency. Projection back to a
  stable local source requires `--source-view`. The
  [host provider contract](TRUSTED_COMPUTING_BASE.md) applies throughout.
* A lazy derivation shares a strict computation between output sets.
  Demanding a path under `--read-only` collects direct dependencies and
  resolves producer hashes within the evaluation. Unsupported addressing
  modes and unknown producer digests fail explicitly. A computed name
  makes no claim of store membership. See the [description semantics](docs/DESCRIPTION.md).

### Control and errors

Conditional evaluation, Boolean operators, defaults, and assertions
demand only the branches required by their semantics. Some operators
desugar through shadowable names. For example, `a <= b` compares `b`
with `a` first. Set update evaluates the right set before the left set.
Both list spines are evaluated before concatenation checks their types.
A failed direct equality assertion revisits its operands to explain the
difference. A suspended operand shared through a variable remains memoized.
The [comparator schedule](docs/SORT.md) can also change which failures and
traces appear, even for an already ordered list.

`tryEval` observes weak head normal form and catches explicit throws,
assertion failures and missing search entries in this subset. It does
not catch type errors, aborts, resource failures or unsupported operations.
`deepSeq` recursively forces members while keeping a visited-address set.

## Independent formal models

Two complementary models keep termination arguments explicit.

### Lazy calculus

[Lazy.Step](NixLean/Semantics/Lazy.lean) is an inductive relation over a
control state, heap, stack and history of force starts. The calculus has
integer atoms, indexed variables, closures, application, a recursive binder,
sequencing, raising and recovery. The relation is independent of the
[executable transition function](NixLean/Eval/Lazy.lean). A returned value
updates the active thunk through an explicit stack frame. Exceptions
also unwind update frames.

For any starting state `s`, state `u` and natural budget `f`, the
[correspondence theorem](NixLean/Proofs/Lazy.lean) states

```lean
run f s = some u ↔ ∃ n ≤ f, Evaluates s n u
```

Divergence means that no finite evaluation reaches a final result.
It is equivalent to exhaustion for **every** budget. Exhaustion of one
budget gives no such conclusion. The [examples](NixLean/Proofs/LazyExamples.lean)
include a proof of divergence for recursive function calls and a finite
recursive-forcing error for a self-reference. The sharing invariant covers
every finite prefix, even along a diverging computation. A complete run
settles each started job, including jobs that raised a language error.
This calculus has its own evaluator. A general translation from the full
Nix interpreter remains open.

### Scalar compiler

[Surface.Observes](NixLean/Semantics/Surface.lean) relates located syntax
and an environment to a scalar result or diagnostic. Simultaneous bindings
satisfy [equations](NixLean/Semantics/Bindings.lean) in the final environment.
Acyclic scheduling establishes existence and agreement of solutions for
accepted groups. The [scalar denotation](NixLean/Semantics/Scalar.lean)
uses names and delayed outcomes. The VM uses indexed slots and stack
instructions. Successful lowering defines the compiler's domain.

```lean
Surface.Observes e [] {} [] out ↔ VM.execute (compileWith t opts) = out
```

The statement assumes `lower e = .ok t`. It includes errors and every
setting of folding and pruning. The scalar fragment is first-order and
terminating. It accepts some immediate lambda applications and rejects
cyclic groups even if their body never needs the cycle. See
[compiler details](docs/COMPILER.md), the [direct engine comparison](docs/INTERPRETER-PROOF.md)
and [lexical sharing](docs/LEXICAL.md) for the different proof domains.

## Resource observations

The interpreter counts expression visits, call depth and allocated cells.
The VM checks total instruction count and block nesting before executing.
The program may pass one engine's limits and exceed the other's. A
well-defined comparison states both preconditions or records a resource
outcome separately. A wall timeout, out-of-memory termination or OS signal
is a harness result. None is a proof of program divergence.
