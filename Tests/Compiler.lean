import NixLean.Compiler.Pipeline
import NixLean.Syntax.Parser

open NixLean NixLean.Core

private inductive Expected where
  | value (x : Scalar)
  | fault (category : String)
  | unsupported
  deriving Repr

private def cases : List (String × Expected) := [
  ("42", .value (.int 42)),
  ("-5 / 2", .value (.int (-2))),
  ("(0 - 5) / (-2)", .value (.int 2)),
  ("(1 + 6) * 6", .value (.int 42)),
  ("(1 + 6) * 6 == 42", .value (.bool true)),
  ("1 != false", .value (.bool true)),
  ("assert true; null", .value .null),
  ("assert false; 4", .fault "assertion"),
  ("1 / 0", .fault "division"),
  ("false / 0", .fault "division"),
  ("1 + 9223372036854775807", .fault "overflow"),
  ("(-9223372036854775807 - 1) / (-1)", .fault "overflow"),
  ("-(-9223372036854775807 - 1)", .fault "overflow"),
  ("(-9223372036854775807 - 1) - 1", .fault "overflow"),
  ("4294967296 * 4294967296", .fault "overflow"),
  ("-9223372036854775807 - 1", .value (.int Int64.minValue)),
  ("if true then 42 else throw \"bad\"", .value (.int 42)),
  ("if false then abort \"bad\" else 42", .value (.int 42)),
  ("if 3 < 4 && !false then 42 else 1 / 0", .value (.int 42)),
  ("if 3 then 1 else 2", .fault "type"),
  ("true && 1", .fault "type"),
  ("false && abort \"bad\"", .value (.bool false)),
  ("true || abort \"bad\"", .value (.bool true)),
  ("false -> 1", .value (.bool true)),
  ("true -> 1", .fault "type"),
  ("true + (throw \"bad\")", .fault "type"),
  ("true * (throw \"bad\")", .fault "throw"),
  ("(throw \"bad\") > (abort \"bad\")", .fault "abort"),
  ("(throw \"bad\") <= (abort \"bad\")", .fault "abort"),
  ("(throw \"bad\") >= (abort \"bad\")", .fault "throw"),
  ("(throw \"bad\") < (abort \"bad\")", .fault "throw"),
  ("1 <= 1", .value (.bool true)),
  ("2 >= 3", .value (.bool false)),
  ("false < true", .fault "type"),
  ("\"abc\" < \"abd\"", .value (.bool true)),
  ("\"hello\" + \" 你好!\n\"", .value (.str "hello 你好!\n")),
  ("builtins.throw \"bad\"", .fault "throw"),
  ("builtins.abort \"bad\"", .fault "abort"),
  ("builtins.null", .value .null),
  ("throw false", .fault "type"),
  ("throw (abort \"inner\")", .fault "abort"),
  ("throw (1 / 0)", .fault "division"),
  ("false || 1", .fault "type"),
  ("let x = 20; y = 22; in x + y", .value (.int 42)),
  ("let x = y + 2; y = z * 2; z = 20; in x", .value (.int 42)),
  ("let x = throw \"bad\"; in 42", .value (.int 42)),
  ("let x = 40; in let y = x; in let x = 2; in x + y", .value (.int 42)),
  ("let true = false; in if true then 0 else 42", .value (.int 42)),
  ("let true = false; in builtins.true", .value (.bool true)),
  ("let null = 42; in null", .value (.int 42)),
  ("let x = 21; in x + x", .value (.int 42)),
  ("let x = 21; in (x: x + x) x", .value (.int 42)),
  ("(x: (y: x + y) 22) 20", .value (.int 42)),
  ("(x: 42) (throw \"bad\")", .value (.int 42)),
  ("let x = (x: x) 42; in x", .value (.int 42)),
  ("let x = let x = 42; in x; in x", .value (.int 42)),
  ("let x = x; in 42", .unsupported),
  ("let x = y; y = x; in x", .unsupported),
  ("let throw = 3; in throw \"bad\"", .unsupported),
  ("let __sub = 3; in -4", .unsupported),
  ("let __curPos = 1; in __curPos", .unsupported),
  ("(__curPos: __curPos) 42", .unsupported),
  ("if true then 1 else []", .unsupported),
  ("x: x", .unsupported),
  ("1.5", .unsupported),
  ("{ a = 1; }", .unsupported)
]

private def checkOutcome (source : String) (out : Outcome) (expected : Expected) : IO Unit := do
  let pass := match out, expected with
    | .ok value, .value wanted => value == wanted
    | .error d, .fault wanted => d.category == wanted
    | _, _ => false
  unless pass do
    throw <| IO.userError s!"{source} expected {repr expected}, got {repr out}"

private def checkLimits : IO Unit := do
  let code := VM.Code.branch {} .halt .halt .halt
  let .ok () := VM.check code 4 1 | throw <| IO.userError "rejected program at exact limits"
  for (n, d) in [(0, 10), (3, 1), (10, 0)] do
    let .error err := VM.check code n d | throw <| IO.userError "accepted oversized program"
    unless err.category == "resource" do throw <| IO.userError s!"unexpected guard failure {err}"
  for malformed in [VM.Code.halt, .load 0 .halt, .unary {} .neg .halt, .binary {} .add .halt, code] do
    checkOutcome "malformed code" (VM.execute malformed) (.fault "other")
  let wide := List.replicate 1025 (Binding.assign (.named "x") (Expr.int 0))
  let .error err := Pipeline.lower (.letIn wide (.int 0))
    | throw <| IO.userError "accepted oversized scope"
  unless err.category == "resource" do throw <| IO.userError s!"unexpected scope failure {err}"

/-- Deliberately use only the VM here. The mathematical denotation need not
    memoize, so evaluating it directly would duplicate work exponentially. -/
private def checkSharing : IO Unit := do
  let mut term := Term.var {} "x"
  for _ in [:40] do
    term := .let1 "x" (.binary {} .add (.var {} "x") (.var {} "x")) term
  let code := Pipeline.compile (.let1 "x" (.literal (.int 1)) term) true
  checkOutcome "shared doubling" (VM.execute code) (.value (.int 1099511627776))

def main : IO Unit := do
  checkLimits
  checkSharing
  for (source, expected) in cases do
    let tree ← IO.ofExcept (parse source "compiler-test")
    match Pipeline.lower tree, expected with
    | .error d, .unsupported =>
      unless d.category == "unsupported" do throw <| IO.userError s!"{source} {d}"
    | .error d, _ => throw <| IO.userError s!"{source} {d}"
    | .ok _, .unsupported => throw <| IO.userError s!"unexpectedly accepted {source}"
    | .ok t, _ =>
      checkOutcome source (eval t []) expected
      for opts in [({} : Optimizations), .disabled, ⟨true, false⟩, ⟨false, true⟩] do
        checkOutcome source (eval (optimize opts t) []) expected
        let code := Pipeline.compileWith t opts
        checkOutcome source (VM.execute code) expected
        match Pipeline.execute code, expected with
        | .ok text, .value v =>
          unless text == Pipeline.scalarJSON v do throw <| IO.userError s!"{source} got {text}"
        | .error d, .fault wanted =>
          unless d.category == wanted do throw <| IO.userError s!"{source} {d}"
        | _, _ => throw <| IO.userError s!"unexpected VM result for {source}"
  IO.println s!"{cases.length} scalar tests passed"
