import NixLean.Eval.Interpreter

namespace NixLean.Runtime

private def attempt (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let success ← try
      discard <| ops.force p a
      pure true
    catch err =>
      if err.category == "throw" || err.category == "assertion" then pure false else throw err
  let flag ← ready (.bool success)
  return .attrs (.ofList [("success", flag), ("value", if success then a else flag)])

private def traceValue (ops : Ops) (p : Pos) (v : Value) : EvalM Unit := do
  let msg ← match v with
    | .str s => pure s
    | _ => ops.render p .trace [] v
  IO.eprintln ("trace: " ++ msg.text)

def builtins : Primitives := fun ops p name args => do
  match name, args with
  | "tryEval", [a] => attempt ops p a
  | "throw", [a] | "abort", [a] =>
    let s ← ops.coerce p false true (← ops.force p a)
    failAt p name s.text
  | "trace", [a,b] =>
    traceValue ops p (← ops.force p a)
    ops.force p b
  | "seq", [a,b] =>
    discard <| ops.force p a
    ops.force p b
  | "deepSeq", [a,b] =>
    discard <| ops.deep p {} a
    ops.force p b
  | "typeOf", [a] => return .string (← ops.force p a).kind
  | "toString", [a] => return .str (← ops.coerce p true false (← ops.force p a))
  | "toJSON", [a] => return .str (← ops.render p .toJSON [] (← ops.force p a))
  | "length", [a] => return .int (← asList p (← ops.force p a)).size
  | _, _ => failAt p "unsupported" s!"builtins.{name} is not implemented"

end NixLean.Runtime
