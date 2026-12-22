import NixLean.Runtime.Regex
import NixLean.Runtime.Types

namespace NixLean.Runtime

private def regexResult (p : Pos) : Except Regex.Error α → EvalM α
  | .ok value => pure value
  | .error (.invalid detail) => failAt p "regex" s!"invalid regular expression ({detail})"
  | .error (.unsupported feature) => failAt p "unsupported" s!"unsupported regex feature ({feature})"
  | .error (.resource limit) => failAt p "resource" limit
  | .error (.internal detail) => failAt p "internal" detail

/-- Nix compiles the pattern before forcing the second argument. -/
private def regexArgs (ops : Ops) (p : Pos) (a b : Addr) : EvalM (Regex.Program × String) := do
  let pattern ← asStr p (← ops.force p a)
  unless pattern.context.isEmpty do failAt p "type" "a regex pattern cannot refer to store paths"
  let (compiled, cache) := Regex.compileCached (← get).regexes pattern.text
  if let some regexes := cache then modify fun s => { s with regexes }
  let program ← regexResult p compiled
  let subject ← asStr p (← ops.force p b)
  return (program, subject.text)

private def captureList (captures : Regex.Captures) : EvalM Value := do
  let array ← captures.mapM fun value => ready (value.map Value.string |>.getD .null)
  return .list array

def regexMatch (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let (program, text) ← regexArgs ops p a b
  let some groups ← regexResult p (Regex.matchText program text) | return .null
  captureList groups

def regexSplit (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let (program, text) ← regexArgs ops p a b
  -- With no match upstream returns a singleton containing the original
  -- value. All strings constructed from matched ranges have empty contexts.
  let some split ← regexResult p (Regex.splitText program text) | return .list #[b]
  let mut result := Array.mkEmpty (2 * split.fields.size + 1)
  for (part, groups) in split.fields do
    result := result.push (← ready (.string part))
    result := result.push (← ready (← captureList groups))
  return .list (result.push (← ready (.string split.suffix)))

end NixLean.Runtime
