import NixLean.Eval.Builtins.Strings

namespace NixLean.Runtime

/-- The CLI models a store at /nix/store. This checks syntax alone. It never
    registers, opens, realizes or substitutes an object. -/
def storeKey (raw : String) : Option String := do
  guard (raw.startsWith "/")
  let key := normalize "/" raw
  guard (key.startsWith (storeDir ++ "/"))
  let rest := key.drop (storeDir.length + 1)
  let hash := (rest.take 32).toString
  guard (hash.length == 32 && hash.all (fun c =>
    "0123456789abcdfghijklmnpqrsvwxyz".toList.contains c))
  let tail := rest.drop 32
  guard (tail.startsWith "-")
  let name := (tail.drop 1).toString
  guard (!name.isEmpty && name.utf8ByteSize ≤ 211)
  guard (name != "." && name != ".." && !name.startsWith ".-" && !name.startsWith "..-")
  guard (name.all (fun c => c.isAlphanum || "+-._?=".toList.contains c))
  return key

private def fieldFlag (ops : Ops) (p : Pos) (attrs : Attrs) (k : String) : EvalM Bool := do
  let some a := attrs.get? k | return false
  asBool p (← ops.force p a)

def appendContext (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let s ← stringArg ops p a
  let m ← attrsArg ops p b
  internName "allOutputs"
  if m.isEmpty then return .str s
  unless (← get).config.readOnly do
    failAt p "unsupported" "nonempty appendContext needs Nix store validation or --read-only"
  let mut context := s.context
  for (raw, a) in ← symbolOrder m do
    let some key := storeKey raw | failAt p "context" s!"invalid store path '{raw}'"
    let entry ← attrsArg ops p a
    if ← fieldFlag ops p entry "path" then context := .path key :: context
    if ← fieldFlag ops p entry "allOutputs" then
      unless raw.endsWith ".drv" do failAt p "context" "allOutputs requires a derivation"
      context := .allOutputs key :: context
    if let some items := entry.get? "outputs" then
      let outputs ← listArg ops p items
      if !outputs.isEmpty && !raw.endsWith ".drv" then
        failAt p "context" "a named output requires a derivation"
      for item in outputs do
        let name ← asName p (← ops.force p item)
        if name.contains '!' then failAt p "unsupported" "dynamic output contexts"
        context := .output key name :: context
  return .str { s with context := Context.distinct context }

def contextOutputs (ops : Ops) (p : Pos) (add : Bool) (a : Addr) : EvalM Value := do
  let s ← ops.coerce p false true (← ops.force p a)
  if !add then return .str s.discardOutputs
  let some result := s.addOutputs
    | failAt p "context" "expected a single derivation in the string context"
  return .str result

end NixLean.Runtime
