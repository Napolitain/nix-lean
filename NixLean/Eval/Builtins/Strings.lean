import NixLean.Eval.Builtins.Attrs

namespace NixLean.Runtime

def stringArg (ops : Ops) (p : Pos) (a : Addr) : EvalM NixString := do
  asStr p (← ops.force p a)

def stringLen (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let s ← ops.coerce p false true (← ops.force p a)
  return .int s.text.utf8ByteSize

def substring (ops : Ops) (p : Pos) (a b c : Addr) : EvalM Value := do
  let start ← asInt p (← ops.force p a)
  if start < 0 then failAt p "index" "negative substring offset"
  let len ← asInt p (← ops.force p b)
  let s ← ops.coerce p false true (← ops.force p c)
  let bytes := s.text.toUTF8
  let stop := if len < 0 then bytes.size else start.toNat + len.toNat
  let some text := String.fromUTF8? (bytes.extract start.toNat stop)
    | failAt p "unsupported" "substring splits a UTF-8 code point"
  return .str { s with text }

def concatStringsSep (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let sep ← stringArg ops p a
  let mut parts : Pieces := { sep := sep.text }
  for x in ← listArg ops p b do
    parts ← parts.push p (← ops.coerce p false true (← ops.force p x))
  let s := parts.finish
  return .str { s with context := (s.context ++ sep.context).eraseDups }

def replaceStrings (ops : Ops) (p : Pos) (a b c : Addr) : EvalM Value := do
  let froms ← listArg ops p a
  let tos ← listArg ops p b
  if froms.size != tos.size then failAt p "argument" "replacement lists have different lengths"
  let mut patterns := #[]
  for key in froms, replacement in tos do
    patterns := patterns.push ((← stringArg ops p key).text, replacement)
  let s ← stringArg ops p c
  let mut remainder := s.text.toSlice
  let mut out := ""
  let mut context := s.context
  for _ in [:s.text.length + 1] do
    let mut matched := false
    for (pat, addr) in patterns do
      if let some tail := remainder.dropPrefix? pat then
        let v ← stringArg ops p addr
        if out.utf8ByteSize + v.text.utf8ByteSize > 16777216 then
          failAt p "resource" "replacement result exceeds 16 MiB"
        out := out ++ v.text
        if !v.context.isEmpty then context := (context ++ v.context).eraseDups
        remainder := tail
        matched := !pat.isEmpty
        break
    if !matched then
      let some ch := remainder.front? | break
      if ch.toNat ≥ 128 && patterns.any (fun (pat, _) => pat.isEmpty) then
        failAt p "unsupported" "empty replacement pattern on multibyte text"
      checkBytes p (out.utf8ByteSize + ch.utf8Size)
      out := out.push ch
      remainder := remainder.drop 1
  return .str ⟨out, context⟩

def pathPart (ops : Ops) (p : Pos) (base : Bool) (a : Addr) : EvalM Value := do
  let v ← ops.force p a
  let s ← ops.coerce p false false v
  if base then
    let path := if s.text.endsWith "/" then (s.text.dropEnd 1).toString else s.text
    return .str { s with text := (path.splitOn "/").getLast?.getD "" }
  let parts := s.text.splitOn "/"
  let dir := if parts.length < 2 then "." else String.intercalate "/" parts.dropLast
  let dir := if dir.isEmpty then "/" else dir
  if v.isCorePath then return .corePath dir
  if let .path _ := v then return .path dir
  return .str { s with text := dir }

private structure ContextEntry where
  path : Bool := false
  allOutputs : Bool := false
  outputs : List String := []

def getContext (s : NixString) : EvalM Value := do
  internName "allOutputs"
  let mut deps : Std.TreeMap String ContextEntry := {}
  for d in s.context do
    match d with
    | .path key => deps := deps.insert key { deps.getD key {} with path := true }
    | .allOutputs key => deps := deps.insert key { deps.getD key {} with allOutputs := true }
    | .output key output =>
      let entry := deps.getD key {}
      deps := deps.insert key { entry with outputs := output :: entry.outputs }
  let mut result : Attrs := {}
  for (key, entry) in deps.toList do
    let mut attrs : Attrs := {}
    if entry.path then attrs := attrs.insert "path" (← ready (.bool true))
    if entry.allOutputs then attrs := attrs.insert "allOutputs" (← ready (.bool true))
    if !entry.outputs.isEmpty then
      let names := entry.outputs.eraseDups.mergeSort
      let values ← names.toArray.mapM fun name => ready (.string name)
      attrs := attrs.insert "outputs" (← ready (.list values))
    internName key
    result := result.insert key (← ready (← newAttrs attrs))
  return ← newAttrs result

def rounded (p : Pos) (up : Bool) (v : Value) : EvalM Value := do
  let x ← asFloat p v
  let y := if up then x.ceil else x.floor
  if !y.isFinite || y < -9223372036854775808.0 || y ≥ 9223372036854775808.0 then
    failAt p "overflow" "rounding outside the signed integer range"
  let i := y.toInt64.toInt
  if let .int n := v then
    if i != n then failAt p "overflow" "integer cannot be represented exactly as a float"
  return .int i

end NixLean.Runtime
