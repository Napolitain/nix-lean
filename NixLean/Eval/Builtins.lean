import NixLean.Eval.Interpreter
import NixLean.Eval.Files
import NixLean.Eval.Intersection
import NixLean.Eval.Builtins.Context
import NixLean.Eval.Builtins.Json
import NixLean.Eval.Builtins.Toml
import NixLean.Eval.Builtins.Regex
import NixLean.Eval.Builtins.Derivation
import NixLean.Eval.Builtins.ReadOnly
import NixLean.Eval.Builtins.Source
import NixLean.Eval.Builtins.Hash
import NixLean.Eval.Builtins.Versions

namespace NixLean.Runtime

private def attempt (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let success ← try
      discard <| ops.force p a
      pure true
    catch err =>
      if err.category == "throw" || err.category == "assertion" || err.category == "search" then pure false else throw err
  internName "success"
  let flag ← ready (.bool success)
  return ← newAttrs (.ofList [("success", flag), ("value", if success then a else flag)])

private def traceValue (ops : Ops) (p : Pos) (root : Addr) (v : Value) : EvalM Unit := do
  let msg ← match v with
    | .str s => pure s
    | _ => (ops.render p .trace [root] v).run' {}
  IO.eprintln ("trace: " ++ msg.text)

private def hasKind (ops : Ops) (p : Pos) (kind : String) (a : Addr) : EvalM Value :=
  return .bool ((← ops.force p a).kind == kind)

/-- The name is compared with the alternatives in this order. The builtins that
    nixpkgs calls most often come first. -/
def builtinTable (fastIntersect : Bool) : Primitives := fun ops p name args => do
  match name, args with
  | "elemAt", [a, b] => elemAt ops p (← listArg ops p a) (← asInt p (← ops.force p b))
  | "head", [a] => elemAt ops p (← listArg ops p a) 0
  | "isAttrs", [a] => hasKind ops p "set" a
  | "isList", [a] => hasKind ops p "list" a
  | "isFunction", [a] => hasKind ops p "lambda" a
  | "mapAttrs", [a,b] => mapAttrs ops p a b
  | "map", [a,b] | "filter", [a,b] => mapOrFilter ops p (name == "filter") a b
  | "getAttr", [a,b] | "hasAttr", [a,b] =>
    let key ← asName p (← ops.force p a)
    let m ← attrsArg ops p b
    internName key
    if name == "hasAttr" then return .bool (m.contains key)
    ops.force p (← requireField p m key)
  | "all", [a,b] | "any", [a,b] => anyAll ops p (name == "any") a b
  | "length", [a] => return .int (← asList p (← ops.force p a)).size
  | "concatLists", [a] => concatLists ops p none a
  | "concatMap", [a,b] => concatLists ops p (some a) b
  | "removeAttrs", [a,b] => removeAttrs ops p a b
  | "isString", [a] => hasKind ops p "string" a
  | "isBool", [a] => hasKind ops p "bool" a
  | "isInt", [a] => hasKind ops p "int" a
  | "isNull", [a] => hasKind ops p "null" a
  | "isPath", [a] => hasKind ops p "path" a
  | "isFloat", [a] => hasKind ops p "float" a
  | "import", [a] | "readFile", [a] | "pathExists", [a] | "readDir", [a] | "readFileType", [a] =>
    fileOp ops p name a
  | "scopedImport", [scope, path] => fileOp ops p "import" path (some scope)
  | "findFile", [a,b] => findFile ops p a b
  | "compareVersions", [a,b] => compareVersions ops p a b
  | "splitVersion", [a] => splitVersion ops p a
  | "parseDrvName", [a] => parseDrvName ops p a
  | "bitAnd", [a,b] => bitwise ops p .and a b
  | "bitOr", [a,b] => bitwise ops p .or a b
  | "bitXor", [a,b] => bitwise ops p .xor a b
  | "derivation", [a] => derivation ops p a
  | "path", [a] => sourceBuiltin ops p a
  | "filterSource", [a,b] => filterSource ops p a b
  | "toFile", [a,b] => textObject ops p a b
  | "placeholder", [a] => placeholder ops p a
  | "hashString", [a,b] => hashInput ops p false a b
  | "hashFile", [a,b] => hashInput ops p true a b
  | "derivationStrict", [a] => derivationStrict ops p a
  | "genericClosure", [a] => genericClosure ops p a
  | "zipAttrsWith", [a,b] => zipAttrsWith ops p a b
  | "getEnv", [a] =>
    let key ← asName p (← ops.force p a)
    let some host := (← get).config.host | return .string ""
    return .string ((← host.getEnv key).getD "")
  | "toPath", [a] =>
    toPathString ops p a
  | "tryEval", [a] => attempt ops p a
  | "throw", [a] | "abort", [a] =>
    let s ← ops.coerce p false true (← ops.force p a)
    failAt p name s.text
  | "warn", [a,b] =>
    let message ← asStr p (← ops.force p a)
    IO.eprintln ("evaluation warning: " ++ message.text)
    ops.force p b
  | "trace", [a,b] =>
    traceValue ops p a (← ops.force p a)
    ops.force p b
  | "seq", [a,b] =>
    discard <| ops.force p a
    ops.force p b
  | "deepSeq", [a,b] =>
    discard <| ops.deep p {} a
    ops.force p b
  | "typeOf", [a] => return .string (← ops.force p a).kind
  | "toString", [a] => return .str (← ops.coerce p true false (← ops.force p a))
  | "toJSON", [a] => return .str (← (ops.render p .toJSON [] (← ops.force p a)).run' {})
  | "tail", [a] =>
    let xs ← listArg ops p a
    if xs.isEmpty then failAt p "index" "tail of an empty list"
    return .list (xs.extract 1)
  | "elem", [a,b] => elem ops p a b
  | "foldl'", [a,b,c] => foldStrict ops p a b c
  | "genList", [a,b] => genList ops p a b
  | "sort", [a,b] => sortList ops p a b
  | "partition", [a,b] => partition ops p a b
  | "groupBy", [a,b] => groupBy ops p a b
  | "listToAttrs", [a] => listToAttrs ops p a
  | "attrNames", [a] => attrNames ops p a
  | "attrValues", [a] => return .list (← attrsArg ops p a).values.toArray
  | "unsafeGetAttrPos", [a,b] =>
    let key ← asName p (← ops.force p a)
    let (_, sites) ← fieldsWithSites p (← ops.force p b)
    internName key
    if let some origin := sites.get? key then return ← positionValue origin
    return .null
  | "catAttrs", [a,b] => catAttrs ops p a b
  | "intersectAttrs", [a,b] =>
    let left ← attrsArg ops p a
    let (right, sites) ← fieldsWithSites p (← ops.force p b)
    return ← newAttrs (intersectFields fastIntersect left right) (intersectSites fastIntersect left sites)
  | "functionArgs", [a] => functionArgs ops p a
  | "add", [a,b] | "sub", [a,b] | "mul", [a,b] | "div", [a,b] =>
    let op := match name with
      | "add" => BinOp.add
      | "sub" => .sub
      | "mul" => .mul
      | _ => .div
    arithmetic p op (← ops.force p a) (← ops.force p b)
  | "lessThan", [a,b] => return .bool (← ops.less p (← ops.force p a) (← ops.force p b))
  | "match", [a,b] => regexMatch ops p a b
  | "split", [a,b] => regexSplit ops p a b
  | "fromTOML", [a] => TomlInput.fromTOML p (← asName p (← ops.force p a))
  | "fromJSON", [a] => JsonInput.fromJSON p (← asName p (← ops.force p a))
  | "stringLength", [a] => stringLen ops p a
  | "substring", [a,b,c] => substring ops p a b c
  | "concatStringsSep", [a,b] => concatStringsSep ops p a b
  | "replaceStrings", [a,b,c] => replaceStrings ops p a b c
  | "baseNameOf", [a] | "dirOf", [a] => pathPart ops p (name == "baseNameOf") a
  | "hasContext", [a] => return .bool (!(← stringArg ops p a).context.isEmpty)
  | "getContext", [a] => getContext (← stringArg ops p a)
  | "unsafeDiscardStringContext", [a] =>
    return .string (← ops.coerce p false true (← ops.force p a)).text
  | "unsafeDiscardOutputDependency", [a] => contextOutputs ops p false a
  | "addDrvOutputDependencies", [a] => contextOutputs ops p true a
  | "appendContext", [a,b] => appendContext ops p a b
  | "ceil", [a] | "floor", [a] => rounded p (name == "ceil") (← ops.force p a)
  | "addErrorContext", [a,b] =>
    try ops.force p b
    catch err =>
      if err.category == "resource" || err.category == "unsupported" then throw err
      let extra ← ops.coerce p false false (← ops.force p a)
      throw { err with message := extra.text ++ ": " ++ err.message }
  | _, _ => failAt p "unsupported" s!"builtins.{name} is not implemented"

def builtins : Primitives := builtinTable true

end NixLean.Runtime
