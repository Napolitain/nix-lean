import NixLean.Runtime.Types

namespace NixLean.Runtime

/-- Inventory from the pinned pure evaluator. A missing arity reserves the
    name and produces an explicit diagnostic on demand. -/
structure Entry where
  name : String
  globalName : String
  arity : Option Nat

def catalogue : List Entry := [
  ⟨"abort", "abort", some 1⟩,
  ⟨"add", "__add", some 2⟩,
  ⟨"addDrvOutputDependencies", "__addDrvOutputDependencies", none⟩,
  ⟨"addErrorContext", "__addErrorContext", some 2⟩,
  ⟨"all", "__all", some 2⟩,
  ⟨"any", "__any", some 2⟩,
  ⟨"appendContext", "__appendContext", some 2⟩,
  ⟨"attrNames", "__attrNames", some 1⟩,
  ⟨"attrValues", "__attrValues", some 1⟩,
  ⟨"baseNameOf", "baseNameOf", some 1⟩,
  ⟨"bitAnd", "__bitAnd", none⟩,
  ⟨"bitOr", "__bitOr", none⟩,
  ⟨"bitXor", "__bitXor", none⟩,
  ⟨"break", "break", none⟩,
  ⟨"builtins", "builtins", some 0⟩,
  ⟨"catAttrs", "__catAttrs", some 2⟩,
  ⟨"ceil", "__ceil", some 1⟩,
  ⟨"compareVersions", "__compareVersions", none⟩,
  ⟨"concatLists", "__concatLists", some 1⟩,
  ⟨"concatMap", "__concatMap", some 2⟩,
  ⟨"concatStringsSep", "__concatStringsSep", some 2⟩,
  ⟨"convertHash", "__convertHash", none⟩,
  ⟨"deepSeq", "__deepSeq", some 2⟩,
  ⟨"derivation", "derivation", none⟩,
  ⟨"derivationStrict", "derivationStrict", none⟩,
  ⟨"dirOf", "dirOf", some 1⟩,
  ⟨"div", "__div", some 2⟩,
  ⟨"elem", "__elem", some 2⟩,
  ⟨"elemAt", "__elemAt", some 2⟩,
  ⟨"false", "false", some 0⟩,
  ⟨"fetchGit", "fetchGit", none⟩,
  ⟨"fetchMercurial", "fetchMercurial", none⟩,
  ⟨"fetchTarball", "fetchTarball", none⟩,
  ⟨"fetchTree", "fetchTree", none⟩,
  ⟨"fetchurl", "__fetchurl", none⟩,
  ⟨"filter", "__filter", some 2⟩,
  ⟨"filterSource", "__filterSource", none⟩,
  ⟨"findFile", "__findFile", none⟩,
  ⟨"flakeRefToString", "__flakeRefToString", none⟩,
  ⟨"floor", "__floor", some 1⟩,
  ⟨"foldl'", "__foldl'", some 3⟩,
  ⟨"fromJSON", "__fromJSON", some 1⟩,
  ⟨"fromTOML", "fromTOML", none⟩,
  ⟨"functionArgs", "__functionArgs", some 1⟩,
  ⟨"genList", "__genList", some 2⟩,
  ⟨"genericClosure", "__genericClosure", none⟩,
  ⟨"getAttr", "__getAttr", some 2⟩,
  ⟨"getContext", "__getContext", some 1⟩,
  ⟨"getEnv", "__getEnv", none⟩,
  ⟨"getFlake", "__getFlake", none⟩,
  ⟨"groupBy", "__groupBy", some 2⟩,
  ⟨"hasAttr", "__hasAttr", some 2⟩,
  ⟨"hasContext", "__hasContext", some 1⟩,
  ⟨"hashFile", "__hashFile", none⟩,
  ⟨"hashString", "__hashString", none⟩,
  ⟨"head", "__head", some 1⟩,
  ⟨"import", "import", some 1⟩,
  ⟨"intersectAttrs", "__intersectAttrs", some 2⟩,
  ⟨"isAttrs", "__isAttrs", some 1⟩,
  ⟨"isBool", "__isBool", some 1⟩,
  ⟨"isFloat", "__isFloat", some 1⟩,
  ⟨"isFunction", "__isFunction", some 1⟩,
  ⟨"isInt", "__isInt", some 1⟩,
  ⟨"isList", "__isList", some 1⟩,
  ⟨"isNull", "isNull", some 1⟩,
  ⟨"isPath", "__isPath", some 1⟩,
  ⟨"isString", "__isString", some 1⟩,
  ⟨"langVersion", "__langVersion", none⟩,
  ⟨"length", "__length", some 1⟩,
  ⟨"lessThan", "__lessThan", some 2⟩,
  ⟨"listToAttrs", "__listToAttrs", some 1⟩,
  ⟨"map", "map", some 2⟩,
  ⟨"mapAttrs", "__mapAttrs", some 2⟩,
  ⟨"match", "__match", none⟩,
  ⟨"mul", "__mul", some 2⟩,
  ⟨"nixPath", "__nixPath", none⟩,
  ⟨"nixVersion", "__nixVersion", none⟩,
  ⟨"null", "null", some 0⟩,
  ⟨"parseDrvName", "__parseDrvName", none⟩,
  ⟨"parseFlakeRef", "__parseFlakeRef", none⟩,
  ⟨"partition", "__partition", some 2⟩,
  ⟨"path", "__path", none⟩,
  ⟨"pathExists", "__pathExists", some 1⟩,
  ⟨"placeholder", "placeholder", none⟩,
  ⟨"readDir", "__readDir", none⟩,
  ⟨"readFile", "__readFile", some 1⟩,
  ⟨"readFileType", "__readFileType", none⟩,
  ⟨"removeAttrs", "removeAttrs", some 2⟩,
  ⟨"replaceStrings", "__replaceStrings", some 3⟩,
  ⟨"scopedImport", "scopedImport", none⟩,
  ⟨"seq", "__seq", some 2⟩,
  ⟨"sort", "__sort", some 2⟩,
  ⟨"split", "__split", none⟩,
  ⟨"splitVersion", "__splitVersion", none⟩,
  ⟨"storeDir", "__storeDir", none⟩,
  ⟨"storePath", "__storePath", none⟩,
  ⟨"stringLength", "__stringLength", some 1⟩,
  ⟨"sub", "__sub", some 2⟩,
  ⟨"substring", "__substring", some 3⟩,
  ⟨"tail", "__tail", some 1⟩,
  ⟨"throw", "throw", some 1⟩,
  ⟨"toFile", "__toFile", none⟩,
  ⟨"toJSON", "__toJSON", some 1⟩,
  ⟨"toPath", "__toPath", none⟩,
  ⟨"toString", "toString", some 1⟩,
  ⟨"toXML", "__toXML", none⟩,
  ⟨"trace", "__trace", some 2⟩,
  ⟨"traceVerbose", "__traceVerbose", none⟩,
  ⟨"true", "true", some 0⟩,
  ⟨"tryEval", "__tryEval", some 1⟩,
  ⟨"typeOf", "__typeOf", some 1⟩,
  ⟨"unsafeDiscardOutputDependency", "__unsafeDiscardOutputDependency", none⟩,
  ⟨"unsafeDiscardStringContext", "__unsafeDiscardStringContext", some 1⟩,
  ⟨"unsafeGetAttrPos", "__unsafeGetAttrPos", none⟩,
  ⟨"warn", "__warn", none⟩,
  ⟨"zipAttrsWith", "__zipAttrsWith", none⟩
]

def globals : Std.HashSet String :=
  .ofList ("__curPos" :: catalogue.map (·.globalName))

def installGlobals : EvalM Attrs := do
  let root ← alloc .reserved
  let mut attrs : Attrs := {}
  let mut frame : Attrs := {}
  for e in catalogue do
    let a ← match e.name, e.arity with
      | "builtins", _ => pure root
      | "true", _ => ready (.bool true)
      | "false", _ => ready (.bool false)
      | "null", _ => ready .null
      | _, none => alloc (.suspended (.unavailable e.name))
      | _, some arity => ready (.prim e.name arity [])
    attrs := attrs.insert e.name a
    frame := frame.insert e.globalName a
  putCell root (.evaluated (.ok (.attrs attrs)))
  modify fun s => { s with globals := frame }
  return frame

end NixLean.Runtime
