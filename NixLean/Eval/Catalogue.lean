import NixLean.Builtins
import NixLean.Runtime.Types

namespace NixLean.Runtime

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
