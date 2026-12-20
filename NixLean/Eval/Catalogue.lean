import NixLean.Builtins
import NixLean.Runtime.Types

namespace NixLean.Runtime

def globals : Std.HashSet String :=
  .ofList ("__curPos" :: catalogue.map (·.globalName))

/-- The only reusable part of a fresh heap. It contains no evaluator state,
    host file operations, imports or user bindings. -/
structure GlobalsImage where
  heap : Array Cell
  frame : Attrs
  fields : Attrs

private def entryCell (e : Entry) : Cell :=
  match e.name, e.arity with
  | "storeDir", _ => .evaluated (.ok (.string storeDir))
  | "nixPath", _ => .suspended .lookupPath
  | "true", _ => .evaluated (.ok (.bool true))
  | "false", _ => .evaluated (.ok (.bool false))
  | "null", _ => .evaluated (.ok .null)
  | _, none => .suspended (.unavailable e.name)
  | _, some arity => .evaluated (.ok (.prim e.name arity []))

def makeGlobals (entries : List Entry) : GlobalsImage := Id.run do
  let mut heap : Array Cell := #[.reserved]
  let mut attrs : Attrs := {}
  let mut frame : Attrs := {}
  for e in entries do
    let a := if e.name == "builtins" then 0 else heap.size
    if a != 0 then heap := heap.push (entryCell e)
    attrs := attrs.insert e.name a
    frame := frame.insert e.globalName a
  return ⟨Heap.write heap 0 (.evaluated (.ok (.attrs attrs))), frame, attrs⟩

private def initialGlobals := makeGlobals catalogue

-- Keep the uncached path available for profiling with the same input.
@[noinline] private def chooseGlobals (reuse : Bool) (entries : List Entry) : GlobalsImage :=
  if reuse then initialGlobals else makeGlobals entries

def globalsFor (reuse : Bool) : GlobalsImage := chooseGlobals reuse catalogue

theorem globalsFor_eq (reuse : Bool) : globalsFor reuse = makeGlobals catalogue := by
  cases reuse <;> rfl

/-- Extend a private copy of the immutable image with this command's
    observations. No host value enters the shared cache. -/
private def addHost (image : GlobalsImage) (host : HostInputs) : GlobalsImage := Id.run do
  let ns := image.fields
  let t := image.heap.size
  let s := t + 1
  let heap := image.heap.push (.evaluated (.ok (.int host.time.toInt)))
  let heap := heap.push (.evaluated (.ok (.string host.system)))
  let ns := (ns.insert "currentTime" t).insert "currentSystem" s
  let frame := (image.frame.insert "__currentTime" t).insert "__currentSystem" s
  return ⟨Heap.write heap 0 (.evaluated (.ok (.attrs ns))), frame, ns⟩

def profileGlobals (config : Config) : GlobalsImage :=
  let image := globalsFor config.cacheGlobals
  match config.host with
  | none => image
  | some host => addHost image host

theorem profileGlobals_eq (config : Config) :
    profileGlobals {config with cacheGlobals := true} =
    profileGlobals {config with cacheGlobals := false} := by
  simp [profileGlobals, globalsFor_eq]

def installGlobals : EvalM Attrs := do
  unless (← get).heap.isEmpty do failAt {} "internal" "globals require a fresh heap"
  let image := profileGlobals (← get).config
  if image.heap.size > (← get).config.maxCells then failAt {} "resource" "heap cell limit exceeded"
  modify fun s => { s with heap := image.heap, globals := image.frame }
  return image.frame

end NixLean.Runtime
