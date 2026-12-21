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

private def overrideConstant (image : GlobalsImage) (name : String) (value : Value) : GlobalsImage :=
  match image.fields.get? name with
  | none => image
  | some addr => { image with heap := Heap.write image.heap addr (.evaluated (.ok value)) }

/-- A labelled compatibility profile, separate from the release identifier.
    2.18 is the minimum tested by the pinned nixpkgs entry. -/
def nixpkgsVersion := "2.18-compat-nixlean-0.1.0"

def profileGlobals (config : Config) : GlobalsImage :=
  let image := globalsFor config.cacheGlobals
  let image := if config.nixpkgsCompat then
      let image := overrideConstant image "nixVersion" (.string nixpkgsVersion)
      -- This selects the pinned language dialect. Primitive availability
      -- is checked independently of the language revision.
      overrideConstant image "langVersion" (.int 6)
    else image
  let image := if config.readOnly then
      let image := overrideConstant image "derivationStrict" (.prim "derivationStrict" 1 [])
      let image := overrideConstant image "toFile" (.prim "toFile" 2 [])
      let image := overrideConstant image "path" (.prim "path" 1 [])
      overrideConstant image "filterSource" (.prim "filterSource" 2 [])
    else image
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
