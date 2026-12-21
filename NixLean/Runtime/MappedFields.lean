import NixLean.Runtime.Types
import NixLean.Runtime.FieldIndex

namespace NixLean.Runtime

/-- Cache the immutable cell, never the address. A hit returns exactly the
    cell we would have constructed, including an empty string context. -/
def fieldCell (key : String) (table : FieldNames) : Cell × FieldNames :=
  match table.get? key with
  | some cell => (cell.val, table)
  | none =>
    let cell : Cell := .evaluated (.ok (.string key))
    (cell, table.insert key ⟨cell, rfl⟩)

@[inline] def mappedCall (compact : Bool) (fn x y : Addr) : Work :=
  if compact then .call2 fn x y else .call fn [x, y]

def fieldName (compact : Bool) (key : String) : EvalM Addr := do
  if !compact then return ← ready (.string key)
  let cell ← modifyGet fun s : Machine =>
    let (c, names) := fieldCell key s.fieldNames
    (c, { s with fieldNames := names })
  alloc cell

structure MappedBatch where
  heap : Array Cell
  names : FieldNames

def nameCell (compact : Bool) (k : String) (table : FieldNames) : Cell × FieldNames :=
  if compact then fieldCell k table else (.evaluated (.ok (.string k)), table)

def appendMapped (compact : Bool) (f : Addr) (s : MappedBatch) (k : String) (v : Addr) :
    MappedBatch :=
  let (key, names) := nameCell compact k s.names
  let work := mappedCall compact f s.heap.size v
  ⟨(s.heap.push key).push (.suspended work), names⟩

def appendZipped (compact : Bool) (f : Addr) (s : MappedBatch) (k : String) (vs : List Addr) :
    MappedBatch :=
  let (key, names) := nameCell compact k s.names
  let values : Cell := .evaluated (.ok (.list vs.reverse.toArray))
  let work := mappedCall compact f s.heap.size (s.heap.size + 1)
  ⟨((s.heap.push key).push values).push (.suspended work), names⟩

/-- Only use a fixed-width batch when every allocation fits. Otherwise
    the caller runs the checked loop, including any successful prefix. -/
@[inline] def mappedBatch {α : Type} (fields : Std.TreeMap String α) (stride : Nat)
    (step : MappedBatch → String → α → MappedBatch) (s : Machine) : Option Attrs × Machine :=
  let base := s.heap.size
  if s.config.linearFields && base + stride * fields.size ≤ s.config.maxCells then
    let index := fieldIndex fields (base + (stride - 1)) stride
    let out := fields.foldl step ⟨s.heap, s.fieldNames⟩
    (some index, { s with heap := out.heap, fieldNames := out.names })
  else (none, s)

end NixLean.Runtime
