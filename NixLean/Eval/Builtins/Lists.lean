import NixLean.Eval.Operators
import NixLean.Eval.Builtins.PeekSort

namespace NixLean.Runtime

private def functionArg (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let f ← ops.force p a
  unless f.callable do typeError p "function" f
  return f

def listArg (ops : Ops) (p : Pos) (a : Addr) : EvalM (Array Addr) := do
  asList p (← ops.force p a)

def elemAt (ops : Ops) (p : Pos) (xs : Array Addr) (i : Int) : EvalM Value := do
  if i < 0 then failAt p "index" s!"negative list index {i}"
  let some a := xs[i.toNat]? | failAt p "index" s!"list index {i} out of bounds"
  ops.force p a

def elem (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  for x in ← listArg ops p b do
    let l ← ops.force p a
    let r ← ops.force p x
    if a == x then return .bool true
    if ← ops.equal p l r then return .bool true
  return .bool false

def mapOrFilter (ops : Ops) (p : Pos) (filtering : Bool) (a b : Addr) : EvalM Value := do
  let xs ← listArg ops p b
  if xs.isEmpty then return .list #[]
  let f ← functionArg ops p a
  let mut out := Array.emptyWithCapacity xs.size
  for x in xs do
    if filtering then
      if ← asBool p (← ops.apply p f x) then out := out.push x
    else
      out := out.push (← alloc (.suspended (.call a [x])) p)
  return .list out

def genList (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let n ← asInt p (← ops.force p b)
  if n < 0 then failAt p "index" "negative list length"
  discard <| functionArg ops p a
  if n.toNat > (← get).config.maxListLength then failAt p "resource" "list length limit exceeded"
  let mut xs := Array.emptyWithCapacity n.toNat
  for i in [:n.toNat] do
    let x ← ready (.int i)
    xs := xs.push (← alloc (.suspended (.call a [x])) p)
  return .list xs

def foldStrict (ops : Ops) (p : Pos) (a initial b : Addr) : EvalM Value := do
  let f ← functionArg ops p a
  let xs ← listArg ops p b
  let mut acc := initial
  for x in xs do
    let value ← appMany ops p f [acc, x]
    acc ← ready value
  ops.force p acc

def anyAll (ops : Ops) (p : Pos) (anyMode : Bool) (a b : Addr) : EvalM Value := do
  let f ← functionArg ops p a
  for x in ← listArg ops p b do
    let v ← asBool p (← ops.apply p f x)
    if v == anyMode then return .bool v
  return .bool (!anyMode)

def concatLists (ops : Ops) (p : Pos) (fn : Option Addr) (a : Addr) : EvalM Value := do
  let f ← fn.mapM (functionArg ops p)
  let mut out := #[]
  for x in ← listArg ops p a do
    let part ← match f with
      | none => listArg ops p x
      | some g => do asList p (← ops.apply p g x)
    if out.size + part.size > (← get).config.maxListLength then
      failAt p "resource" "concatenation exceeds list length limit"
    out := out ++ part
  return .list out

def partition (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let f ← functionArg ops p a
  let mut right := #[]
  let mut wrong := #[]
  for x in ← listArg ops p b do
    discard <| ops.force p x
    if ← asBool p (← ops.apply p f x) then right := right.push x else wrong := wrong.push x
  let yes ← ready (.list right)
  let no ← ready (.list wrong)
  return ← newAttrs (.ofList [("right", yes), ("wrong", no)])

def groupBy (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let f ← functionArg ops p a
  let mut groups : Std.TreeMap String (List Addr) := {}
  for x in ← listArg ops p b do
    let key ← asName p (← ops.apply p f x)
    internName key
    groups := groups.insert key (x :: (groups.getD key []))
  let mut out : Attrs := {}
  for (key, xs) in groups.toList do
    out := out.insert key (← ready (.list xs.reverse.toArray))
  return ← newAttrs out

/-- Empty lists skip the function. Every other list forces its elements
    in input order before any user comparison, as in Nix 2.35.6. -/
def sortList (ops : Ops) (p : Pos) (a b : Addr) : EvalM Value := do
  let xs ← listArg ops p b
  if xs.isEmpty then return .list xs
  let f ← functionArg ops p a
  for x in xs do discard <| ops.force p x
  let before := fun x y => do asBool p (← appMany ops p f [x, y])
  return .list (← PeekSort.sort before xs)

end NixLean.Runtime
