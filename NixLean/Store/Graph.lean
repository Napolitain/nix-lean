import NixLean.Store.ATerm

namespace NixLean.Store

/-- Only graph inspection retains the exact bytes. Ordinary evaluation
    keeps producer hashes and discards the serialized plans. -/
structure GraphNode where
  aterm : String
  references : Names
  outputs : Environment
  deriving Inhabited

abbrev Graph := Std.TreeMap String GraphNode

def GraphNode.json (node : GraphNode) : Json :=
  Json.mkObj [
    ("aterm", toJson node.aterm),
    ("references", toJson node.references.toList),
    ("outputs", Json.mkObj (node.outputs.toList.map fun (name, path) => (name, toJson path)))]

/-- Every enqueued derivation is visited once. Reachability excludes
    unrelated work forced by seq, assertions, discarded attributes, etc.
    An opaque reference to an unknown .drv is insufficient to report a
    complete graph, even if a string contains a plausible store path. -/
def reachable (plans : Graph) (root : String) : Except String Graph := do
  let mut result : Graph := {}
  let mut seen : Names := ({} : Names).insert root
  let mut todo := [root]
  for _ in [:plans.size + 1] do
    let path :: rest := todo | return result
    todo := rest
    let some node := plans.get? path | throw "no read-only plan for a referenced derivation"
    result := result.insert path node
    for dep in node.references do
      if dep.endsWith ".drv" && !seen.contains dep then
        seen := seen.insert dep
        todo := dep :: todo
  throw "incomplete derivation graph"

/-- The emission budget is separate from the captured ATerm budget. The
    JSON representation repeats references and escapes each ATerm. Check
    before appending each node and include the outer object in the limit. -/
def graphJSON (plans : Graph) (root : String) (limit := 67108864) : Except String String := do
  let nodes ← reachable plans root
  let mut result := "{\"nodes\":{"
  let last := "},\"root\":" ++ Json.quote root ++ "}"
  let error := "encoded graph exceeds output budget"
  if result.utf8ByteSize + last.utf8ByteSize > limit then throw error
  let mut first := true
  for (key, node) in nodes do
    let name := Json.quote key
    let data := node.json.compress
    let cost := name.utf8ByteSize + data.utf8ByteSize + (if first then 1 else 2)
    if result.utf8ByteSize + cost + last.utf8ByteSize > limit then throw error
    if !first then result := result.push ','
    first := false
    result := (result ++ name).push ':' ++ data
  return result ++ last

end NixLean.Store
