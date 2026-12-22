import NixLean.CLI.Files
import NixLean.Eval.Resolve
import NixLean.Runtime.Frozen

/-! Parse files on other cores before the evaluator imports them. -/
namespace NixLean.CLI

open NixLean.Runtime

structure Ready where
  expr : Expr
  names : Array String
  wanted : Array String
  deriving Inhabited

/-- Literal paths in lists and after `import` are nearly always imported. Other
    literal paths only count when the file has few of them. -/
private structure Found where
  likely : Array String := #[]
  others : Array String := #[]

private def candidate? (dir : String) (e : Expr) : Option String :=
  match e.unloc with
  | .path [part] => match part.unloc with
    | .str text =>
      let path := normalize dir text
      if path.endsWith ".nix" then some path
      else if (((path.splitOn "/").getLast?).getD "").contains '.' then none
      else some (path ++ "/default.nix")
    | _ => none
  | _ => none

private partial def find (dir : String) (e : Expr) (found : Found) : Found :=
  let go := find dir
  let key (k : Key Expr) (f : Found) := match k with | .dynamic e => go e f | _ => f
  let binding (f : Found) (b : Binding Expr) := match b with
    | .assign k e => go e (key k f)
    | .inheritName _ => f
    | .inheritFrom e _ => go e f
  match e with
  | .loc _ e | .unary _ e => go e found
  | .int _ | .float _ | .str _ | .homePath _ | .var _ => found
  | .path _ => match candidate? dir e with
    | some path => { found with others := found.others.push path }
    | none => found
  | .interpolate xs => xs.foldl (fun f x => go x f) found
  | .list xs => xs.foldl (fun f x => match candidate? dir x with
    | some path => { f with likely := f.likely.push path }
    | none => go x f) found
  | .attrs _ bs _ => bs.foldl binding found
  | .letIn bs body => go body (bs.foldl binding found)
  | .lambda param body => go body (match param with
    | .simple _ => found
    | .pattern fields _ _ _ => fields.foldl (fun f (_, alt) => match alt with
      | some e => go e f
      | none => f) found)
  | .app fn arg => match fn.unloc, candidate? dir arg with
    | .var "import", some path => { found with likely := found.likely.push path }
    | _, _ => go arg (go fn found)
  | .select base keys alt =>
    let found := keys.foldl (fun f k => key k f) (go base found)
    match alt with | some e => go e found | none => found
  | .hasAttr base keys => keys.foldl (fun f k => key k f) (go base found)
  | .withIn a b | .assertIn a b | .binary _ a b => go b (go a found)
  | .ifThenElse a b c => go c (go b (go a found))

private def wanted (path : String) (e : Expr) : Array String :=
  let dir := ((System.FilePath.mk path).parent.getD "/").toString
  let found := find dir e {}
  if found.others.size ≤ 64 then found.likely ++ found.others else found.likely

structure Loader where
  root : String
  home : Option String
  names : List String
  tasks : IO.Ref (Std.HashMap String (Task (Option Ready)))

def Loader.new (root : String) (home : Option String) (names : List String) : IO Loader :=
  -- Trees can contain the home directory, so they get a copy of their own.
  return ⟨root, frozen (home.map fun h => String.ofList h.toList), names, ← IO.mkRef {}⟩

/-- Only an ordinary file under its canonical path, so the evaluator would read
    the same one. Any failure leaves the import to the evaluator. -/
private def load (root : String) (home : Option String) (names : List String) (path : String) :
    BaseIO (Option Ready) := do
  if ← IO.checkCanceled then return none
  let result ← EIO.toBaseIO (ε := IO.Error) do
    let .ok (some actual) ← resolve root path false | return none
    if actual != path then return none
    let .ok text ← readSource actual | return none
    -- The tree refers to this copy of the path, which no other thread knows.
    let source := String.ofList path.toList
    let .ok (expr, added) := Parser.parseDeferred text source home | return none
    let .ok _ := validateScoped expr names | return none
    return some (frozen { expr, names := added, wanted := wanted source expr })
  match result with
  | .ok ready => return ready
  | .error _ => return none

def Loader.start (l : Loader) (paths : Array String) : BaseIO Unit := do
  let { root, home, names, tasks } := l
  for path in paths do
    if immutablePath path && !(← tasks.get).contains path then
      let task ← BaseIO.asTask (load root home names path)
      tasks.modify (·.insert path task)

/-- A file that no thread has started yet is faster to parse here. -/
def Loader.take (l : Loader) (path : String) : BaseIO (Option (Expr × Array String)) := do
  let some task := (← l.tasks.get)[path]? | return none
  if (← IO.getTaskState task) == .waiting then
    IO.cancel task
    return none
  let some ready ← IO.wait task | return none
  l.start ready.wanted
  return some (ready.expr, ready.names)

def Loader.seen (l : Loader) (path : String) (e : Expr) : BaseIO Unit :=
  if immutablePath path then l.start (wanted path e) else pure ()

/-- Whether a mask such as `ff,00000001` in `/proc/self/status` allows two cores. -/
def severalAllowed (status : String) : Bool :=
  match (status.splitOn "\n").find? (·.startsWith "Cpus_allowed:") with
  | none => true
  | some line =>
    let digits := (line.drop "Cpus_allowed:".length).toString.toList.filter (·.isAlphanum)
    -- One hexadecimal digit with a single bit is 1, 2, 4 or 8.
    match digits.filter (· != '0') with
    | [] | ['1'] | ['2'] | ['4'] | ['8'] => false
    | _ => true

/-- On a single core the workers only compete with the evaluator. Systems
    without this file have no such restriction to report. -/
def severalCores : BaseIO Bool := do
  match ← (IO.FS.readFile "/proc/self/status").toBaseIO with
  | .ok status => return severalAllowed status
  | .error _ => return true

/-- Use files that are ready, and look for further ones in all others. -/
def Loader.attach (l : Loader) (ahead : Option Ahead) (files : Files) : Files :=
  { files with
    takeParsed? := some fun path => do
      if let some ahead := ahead then discard <| EIO.toBaseIO (ahead.note l.root path)
      l.take path
    parsed := l.seen }

end NixLean.CLI
