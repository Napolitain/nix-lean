import NixLean.Syntax.Parser
import NixLean.Syntax.Settle
import NixLean.CLI.ParseAhead

/-! A file parsed without a symbol table and settled later must have the tree
    and the names of an ordinary import, whatever the table contains. -/
open NixLean

private partial def same (a b : Expr) : Bool :=
  let list {α : Type} (f : α → α → Bool) (xs ys : List α) := xs.length == ys.length && (xs.zip ys).all fun (x, y) => f x y
  let option (x y : Option Expr) := match x, y with
    | none, none => true
    | some x, some y => same x y
    | _, _ => false
  let key : Key Expr → Key Expr → Bool
    | .named x, .named y => x == y
    | .dynamic x, .dynamic y => same x y
    | _, _ => false
  let binding : Binding Expr → Binding Expr → Bool
    | .assign k x, .assign l y => key k l && same x y
    | .inheritName x, .inheritName y => x == y
    | .inheritFrom x xs, .inheritFrom y ys => same x y && xs == ys
    | _, _ => false
  match a, b with
  | .loc p x, .loc q y => p == q && same x y
  | .int x, .int y => x == y
  | .float x, .float y => x.toBits == y.toBits
  | .str x, .str y | .homePath x, .homePath y | .var x, .var y => x == y
  | .interpolate xs, .interpolate ys | .path xs, .path ys | .list xs, .list ys => list same xs ys
  | .attrs r bs s, .attrs q cs t =>
    r == q && list binding bs cs && s.named.toList == t.named.toList && s.dynamic == t.dynamic
  | .letIn bs x, .letIn cs y => list binding bs cs && same x y
  | .lambda p x, .lambda q y => same x y && match p, q with
    | .simple m, .simple n => m == n
    | .pattern fs e m s, .pattern gs f n t =>
      list (fun (k, x) (l, y) => k == l && option x y) fs gs && e == f && m == n && s.toList == t.toList
    | _, _ => false
  | .app x y, .app z w | .withIn x y, .withIn z w | .assertIn x y, .assertIn z w => same x z && same y w
  | .select x ks d, .select y ls e => same x y && list key ks ls && option d e
  | .hasAttr x ks, .hasAttr y ls => same x y && list key ks ls
  | .ifThenElse x y z, .ifThenElse u v w => same x u && same y v && same z w
  | .binary o x y, .binary p z w => o == p && same x z && same y w
  | .unary o x, .unary p y => o == p && same x y
  | _, _ => false

private structure Counts where
  files : Nat := 0
  settled : Nat := 0
  deferred : Nat := 0
  rejected : Nat := 0
  changed : Nat := 0
  comparisons : Nat := 0

/-- Tables with the names of the file itself in other orders decide whether
    every comparison of ranks is repeated with the final table. -/
private def tables (names : Array String) (running : Parser.Symbols) (seed : Nat) : Array Parser.Symbols := Id.run do
  let mut gen := mkStdGen seed
  let mut half := Parser.initialSymbols
  let mut shuffled := names
  for i in [0:names.size] do
    let (j, next) := randNat gen i (names.size - 1)
    gen := next
    shuffled := shuffled.swapIfInBounds i j
  for i in [0:shuffled.size] do
    if i % 2 == 0 then half := half.intern shuffled[i]!
  return #[Parser.initialSymbols, running, half, (names.reverse.foldl Parser.Symbols.intern {}), shuffled.foldl Parser.Symbols.intern {}]

private def check (label text : String) (running : Parser.Symbols) (seed : Nat) (c : Counts) :
    IO (Counts × Parser.Symbols) := do
  let c := { c with files := c.files + 1 }
  let home := some "/syntax-home"
  match Parser.parseDeferred text label home with
  | .error d =>
    -- The evaluator then parses the file itself.
    if d.category == "deferred" then return ({ c with deferred := c.deferred + 1 }, running)
    let .error _ := Parser.parseImport text label running home
      | throw (IO.userError s!"{label}: only the deferred parse fails: {d}")
    return ({ c with rejected := c.rejected + 1 }, running)
  | .ok (tree, names) =>
    let mut changed := false
    let mut n := 0
    for base in tables names running seed do
      let .ok (expected, added) := Parser.parseImport text label base home
        | throw (IO.userError s!"{label}: only the ordinary parse fails")
      let ids := base.commit names
      unless names.filter (!base.contains ·) == added do throw (IO.userError s!"{label}: different names")
      unless ids.size == base.size + added.size do throw (IO.userError s!"{label}: different table")
      unless same (Parser.settle ids tree) expected do throw (IO.userError s!"{label}: different tree")
      unless same tree expected do changed := true
      n := n + 1
    return ({ c with settled := c.settled + 1, changed := c.changed + (if changed then 1 else 0),
                     comparisons := c.comparisons + n }, running.commit names)

private def cases : List String := [
  "let b = a; a = 1; in b", "rec { z = y; y = x; x = 1; }", "{ z, y ? z, x ? y, ... }@args: x",
  "let inherit (s) c b a; d = b; e = d; s = {}; in a", "let e = d; d = c; inherit (s) c b; s = {}; in b",
  "rec { ${x} = 1; b = 2; ${y} = 3; a = b; x = \"p\"; y = \"q\"; }", "rec { inherit (s); b = a; a = 1; inherit c; s = {}; }",
  "let a.y = 1; a.x = 2; b = a; in b", "{ a = rec { y = 1; x = y; }; a.w = 2; }", "{ a.w = 2; a = rec { y = 1; x = y; }; }",
  "rec { b = rec { d = c; c = 1; }; a = { v, u }: let t = u; s = v; in s; }", "let f = { b ? let z = 1; y = z; in y, a }: a; in f",
  "let __curPos = 1; b = __curPos; a = b; in a", "x.y or (let b = a; a = 1; in b)", "x ? ${let b = a; a = \"k\"; in b}",
  "with rec { b = a; a = 1; }; assert let d = c; c = true; in d; if (rec { f = e; e = 1; }) ? e then -(let h = g; g = 1; in h) else !(let j = i; i = true; in j)",
  "[ (let b = a; a = 1; in b) ./x ./y.nix \"${let d = c; c = \"s\"; in d}\" ./${let f = e; e = \"s\"; in f} ]", "let in 1", "let a = ; in a"]

def main (args : List String) : IO UInt32 := do
  for (mask, several) in [("1", false), ("8", false), ("00000000,00000004", false), ("80000000,00000000", false),
      ("3", true), ("f", true), ("1,00000001", true), ("ff", true)] do
    unless CLI.severalAllowed s!"Name:\tx\nCpus_allowed:\t{mask}\nCpus_allowed_list:\t0-3\n" == several do
      throw (IO.userError s!"wrong core count for {mask}")
  unless CLI.severalAllowed "Name:\tx\n" do throw (IO.userError "a missing mask is no restriction")
  let mut counts : Counts := {}
  let mut running := Parser.initialSymbols
  let mut seed := 1
  for text in cases do
    for _ in [0:20] do
      (counts, running) ← check "/case.nix" text running seed counts
      seed := seed + 1
    -- Names of earlier cases would otherwise fix the order of all later ones.
    running := Parser.initialSymbols
  unless counts.changed > 100 && counts.deferred > 0 && counts.rejected > 0 do
    throw (IO.userError "the cases do not reach every outcome")
  for root in args do
    let files := (← (System.FilePath.mk root).walkDir fun p => return (← p.symlinkMetadata).type == .dir).filter
      (·.toString.endsWith ".nix")
    for path in files.qsort (fun a b => a.toString < b.toString) do
      unless (← path.symlinkMetadata).type == .file do continue
      let some text := String.fromUTF8? (← IO.FS.readBinFile path) | continue
      (counts, running) ← check path.toString text running seed counts
      seed := seed + 1
  IO.println s!"files={counts.files} settled={counts.settled} reordered={counts.changed} comparisons={counts.comparisons} deferred={counts.deferred} rejected={counts.rejected}"
  return 0
