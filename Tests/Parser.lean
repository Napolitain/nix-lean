import NixLean.Syntax.Parser

open NixLean

private def expectTree (source : String) (check : Expr → Bool) : IO Unit := do
  let e ← IO.ofExcept (parse source "parser-test")
  unless check e.unloc do throw (IO.userError s!"unexpected tree for {source}\n{repr e}")

private def reject (source : String) (category : String := "syntax") : IO Unit := do
  match parse source "parser-test" with
  | .error d =>
    unless d.category == category && d.pos.source == "parser-test" do
      throw (IO.userError s!"{source} expected {category}, found {d}")
  | .ok _ => throw (IO.userError s!"unexpectedly accepted {source}")

private def literal (source expected : String) : IO Unit := do
  expectTree source fun e => match e with
    | .str text => text == expected
    | _ => false

private def stringTokens (source : String) (expected : Array TokenKind) : IO Unit := do
  let actual := (← IO.ofExcept (Lexer.lex source "parser-test")).map Token.kind
  unless actual == expected do
    throw (IO.userError s!"unexpected string tokens for {source}\n{repr actual}")

private def malformed : List String := [
  "", "# comment", "/* unterminated", "\"", "\"${1\"", "${1}",
  "1 +", "[ -1 ]", "[] [] ]", "if 1 then 2", "1 + if true then 2 else 3",
  "x: ", "arg@{x}@: x", "{...,}: 1", "{ inherit ${a}; }", "{ a = ; }",
  "let ${foo} = 1; in 2", "let x=1 in x",
  "1 < 2 >= 3", "true == true != false", "0.", "1.0e5000", "1.0e-500",
  "9223372036854775808", "-9223372036854775808", "a.if", "a.let",
  "a.~/foo", "a.<nixpkgs>", "{ <a> = 1; }", "~/", "~//foo",
  "./x/", "./a//b", "1 ☃ 2"
]

private def examples : List String := [
  "<nixpkgs>", "import <nixpkgs/lib>", "9223372036854775807", "0.5", ".5", "1.", "2.e+3", "3.14E-2", "true", "false", "null",
  "let in 42", "let { body = 42; }", "let ${\"a\"} = 42; in a",
  "let x = { y = 42; }; in { inherit (x) y; }", "a: b: a b", "f (x: x) 42",
  "a@{ v ? 42, ... }: a.v or v", "{ v ? 42, }@a: a.v or v", "{}: 42", "{...}: 42",
  "with x; assert y; if z then [] else [ true 1 ]", "{ or = x; }.or",
  "rec { y = x; x = 1; }", "{ a.${key}.z = 1; }", "{ x = 0; ${name} = 1; }",
  "let inherit (x) y z; in y + z", "{ inherit \"x\"; }", "[ [] {} (f x) y.z or w ]",
  "x ? a.b", "x ? a ? b", "map or list", "x.a or y.b or z",
  "\"${{ x = \"a\"; }.x} and ${\"${b}\"}\"", "./a/${key}/c-${toString n}.nix"
]

private def duplicates : List String := [
  "{x, x}: x", "x@{x}: x", "{x}@x: x", "let x=1; x=2; in x",
  "{ a = 1; a = 2; }", "{ a.b = 1; a = 2; }", "{ a = 1; a.b = 2; }",
  "{ a.b = 1; a = { b = 2; }; }", "{ inherit a a; }", "{ inherit (x) a a; }",
  "{ a = 1; inherit (x) a; }", "{ ${\"x\"} = 1; x = 2; }"
]

private def shapeTests : IO Unit := do
  expectTree "a + b * c" fun e => match e with
    | .binary .add _ (.loc _ (.binary .mul _ _)) => true
    | _ => false
  expectTree "a - b - c" fun e => match e with
    | .binary .sub (.loc _ (.binary .sub _ _)) _ => true
    | _ => false
  expectTree "a ++ b ++ c" fun e => match e with
    | .binary .concat _ (.loc _ (.binary .concat _ _)) => true
    | _ => false
  expectTree "!a + b // c" fun e => match e with
    | .binary .update (.loc _ (.unary .not (.loc _ (.binary .add _ _)))) _ => true
    | _ => false
  expectTree "a -> b || c -> d" fun e => match e with
    | .binary .impl _ (.loc _ (.binary .impl (.loc _ (.binary .or _ _)) _)) => true
    | _ => false
  expectTree "-f x ? a" fun e => match e with
    | .hasAttr (.loc _ (.unary .neg (.loc _ (.app _ _)))) [.named "a"] => true
    | _ => false
  expectTree "f x.y or z w" fun e => match e with
    | .app (.loc _ (.app _ (.loc _ (.select _ [.named "y"] (some _))))) _ => true
    | _ => false
  expectTree "[ f x (f x) ]" fun e => match e with
    | .list [_, _, .loc _ (.app _ _)] => true
    | _ => false
  expectTree "f let { body = 42; }" fun e => match e with
    | .app _ (.loc _ (.select (.loc _ (.attrs true _ _)) [.named "body"] none)) => true
    | _ => false
  expectTree "f rec { body = 42; }" fun e => match e with
    | .app _ (.loc _ (.attrs true _ _)) => true
    | _ => false
  expectTree "[ f [ x.y ] (f [ x ]) ]" fun e => match e with
    | .list [_, .loc _ (.list [.loc _ (.select _ [.named "y"] none)]),
        .loc _ (.app _ (.loc _ (.list [_])))] => true
    | _ => false
  expectTree "{ a.b = 1; a.c = 2; }" fun e => match e with
    | .attrs false [.assign (.named "a") (.loc _ (.attrs false [_, _] _))] _ => true
    | _ => false
  expectTree "{ a = rec { b = c; }; a.c = 42; }" fun e => match e with
    | .attrs false [.assign (.named "a") (.loc _ (.attrs true [_, _] _))] _ => true
    | _ => false
  expectTree "{ a.b = 1; a = rec { c = b; }; }" fun e => match e with
    | .attrs false [.assign (.named "a") (.loc _ (.attrs false [_, _] _))] _ => true
    | _ => false
  expectTree "{ inherit a; inherit (x) b c; }" fun e => match e with
    | .attrs false [.inheritName "a", .inheritFrom _ ["b", "c"]] _ => true
    | _ => false
  expectTree "{ ${\"key\"} = 1; ${expr} = 2; }" fun e => match e with
    | .attrs false [.assign (.named "key") _, .assign (.dynamic _) _] _ => true
    | _ => false
  expectTree "0009223372036854775807" fun e => match e with
    | .int 9223372036854775807 => true
    | _ => false
  expectTree "1/2" fun e => match e with | .path [.str "1/2"] => true | _ => false
  expectTree "1 / 2" fun e => match e with | .binary .div _ _ => true | _ => false
  expectTree "./foo/${bar}.nix" fun e => match e with
    | .path [.str "./foo/", .loc _ (.var "bar"), .str ".nix"] => true
    | _ => false
  expectTree "\"${42}\"" fun e => match e with
    | .interpolate [.loc _ (.int 42)] => true
    | _ => false
  expectTree "''\n    a\n  ${b}\n    c\n  ''" fun e => match e with
    | .interpolate [.str "  a\n", .loc _ (.var "b"), .str "\n  c\n"] => true
    | _ => false

private def orderingTests : IO Unit := do
  expectTree "let z = x; x = k: k; in z" fun e => match e with
    | .letIn [.assign (.named "x") _, .assign (.named "z") _] _ => true
    | _ => false
  expectTree "let z = f; f = k: k; in z" fun e => match e with
    | .letIn [.assign (.named "z") _, .assign (.named "f") _] _ => true
    | _ => false
  expectTree "{ b ? a, a }: b" fun e => match e with
    | .lambda (.pattern [("a", _), ("b", _)] _ _ _) _ => true
    | _ => false
  expectTree "let b = null; in { a, b ? a }: b" fun e => match e with
    | .letIn _ (.loc _ (.lambda (.pattern [("b", _), ("a", _)] _ _ _) _)) => true
    | _ => false
  expectTree "b: { b ? a, a }: b" fun e => match e with
    | .lambda _ (.loc _ (.lambda (.pattern [("a", _), ("b", _)] _ _ _) _)) => true
    | _ => false
  expectTree "let aa = x; bb = aa; cc = z; inherit (src) x z; in aa" fun e => match e with
    | .letIn [.assign (.named "cc") _, .inheritFrom _ ["x", "z"],
        .assign (.named "aa") _, .assign (.named "bb") _] _ => true
    | _ => false
  expectTree "rec { ${b} = 1; z = x; ${a} = 2; x = 0; }" fun e => match e with
    | .attrs true [.assign (.named "x") _, .assign (.named "z") _,
        .assign (.dynamic (.loc _ (.var "b"))) _, .assign (.dynamic (.loc _ (.var "a"))) _] _ => true
    | _ => false
  expectTree "{ a = rec { z = x; }; a.x = k: k; }" fun e => match e with
    | .attrs false [.assign _ (.loc _ (.attrs true
        [.assign (.named "x") _, .assign (.named "z") _] _))] _ => true
    | _ => false

def main : IO Unit := do
  for source in examples do discard (IO.ofExcept (parse source))
  for source in malformed do reject source
  -- The same lookahead can stop an application or fail at the first
  -- token of a required list element. Preserve each diagnostic exactly.
  for (input, message, line, column) in [
      ("f let x = 1; in x", "expected end of input, found 'let'", 1, 3),
      ("[ let x = 1; in x ]", "expected an expression, found 'let'", 1, 3),
      ("[ rec ]", "expected '{', found ']'", 1, 7),
      ("f [\n  ) ]", "expected an expression, found ')'", 2, 3)] do
    let .error d := parse input "head-test"
      | throw (IO.userError s!"unexpectedly accepted {input}")
    unless d.category == "syntax" && d.message == message &&
        d.pos == ⟨"head-test", line, column⟩ do
      throw (IO.userError s!"unexpected atom diagnostic for {input}: {d}")
  reject "\"\x00\"" "serialization"
  reject "''\x00''" "serialization"
  for source in duplicates do reject source "duplicate"
  for source in ["x |> f", "f <| x"] do reject source "unsupported"
  for source in ["~/file", "~/x/", "~/${key}", "if true then 1 else ~/unused"] do reject source "io"
  let (home, _) ← IO.ofExcept (parseWithHome "~/a/../b" "test" Parser.impureSymbols (some "/fixture"))
  unless home.unloc matches .homePath "/fixture/a/../b" do
    throw (IO.userError "plain home path did not preserve its spelling")
  reject (String.ofList (List.replicate 513 '(') ++ "1" ++ String.ofList (List.replicate 513 ')'))
    "resource"
  let start := String.ofList (List.replicate 300 '[')
  let finish := String.ofList (List.replicate 300 ']')
  reject (start ++ "(" ++ start ++ "1" ++ finish ++ ")" ++ finish) "resource"
  shapeTests
  orderingTests
  literal "https://example.org/a" "https://example.org/a"
  literal "x:x" "x:x"
  literal "\"\\n\\t\\r\\\"\\\\\\${a}✓\"" "\n\t\r\"\\${a}✓"
  literal "\"abc\r\ndef\rghi\"" "abc\ndef\nghi"
  literal "''\n    a\n      b\n\n    c\n       ''" "a\n  b\n\nc\n"
  stringTokens "\"a\\$b$\"" #[.symbol "\"", .fragment "a$b$", .symbol "\"", .eof]
  stringTokens "''a$λ''" #[.symbol "''", .fragment "a$λ", .symbol "''", .eof]
  stringTokens "''a''$b$''" #[.symbol "''", .fragment "a", .escape "$", .fragment "b",
    .escape "$", .symbol "''", .eof]
  stringTokens "''a'$b''" #[.symbol "''", .fragment "a", .escape "'", .fragment "$b",
    .symbol "''", .eof]
  expectTree "''\n  ''${literal} ''' ''\\t\n''" fun e => match e with
    | .interpolate [.str "$", .str "{literal} ", .str "''", .str " ", .str "\t", .str "\n"] => true
    | _ => false
  literal "''${\"a\"}''" "a"
  literal "''$''" "$"
  literal "\"a$\"" "a$"
  literal "\"a\\$b\"" "a$b"
  expectTree "\"${\"a\"}\"" fun e => match e with
    | .interpolate [.loc _ (.str "a")] => true
    | _ => false
  reject "let ${\"${\"a\"}\"} = 42; in 1"
  expectTree "let ${''${\"a\"}''} = 42; in a" fun e => match e with
    | .letIn [.assign (.named "a") _] _ => true
    | _ => false
  reject "let ${''a''$b''} = 42; in 1"
  reject "let ${''a$''} = 42; in 1"
  reject "{ inherit ${''a'''b''}; }"
  let .error d := parse "/* αβ */\n  \"é\" +" "parser-test"
    | throw (IO.userError "expected error at end of input")
  unless d.pos == ⟨"parser-test", 2, 9⟩ do throw (IO.userError s!"wrong UTF-8 byte column {d}")
  IO.println s!"Parser passed {examples.length} examples, {malformed.length} malformed inputs, {duplicates.length} duplicates, syntax tree, diagnostic and limit checks"
