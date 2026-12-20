import Lean.Data.Json
import NixLean.Compiler.Lowering
import NixLean.Compiler.Compiler
import NixLean.VM.Execute
import NixLean.VM.Limits

namespace NixLean.Pipeline
open Core VM

def compileWith (term : Term) (opts : Optimizations) : Code := Compiler.compile term opts

def compile (term : Term) (optimize : Bool) : Code :=
  compileWith term (if optimize then {} else .disabled)

def scalarJSON : Scalar → String
  | .int n => toString n.toInt
  | .bool b => toString b
  | .str text => (Lean.Json.str text).compress
  | .null => "null"

def execute (code : Code) : Except Diagnostic String := do
  VM.check code
  return scalarJSON (← VM.execute code)

private def unaryName : Unary → String
  | .neg => "NEG"
  | .not => "NOT"
  | .requireBool => "CHECK_BOOL"
  | .requireAddend => "CHECK_ADDEND"
  | .throwMsg => "THROW"
  | .abortMsg => "ABORT"

private def binaryName : Binary → String
  | .add => "ADD"
  | .sub => "SUB"
  | .mul => "MUL"
  | .div => "DIV"
  | .eq => "EQ"
  | .lt => "LT"

private def dumpLines : Code → String → Array String → Array String
  | .halt, indent, out => out.push (indent ++ "HALT")
  | .fail err, indent, out => out.push s!"{indent}FAIL {err.category} @{err.pos}"
  | .push v k, indent, out => dumpLines k indent (out.push s!"{indent}PUSH {scalarJSON v}")
  | .load i k, indent, out => dumpLines k indent (out.push s!"{indent}LOAD {i}")
  | .unary p op k, indent, out => dumpLines k indent (out.push s!"{indent}{unaryName op} @{p}")
  | .binary p op k, indent, out => dumpLines k indent (out.push s!"{indent}{binaryName op} @{p}")
  | .branch p yes no k, indent, out =>
    let out := dumpLines yes (indent ++ "  ") (out.push s!"{indent}BRANCH @{p}")
    let out := dumpLines no (indent ++ "  ") (out.push (indent ++ "ELSE"))
    dumpLines k indent (out.push (indent ++ "JOIN"))
  | .bind rhs body k, indent, out =>
    let out := dumpLines rhs (indent ++ "  ") (out.push (indent ++ "BIND_THUNK"))
    let out := dumpLines body (indent ++ "  ") (out.push (indent ++ "BODY"))
    dumpLines k indent (out.push (indent ++ "END_SCOPE"))

def dump (code : Code) : String := String.intercalate "\n" (dumpLines code "" #[]).toList

def eval (e : Expr) (optimize : Bool) : Except Diagnostic (String × String) := do
  let code := compile (← lower e) optimize
  return (← execute code, dump code)

end NixLean.Pipeline
