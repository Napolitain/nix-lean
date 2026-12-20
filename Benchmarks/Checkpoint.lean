import NixLean.Syntax.Parser
import NixLean.Eval.Builtins

open NixLean NixLean.Runtime

/-- No filesystem operation belongs to this checkpoint. -/
private def config : Config := { files := {
  resolve := fun _ _ => pure (.error "disabled")
  read := fun _ => pure (.error "disabled")
  parse := fun s src => parse s src
} }

private def trials : List (String × String × String) := [
  ("unused", "let x = throw \"must never execute\"; in 42", "42"),
  ("closure", "let make = x: y: x + y; in make 20 22", "42"),
  ("shared", "let f = x: x + x; x = (n: n + 1) 20; in f x", "42"),
  ("identity", "let f = x: x; g = x: x; in [(f == f) ({a=f;} == {a=f;}) ({a=f;} == {a=g;})]", "[false,true,false]"),
  ("recursive", "let loop = n: if n == 0 then 0 else n + loop (n - 1); in loop 100", "5050")
]

def main (args : List String) : IO UInt32 := do
  let repeats := (args.head?.bind String.toNat?).getD 100
  for (name, source, expected) in trials do
    let .ok expr := parse source | IO.eprintln "parser failure"; return 1
    if let .error e := validate expr then IO.eprintln (toString e); return 1
    let start ← IO.monoNanosNow
    let mut stats : Stats := {}
    let mut cells := 0
    for _ in [:repeats] do
      let (out, s, count) ← run builtins config "/" expr
      match out with
      | .error e => IO.eprintln s!"{name}: {e}"; return 1
      | .ok result =>
        unless result == expected do IO.eprintln s!"{name}: {result} != {expected}"; return 1
      stats := s
      cells := count
    let elapsed := (← IO.monoNanosNow) - start
    IO.println s!"{name},{repeats},{elapsed / repeats},{stats.expressions},{stats.forced},{stats.hits},{stats.applications},{cells}"
  return 0
