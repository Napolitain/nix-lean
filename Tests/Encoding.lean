import NixLean.Runtime.JsonOutput
import Lean.Data.Json

/-! Independent decoder used only by the tests. The native CLI does not
    import the compiler JSON implementation. -/
open NixLean

private def expect (s : String) : IO Unit := do
  let value ← IO.ofExcept (Lean.Json.parse (Json.quote s))
  if (← IO.ofExcept value.getStr?) != s then
    throw <| IO.userError s!"JSON did not round trip {repr s}"

def main : IO Unit := do
  for i in [:256] do
    let s := String.singleton (Char.ofNat i)
    expect s
    expect ("日本語" ++ s ++ "🍵")
  expect ""
  expect (String.ofList (List.replicate 65536 'x'))
  expect (String.ofList (List.range 128 |>.map Char.ofNat))
  for cp in [0x7ff, 0x800, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x10ffff] do
    expect (String.singleton (Char.ofNat cp))
  let obj := Json.mkObj [("z", toJson false), ("a", toJson #["α", "😄"]), ("z", toJson true),
    ("n", toJson (123 : Nat)), ("x\"", toJson ["\n", "\\"])]
  unless obj.compress == "{\"a\":[\"α\",\"😄\"],\"n\":123,\"x\\\"\":[\"\\n\",\"\\\\\"],\"z\":true}" do
    throw <| IO.userError s!"unexpected object {obj.compress}"
  IO.println "JSON quoting, Unicode, duplicate keys and sorted fields passed"
