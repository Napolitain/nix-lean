import Std.Data.TreeMap

/-! Compact JSON for evaluator results, bytecode literals and CLI counters.
    Keep the compiler's elaborator and parser out of the native executable.
    This is an encoder. Input decoding lives in Eval/Builtins/Json. -/
namespace NixLean

structure Json where
  private mk ::
  compress : String

namespace Json

private def needsEscape (s : String) : Bool := Id.run do
  for h : i in [:s.utf8ByteSize] do
    let b := s.getUTF8Byte ⟨i⟩ h.upper
    if b < 32 || b == 34 || b == 92 then return true
  return false

/-- Nix uses short escapes for all five named control characters. Other
    control codes use four lower-case hex digits. Copy UTF-8 verbatim. -/
def quote (s : String) : String := Id.run do
  if !needsEscape s then return ("\"" ++ s).push '"'
  let mut out := "\""
  for c in s do
    match c with
    | '"' => out := out ++ "\\\""
    | '\\' => out := out ++ "\\\\"
    | '\n' => out := out ++ "\\n"
    | '\r' => out := out ++ "\\r"
    | '\t' => out := out ++ "\\t"
    | '\x08' => out := out ++ "\\b"
    | '\x0c' => out := out ++ "\\f"
    | _ =>
      if c.toNat < 32 then
        out := ((out ++ "\\u00").push (c.toNat / 16).digitChar).push (c.toNat % 16).digitChar
      else out := out.push c
  return out.push '"'

def str (s : String) : Json := ⟨quote s⟩

def mkObj (xs : List (String × Json)) : Json := Id.run do
  let mut text := "{"
  let fields : Std.TreeMap String Json := .ofList xs
  for (key, value) in fields do
    if text.utf8ByteSize > 1 then text := text.push ','
    text := (text ++ quote key).push ':' ++ value.compress
  return ⟨text.push '}'⟩

end Json

class ToJson (α : Type) where
  toJson : α → Json

export ToJson (toJson)

instance : ToJson String := ⟨Json.str⟩
instance : ToJson Nat := ⟨fun n => ⟨toString n⟩⟩
instance : ToJson Bool := ⟨fun b => ⟨toString b⟩⟩
instance [ToJson α] : ToJson (List α) :=
  ⟨fun xs => ⟨"[" ++ String.intercalate "," (xs.map (fun v => (toJson v).compress)) ++ "]"⟩⟩
instance [ToJson α] : ToJson (Array α) := ⟨fun xs => toJson xs.toList⟩

end NixLean
