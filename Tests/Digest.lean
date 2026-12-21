import NixLean.Store.Digest

open NixLean.Store

private def check (bytes : ByteArray) : IO Unit := do
  let got := digest bytes
  unless got.size == 32 && got == Hash.Sha256.Fast.sha256 bytes do
    throw <| IO.userError s!"digest disagrees with lean4-hash on {bytes.size} bytes"

private def payload (n : Nat) : ByteArray := Id.run do
  let mut result := ByteArray.emptyWithCapacity n
  for i in [:n] do
    result := result.push (UInt8.ofNat (i * 193 + i / 256))
  return result

def main : IO Unit := do
  -- Same known answer as Tests/builtin-examples.jsonl, checked on raw bytes.
  let abc := "abc".toUTF8
  let expected := ByteArray.mk #[
    0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
    0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad]
  unless digest abc == expected do throw <| IO.userError "incorrect digest for abc"
  check abc
  check "λ-雪".toUTF8
  for n in [:257] do check (payload n)
  for n in [511, 512, 513, 4095, 4096, 4097, 65536] do check (payload n)
  IO.println "digest known answer and 266 library comparisons passed"
