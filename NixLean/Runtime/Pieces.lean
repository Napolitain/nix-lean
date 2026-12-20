import NixLean.Runtime.Types

namespace NixLean.Runtime

/-- A small input can repeat one shared string many times. Check the aggregate
    byte count as each piece is produced, before materializing the result. -/
def checkBytes (p : Pos) (n : Nat) : EvalM Unit := do
  if n > 16777216 then failAt p "resource" "assembled string exceeds 16 MiB"

structure Pieces where
  sep : String := ""
  bytes : Nat := 0
  chunks : Array NixString := #[]

def Pieces.push (acc : Pieces) (p : Pos) (s : NixString) : EvalM Pieces := do
  let bytes := acc.bytes + s.text.utf8ByteSize + if acc.chunks.isEmpty then 0 else acc.sep.utf8ByteSize
  checkBytes p bytes
  return { acc with bytes, chunks := acc.chunks.push s }

def Pieces.finish (acc : Pieces) := NixString.join acc.sep acc.chunks

end NixLean.Runtime
