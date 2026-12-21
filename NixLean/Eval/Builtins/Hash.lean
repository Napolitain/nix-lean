import NixLean.Store.Digest
import NixLean.Store.Plan
import NixLean.Eval.Files

namespace NixLean.Runtime

private def sha256 := NixLean.Store.digest

/-- Nix placeholders distinguish unresolved output names. They do not
    refer to store objects or carry a dependency context. -/
def placeholder (ops : Ops) (p : Pos) (a : Addr) : EvalM Value := do
  let name ← asName p (← ops.force p a)
  return .string ("/" ++ Store.encode32 (sha256 ("nix-output:" ++ name).toUTF8))

/-- The algorithm is strict before the payload. hashString intentionally
    discards dependencies. hashFile reads raw bytes, including NULs. -/
def hashInput (ops : Ops) (p : Pos) (file : Bool) (a b : Addr) : EvalM Value := do
  let name ← asName p (← ops.force p a)
  if name != "sha256" then
    if ["md5", "sha1", "sha512", "blake3"].contains name then
      failAt p "unsupported" s!"unsupported hash algorithm '{name}'"
    failAt p "hash" s!"unknown hash algorithm '{name}'"
  let bytes ← if file then fileBytes ops p b else do
    pure (← asStr p (← ops.force p b)).text.toUTF8
  let digest ← ofExcept ((Store.hexBytes sha256 bytes).mapError fun msg => Diagnostic.mk "internal" msg p)
  return .string digest

end NixLean.Runtime
