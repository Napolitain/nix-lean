import Hash.Sha256.Fast
import Hash.Sha256.Bridge

namespace NixLean.Store

/-- The selected native digest agrees with the dependency's specification.
    This result assumes the fidelity of that transcription of FIPS 180-4. -/
theorem digest_bytes (b : ByteArray) :
    (Hash.Sha256.Fast.sha256 b).data.toList = Hash.Sha256.Spec.sha256_bytes b.data.toList :=
  (Hash.Sha256.Fast.sha256_eq_impl b).trans (Hash.Sha256.Bridge.sha256_bridge _)

end NixLean.Store
