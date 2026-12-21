import NixLean.Store.Digest
import NixLean.Store.Plan
import NixLean.Proofs.Hash

/-! The layout change preserves the selected library's byte semantics
    and the full read-only planning action, including errors. -/
namespace NixLean.Store
open NixLean.Runtime

theorem digest_bytes_spec (bytes : ByteArray) :
    (digest bytes).data.toList = Hash.Sha256.Spec.sha256_bytes bytes.data.toList := by
  rw [digest_eq_fast, digest_bytes]

theorem planUsing_digest (d : Description) (known : ProducerTable) :
    d.planUsing digest known = d.planUsing Hash.Sha256.Fast.sha256 known :=
  congrArg (fun sha => d.planUsing sha known) (funext digest_eq_fast)

theorem checkedPlan_digest (ops : Ops) (p : Pos) (input : Value) (known : EvalM ProducerTable) :
    checkedPlan digest ops p input known = checkedPlan Hash.Sha256.Fast.sha256 ops p input known :=
  congrArg (fun sha => checkedPlan sha ops p input known) (funext digest_eq_fast)

end NixLean.Store
