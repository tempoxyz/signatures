import Release.Hypertree

open Aeneas Aeneas.Std Result slh_dsa_gate_a Spec.Fips205
namespace SlhRelease

/-- The extracted release root is total on its typed input domain. Its
result is exactly the FIPS 205 decision for the corresponding key,
message, context and signature bytes. -/
theorem verify_refines_fips205 (vk : slh_dsa.verifying_key.VerifyingKey) (msg ctx : Slice U8)
    (sig : slh_dsa.signature_encoding.Signature) :
    slh_dsa_gate_a.verify vk msg ctx sig =
      ok (if Spec.Fips205.verify shake_128s (keyBytes vk) (bytes msg) (bytes ctx) (signatureBytes sig)
        then .Ok () else .Err ()) := by
  by_cases h : ctx.val.length ≤ 255
  · obtain ⟨s,pk,tree,leaf,hs,_,_,hr,es⟩ := verify_to_hypertree vk msg ctx sig h
    rw [hr,es,ht_verify_refines s _ hs,bind_ok]
  · obtain ⟨hr,es⟩ := verify_rejects_long_context vk msg ctx sig (keyBytes vk) (signatureBytes sig) (by omega)
    rw [hr,es];rfl

end SlhRelease
