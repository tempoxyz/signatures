import Release.Hypertree

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.signing_key.SigningKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease
open Direct Ht
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

def observed : core.result.Result Sig signature.error.Error → Option Bytes
  | .Ok sig => some (signatureBytes sig)
  | .Err _ => none

/-- Algorithm 19 conditional only on the nine-node XMSS authentication path. -/
theorem raw_sign_of_xmss_auth (k : Key) (m : Groups) (opt : Option Node)
    (paths : ∀ s, Prepared s (secret k).pkSeed → AuthPath s k.sk_seed (secret k).pkSeed) :
    ∃ sig, raw_slh_sign_internal k m (opt.map Array.to_slice) = ok sig ∧
      signatureBytes sig = signInternal shake_128s (encodeSk (secret k)) (Sponge.message m)
        (Split.bytes (opt.getD k.verifying_key.pk_seed)) := by
  obtain ⟨s,r,md,t,l,hs,_,_,_,_,_,hl,call,spec⟩ := raw_sign_prefix k m opt
  obtain ⟨fs,pk,hf,ef⟩ := through_fors k s hs r md t l
  obtain ⟨ht,hh,eh⟩ := ht_sign_of_auth s k.sk_seed _ hs (paths s hs) pk t l hl
  refine ⟨⟨r,fs,ht⟩,?_,?_⟩
  · rw [call,hf,hh,bind_ok]
  · rw [spec,ef,signatureBytes,List.append_assoc]
    exact congrArg (List.append (Split.bytes r)) (congrArg (List.append (forsBytes fs)) eh)

/-- The public signing theorem keeps the path obligation explicit. -/
theorem sign_of_xmss_auth (k : Key) (m ctx : Slice U8) (opt : Option Node)
    (paths : ∀ s, Prepared s (secret k).pkSeed → AuthPath s k.sk_seed (secret k).pkSeed) :
    Std.bind (slh_dsa_gate_b.sign k m ctx (opt.map Array.to_slice)) (fun v => ok (observed v)) =
      ok (Spec.Fips205.sign shake_128s (encodeSk (secret k)) (bytes m) (bytes ctx)
        (Split.bytes (opt.getD k.verifying_key.pk_seed))) := by
  by_cases hc : 255 < ctx.val.length
  · obtain ⟨h,e⟩ := sign_rejects_long_context k m ctx (opt.map Array.to_slice) hc
      (Split.bytes (opt.getD k.verifying_key.pk_seed))
    rw [h,e,bind_ok];rfl
  obtain ⟨sig,hg,eg⟩ := raw_sign_of_xmss_auth k (framed m ctx) opt paths
  have e : Sponge.message (framed m ctx) = framedMessage m ctx := framed_bytes m ctx
  have hl : ¬255 < (bytes ctx).length := by simpa [bytes] using hc
  rw [e] at eg
  rw [sign_context k m ctx opt (by omega),hg,bind_ok,bind_ok,observed,eg,
    Spec.Fips205.sign,ite_eq_right hl]
  rfl

end SlhSignRelease
