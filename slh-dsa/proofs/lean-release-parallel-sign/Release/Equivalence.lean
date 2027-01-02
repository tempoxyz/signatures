import Release.Encoding
import Release.Jobs

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open SlhSignRelease SlhSignRelease.Direct
namespace SlhParallel
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- For each accepted context, the full parallel call succeeds and its
    signature is Algorithm 19 applied to the Algorithm 22 frame. -/
theorem parallel_sign_refines_signInternal (k : Key) (m ctx : Slice U8) (opt : Option Node)
    (hc : ctx.val.length ≤ 255) :
    ∃ sig, @slh_dsa_gate_b.parallel_sign production k m ctx (opt.map Array.to_slice) =
        ok (.Ok sig) ∧
      signatureBytes sig = signInternal shake_128s (encodeSk (secret k)) (framedMessage m ctx)
        (Split.bytes (opt.getD k.verifying_key.pk_seed)) := by
  obtain ⟨s,r,md,t,i,hs,_,_,_,_,_,hi,hcall,hspec⟩ := to_jobs k m ctx opt hc
  obtain ⟨sig,hg,eg⟩ := finish_refines k s hs r md t i hi
  have hl : ¬255 < (bytes ctx).length := by simpa [bytes] using Nat.not_lt.mpr hc
  rw [Spec.Fips205.sign,ite_eq_right hl] at hspec
  exact ⟨sig,hcall.trans hg,eg.trans (Option.some.inj hspec).symm⟩

/-- Algorithm 22, with the extracted worker bound to the indexed map.
    A missing randomness input selects PK.seed. -/
theorem parallel_sign_refines_fips205 (k : Key) (m ctx : Slice U8) (opt : Option Node) :
    Std.bind (@slh_dsa_gate_b.parallel_sign production k m ctx (opt.map Array.to_slice))
      (fun v => ok (observed v)) =
    ok (Spec.Fips205.sign shake_128s (encodeSk (secret k)) (bytes m) (bytes ctx)
      (Split.bytes (opt.getD k.verifying_key.pk_seed))) := by
  by_cases hc : 255 < ctx.val.length
  · have hl : 255 < (bytes ctx).length := by simpa [bytes] using hc
    rw [parallel_context_too_long k m ctx _ hc,bind_ok,Spec.Fips205.sign,ite_eq_left hl];rfl
  obtain ⟨sig,hg,eg⟩ := parallel_sign_refines_signInternal k m ctx opt (by omega)
  have hl : ¬255 < (bytes ctx).length := by simpa [bytes] using hc
  rw [hg,bind_ok,observed,eg,Spec.Fips205.sign,ite_eq_right hl];rfl

theorem typed_eq (k : Key) (m ctx : Slice U8) (opt : Option Node) :
    @slh_dsa_gate_b.parallel_sign production k m ctx (opt.map Array.to_slice) =
      slh_dsa_gate_b.sign k m ctx (opt.map Array.to_slice) := by
  by_cases hc : 255 < ctx.val.length
  · rw [parallel_context_too_long k m ctx _ hc,sign_context_too_long k m ctx _ hc]
  obtain ⟨p,hp,ep⟩ := parallel_sign_refines_signInternal k m ctx opt (by omega)
  obtain ⟨q,hq,eq⟩ := raw_sign_refines_fips205 k (framed m ctx) opt
  have e : Sponge.message (framed m ctx) = framedMessage m ctx := framed_bytes m ctx
  rw [e] at eq
  rw [hp,sign_context k m ctx opt (by omega),hq,bind_ok,signature_injective p q (ep.trans eq.symm)]

/-- Equality of the entire extracted results, including both input errors.
    No restriction on the message, context or randomness slice is required. -/
theorem parallel_sign_eq_sign (k : Key) (m ctx : Slice U8) (random : Option (Slice U8)) :
    @slh_dsa_gate_b.parallel_sign production k m ctx random =
      slh_dsa_gate_b.sign k m ctx random := by
  cases random with
  | none => exact typed_eq k m ctx none
  | some r =>
    by_cases hr : r.val.length = 16
    · let x : Node := Array.from r.val hr
      have he : x.to_slice = r := by apply Slice.ext; simp [x]
      rw [← he]
      exact typed_eq k m ctx (some x)
    · rw [parallel_randomizer_wrong_size k m ctx r hr,sign_randomizer_wrong_size k m ctx r hr]

/-- Agreement on the full 7,856-byte signature whenever signing succeeds. -/
theorem parallel_signature_bytes (k : Key) (m ctx : Slice U8) (random : Option (Slice U8))
    (p q : Sig) (hp : @slh_dsa_gate_b.parallel_sign production k m ctx random = ok (.Ok p))
    (hq : slh_dsa_gate_b.sign k m ctx random = ok (.Ok q)) :
    signatureBytes p = signatureBytes q ∧ (signatureBytes p).length = 7856 := by
  rw [parallel_sign_eq_sign,hq] at hp
  cases Result.ok_injective hp
  refine ⟨rfl,?_⟩
  have h (x : HtSig) : (htBytes x).length = 4928 := by
    change (x.val.flatMap xmssBytes).length = _
    rw [flat_length _ _ 704 xmss_length,Array.property];rfl
  rw [signatureBytes,List.length_append,List.length_append,node_length,fors_length,h]

end SlhParallel
