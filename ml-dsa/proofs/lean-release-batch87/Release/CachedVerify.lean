import Release.Composition
import Release.CacheRows

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open module_lattice.algebra ml_dsa.verifying.VerifyingKeyMlDsa87
open ml_dsa.verifying.batch
namespace MlRelease
open Wire DecodeStrict VerifyRow
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

/-- The width-one branch of verify_chunk uses a decoded verification key
with precomputed transforms, not the cold single-verification function. -/
theorem cached_verify_of_samples (key : Array U8 2592#usize) (msg ctx : Slice U8)
    (sig : Array U8 4627#usize) (hc : ctx.val.length ≤ 255)
    (samples : SamplesComplete (wire key) (wire sig)) :
    verify_one_encoded key msg sig ctx =
      ok (verify mlDsa87 (wire key) (bytes msg) (bytes ctx) (wire sig)) := by
  obtain ⟨o,hd,eo,hz⟩ := sig87_canonical z87_agrees sig
  rw [verify_one_encoded,hd,bind_ok]
  cases o with
  | none =>
    obtain ⟨h₁,h₂⟩ := verify_rejected_signature key msg ctx sig eo.symm
    exact h₂.symm.trans h₁
  | some sigma =>
    obtain ⟨pk,hp,hr,_⟩ := pk87_refines key
    have hs : checked mlDsa87 (wire sig) = some (sigView87 sigma) := eo.symm
    obtain ⟨m,c,ha,hb⟩ := samples pk _ hp hs
    have hctx : ¬ (bytes ctx).length > 255 := by simpa [bytes] using hc
    have hlen : ¬ ctx.len > 255#usize := by change ¬ ctx.len.val > 255;simpa [Slice.len] using hc
    rw [verify,ite_eq_right hctx]
    have spec : verifyInternal mlDsa87 (wire key) (framed msg ctx) (wire sig) =
        answer (wire key) (framed msg ctx) pk (sigView87 sigma) m c := by
      rw [spec_result (wire key) (framed msg ctx) (wire sig) pk (sigView87 sigma) hp hs,ha,hb]
    obtain ⟨vk,hvk,htr,cm,em,hv⟩ := Cache.key_refines key pk hp hr m ha
    obtain ⟨mb,mu,hm,hu,eu⟩ := representative vk.precomputed_values.inner.tr ctx msg
    obtain ⟨cp,hcp,cc,ec⟩ := Ball.sample_in_ball_refines sigma.c_tilde.to_slice c
      (by rw [bytes,Array.val_to_slice];exact hb)
    obtain ⟨z,hzv,cz,ez⟩ := vector_refines sigma.z.inner (hz sigma rfl)
    obtain ⟨ch,hch,cch,ech⟩ := challenge_ntt cp cc
    rw [ml_dsa.sampling.sample_in_ball] at hcp
    obtain ⟨zero,hzero,hball⟩ := bind_eq_ok hcp
    have go := Cache.check vk pk cm hv z cz ch cch sigma.h mu sigma.c_tilde zero (Array.repeat 1024#usize 0#u8)
    rw [eu,htr,Cache.highs,em,ez,ech,ec] at go
    dsimp only
    rw [hvk,bind_ok,verify_with_context,lift,bind_ok,raw_verify_with_context,ite_eq_right hlen]
    simp only [module_lattice.maybe_box.MaybeBox_1.Insts.CoreOpsDerefDeref.deref,
      Mono.ha_as_slice,bind_ok,hm,hu,verify_mu,raw_verify_mu,has_avx512,
      Bool.false_eq_true,↓reduceIte,
      module_lattice.maybe_box.MaybeBox_3.Insts.CoreOpsDerefDeref.deref,
      typenum.uint.UInt_27.Insts.TypenumMarker_traitsUnsigned.USIZE]
    apply bind_step hzero
    apply bind_step hball
    apply bind_step (Cache.zero_buf 1024#usize)
    apply bind_step hzv
    apply bind_step hch
    simp only [Mono.ha_as_slice,bind_ok] at go
    exact go.trans (congrArg Result.ok spec.symm)

end MlRelease
