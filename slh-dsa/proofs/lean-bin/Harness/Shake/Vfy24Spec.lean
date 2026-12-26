/-
`slh_verify_internal::<24>` against FIPS 205 Algorithm 20: what the binary computes, step by step,
is `Spec.slhVerifyInternal` on a valid SHAKE parameter set with `n = 24`, through the `n`-generic
`VfySpec.vfy_eq_spec`.
-/
import Harness.Shake.HMsg24Ok
import Harness.Shake.Fpk24Spec
import Harness.Shake.Ht24Spec
import Harness.Shake.VfySpec
open Arm64 ProofLib

namespace Harness.Shake.Vfy24

open Harness.Shake.Vfy16 (treeB leafB)

/-- The digest `h_msg` returns. -/
abbrev dig24 (p : Spec.Params) (msg sig pk : List (BitVec 8)) : List (BitVec 8) :=
  Sponge.finishRef (HMsg24.result (sig.take 24) (pk.take 24) ((pk.drop 24).take 24) msg).1
    (HMsg24.result (sig.take 24) (pk.take 24) ((pk.drop 24).take 24) msg).2 p.m

/-- `fors_pk_from_sig`'s output. -/
abbrev forsOut24 (p : Spec.Params) (msg sig pk : List (BitVec 8)) : List (BitVec 8) :=
  Sponge.finishRef
    (Fpk24.rootsSt (pk.take 24) 0#32 (BitVec.ofNat 64 (treeB p (dig24 p msg sig pk))) 3#32
      (BitVec.ofNat 32 (leafB p (dig24 p msg sig pk))) ((sig.drop 24).take p.forsSigBytes)
      (Fpk16.digits ((dig24 p msg sig pk).take p.mdBytes) p.a p.k) p.a p.k).1
    (Fpk24.rootsSt (pk.take 24) 0#32 (BitVec.ofNat 64 (treeB p (dig24 p msg sig pk))) 3#32
      (BitVec.ofNat 32 (leafB p (dig24 p msg sig pk))) ((sig.drop 24).take p.forsSigBytes)
      (Fpk16.digits ((dig24 p msg sig pk).take p.mdBytes) p.a p.k) p.a p.k).2 24

/-- The node the hypertree loop leaves. -/
abbrev nodeB24 (p : Spec.Params) (msg sig pk : List (BitVec 8)) : List (BitVec 8) :=
  ((List.range' 0 p.d).foldl
    (Ht24.htStep (pk.take 24) (sig.drop (24 + p.forsSigBytes)) p.hp (1224 + 24 * p.hp))
    (forsOut24 p msg sig pk, treeB p (dig24 p msg sig pk), leafB p (dig24 p msg sig pk))).1

theorem sig_eq24 (p : Spec.Params) (hn : p.n = 24) (hv : p.Valid) :
    p.sigBytes = 24 + 24 * (p.k * (p.a + 1)) + p.d * ((p.hp + 51) * 24) := by
  simp only [VfySpec.sig_eq p hv, hn]

/-- The verdict the binary computes is FIPS 205's. -/
theorem vfy24_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 24)
    (hv : p.Valid) (msg sig pk : List (BitVec 8)) (hsig : sig.length = p.sigBytes) :
    Spec.slhVerifyInternal p msg sig pk = (nodeB24 p msg sig pk == (pk.drop 24).take 24) := by
  have hl := hv.lgw_eq
  have hX : p.xmssSigBytes = 1224 + 24 * p.hp := by rw [VfySpec.xmss_eq p hv, hn]; omega
  have h := VfySpec.vfy_eq_spec p hv msg sig pk hsig (dig24 p msg sig pk) (forsOut24 p msg sig pk)
    (nodeB24 p msg sig pk) ?_ ?_ ?_
  · rwa [hn] at h
  · rw [hn]; exact (HMsg24.hMsg24_eq_spec p hf _ _ _ _).symm
  · rw [hn]
    exact (Fpk24.fpk24_eq_spec p hf hn (pk.take 24) _ _ 0#32 _ 3#32 _ _
      (VfySpec.forsAdrs_layer _ _) (VfySpec.forsAdrs_tree _ _ (VfySpec.treeB_lt p hv _))
      (VfySpec.forsAdrs_typ _ _) (VfySpec.forsAdrs_keypair _ _ (VfySpec.leafB_lt p hv _))
      p.a p.k (by have := hv.a_le; omega) rfl rfl (VfySpec.ka_le p hv)).symm
  · rw [hn, Ht24.ht24_eq_spec p hf hn hl p.hp rfl (by have := hv.hp_le; omega)
      (by have := hv.d_le; omega) _ _ _ (Xpk24.finishRef_length _ _ _) _ _
      (VfySpec.treeB_lt p hv _) (VfySpec.leafB_lt p hv _), hX]

end Harness.Shake.Vfy24
