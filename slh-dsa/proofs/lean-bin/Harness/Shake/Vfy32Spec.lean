/-
`slh_verify_internal::<32>` against FIPS 205 Algorithm 20: the binary's models of `h_msg`,
`fors_pk_from_sig` and the hypertree loop, plugged into the `n`-generic `VfySpec.vfy_eq_spec`.
-/
import Harness.Shake.HMsg32Ok
import Harness.Shake.Fpk32Spec
import Harness.Shake.Ht32Spec
import Harness.Shake.VfySpec
open Arm64 ProofLib

namespace Harness.Shake.Vfy32

open Harness.Shake.Vfy16 (treeB leafB)
open Harness.Shake.VfySpec (forsAdrs)

/-- The digest `h_msg` returns. -/
abbrev dig32 (p : Spec.Params) (msg sig pk : List (BitVec 8)) : List (BitVec 8) :=
  Sponge.finishRef (HMsg32.result (sig.take 32) (pk.take 32) ((pk.drop 32).take 32) msg).1
    (HMsg32.result (sig.take 32) (pk.take 32) ((pk.drop 32).take 32) msg).2 p.m

/-- `fors_pk_from_sig`'s output. -/
abbrev forsOut32 (p : Spec.Params) (msg sig pk : List (BitVec 8)) : List (BitVec 8) :=
  Sponge.finishRef
    (Fpk32.rootsSt (pk.take 32) 0#32 (BitVec.ofNat 64 (treeB p (dig32 p msg sig pk))) 3#32
      (BitVec.ofNat 32 (leafB p (dig32 p msg sig pk))) ((sig.drop 32).take p.forsSigBytes)
      (Fpk16.digits ((dig32 p msg sig pk).take p.mdBytes) p.a p.k) p.a p.k).1
    (Fpk32.rootsSt (pk.take 32) 0#32 (BitVec.ofNat 64 (treeB p (dig32 p msg sig pk))) 3#32
      (BitVec.ofNat 32 (leafB p (dig32 p msg sig pk))) ((sig.drop 32).take p.forsSigBytes)
      (Fpk16.digits ((dig32 p msg sig pk).take p.mdBytes) p.a p.k) p.a p.k).2 32

/-- The node the hypertree loop leaves. -/
abbrev nodeB32 (p : Spec.Params) (msg sig pk : List (BitVec 8)) : List (BitVec 8) :=
  ((List.range' 0 p.d).foldl
    (Ht32.htStep (pk.take 32) (sig.drop (32 + p.forsSigBytes)) p.hp (2144 + 32 * p.hp))
    (forsOut32 p msg sig pk, treeB p (dig32 p msg sig pk), leafB p (dig32 p msg sig pk))).1

/-- The verdict the binary computes is FIPS 205's. -/
theorem vfy32_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 32)
    (hv : p.Valid) (msg sig pk : List (BitVec 8)) (hsig : sig.length = p.sigBytes) :
    Spec.slhVerifyInternal p msg sig pk = (nodeB32 p msg sig pk == (pk.drop 32).take 32) := by
  have hl := hv.lgw_eq
  have hX : p.xmssSigBytes = 2144 + 32 * p.hp := by rw [VfySpec.xmss_eq p hv, hn]; omega
  have h := VfySpec.vfy_eq_spec p hv msg sig pk hsig (dig32 p msg sig pk) (forsOut32 p msg sig pk)
    (nodeB32 p msg sig pk) ?_ ?_ ?_
  · rwa [hn] at h
  · rw [hn]; exact (HMsg32.hMsg32_eq_spec p hf _ _ _ _).symm
  · rw [hn]
    exact (Fpk32.fpk32_eq_spec p hf hn (pk.take 32) _ _ 0#32 _ 3#32 _ _
      (VfySpec.forsAdrs_layer _ _) (VfySpec.forsAdrs_tree _ _ (VfySpec.treeB_lt p hv _))
      (VfySpec.forsAdrs_typ _ _) (VfySpec.forsAdrs_keypair _ _ (VfySpec.leafB_lt p hv _))
      p.a p.k (by have := hv.a_le; omega) rfl rfl (VfySpec.ka_le p hv)).symm
  · rw [hn, Ht32.ht32_eq_spec p hf hn hl p.hp rfl (by have := hv.hp_le; omega)
      (by have := hv.d_le; omega) _ _ _ (Xpk32.finishRef_length _ _ _) _ _
      (VfySpec.treeB_lt p hv _) (VfySpec.leafB_lt p hv _), hX]

end Harness.Shake.Vfy32
