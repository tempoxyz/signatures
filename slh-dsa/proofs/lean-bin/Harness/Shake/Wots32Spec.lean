/-
`wotsPk` is FIPS 205's `wots_pkGen` (Algorithm 6) for the SHAKE parameter sets with `n = 32`:
`wotsPk_eq_spec`. Together with `wots_main` this says `wots_pk_gen::<32>` computes
`Spec.wotsPkGen` under the address it is given.
-/
import Harness.Shake.Wots32Leaf
import Harness.Shake.Xmss16Spec
open Arm64 ProofLib Harness.Adrs
open Harness.Shake.Xmss16 (flatMap_range_congr foldl_range_congr ofNat_toNat32)

namespace Harness.Shake.Wots32

theorem len67 (p : Spec.Params) (hn : p.n = 32) (hl : p.lgw = 4) : p.len = 67 := by
  simp only [Spec.Params.len, Spec.Params.len1, Spec.Params.len2, Spec.Params.w, hn, hl]
  decide

theorem chainH_foldl (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (ty kp c : BitVec 32) (n : Nat) : ∀ (j : Nat) (m : List (BitVec 8)),
      chainH seed layer tree ty kp c j n m =
        (List.range n).foldl (fun tmp k => Fh seed layer tree ty kp c (BitVec.ofNat 32 (j + k)) tmp) m := by
  induction n with
  | zero => intro j m; rfl
  | succ n ih =>
    intro j m
    rw [chainH, ih, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, Nat.add_zero]
    exact foldl_range_congr n _ (fun y k _ => by rw [show j + 1 + k = j + (k + 1) by omega])

/-- `wots_pk_gen::<32>`'s output is `wots_pkGen` (Algorithm 6) under any address whose layer,
tree, type and key pair are the six words the function reads. -/
theorem wotsPk_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 32) (hl : p.lgw = 4)
    (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (ty kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = ty.toNat) (hkp : adrs.keypair = kp.toNat) :
    wotsPk seed sk layer tree ty kp = Spec.wotsPkGen p sk seed adrs := by
  have hlen := len67 p hn hl
  have hw : p.w - 1 = 15 := by simp only [Spec.Params.w, hl]
  unfold Spec.wotsPkGen
  simp only [Spec.T, Spec.PRF, Spec.chain, Spec.F, hf, hn, hlen, hw]
  have hT : tmpL seed sk layer tree ty kp 67 = (List.range 67).flatMap fun c =>
      (List.range 15).foldl (fun tmp j => Spec.shake256 (seed ++ Spec.Adrs.bytes
        { adrs with word2 := c, word3 := 0 + j } ++ tmp) 32)
        (Spec.shake256 (seed ++ Spec.Adrs.bytes { Spec.wotsSkAdrs adrs with word2 := c } ++ sk) 32) := by
    apply flatMap_range_congr
    intro c hc
    have hc' : (BitVec.ofNat 32 c).toNat = c := ofNat_toNat32 c (by omega)
    simp only [vC, skC]
    rw [chainH_foldl]
    rw [show toSpec layer tree 5#32 kp (BitVec.ofNat 32 c) 0#32 =
        { Spec.wotsSkAdrs adrs with word2 := c } from by
      simp [toSpec, Spec.wotsSkAdrs, Spec.Adrs.setTypeAndClear, Spec.WOTS_PRF, hla, htr, hkp, hc']]
    refine foldl_range_congr 15 _ (fun y k hk => ?_)
    simp only [Fh]
    refine congrArg (fun a : Spec.Adrs => Spec.shake256 (seed ++ a.bytes ++ y) 32) ?_
    simp [toSpec, hla, htr, hty, hkp, hc', ofNat_toNat32 k (by omega)]
  unfold wotsPk
  rw [hT]
  refine congrArg (fun a : Spec.Adrs => Spec.shake256 (seed ++ a.bytes ++ _) 32) ?_
  simp [toSpec, Spec.wotsPkAdrs, Spec.Adrs.setTypeAndClear, Spec.WOTS_PK, hla, htr, hkp]

end Harness.Shake.Wots32
