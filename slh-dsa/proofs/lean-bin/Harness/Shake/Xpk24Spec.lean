/-
`xmss_pk_from_sig::<24>`'s output is FIPS 205's `xmss_pkFromSig` (Algorithm 11) for the SHAKE
parameter sets with `n = 24`: `xpk24_eq_spec`. With `xpk24_ok`, the function computes
`Spec.xmssPkFromSig`.
-/
import Harness.Shake.Xpk24Ok
import Harness.Shake.Xmss24Spec
import Harness.Shake.WDig24Spec
open Arm64 ProofLib Harness.Adrs Harness.Shake.Start24

namespace Harness.Shake.Xpk24

theorem block_wsig (p : Spec.Params) (hn : p.n = 24) (sig : List (BitVec 8)) (c : Nat) (hc : c < 51) :
    Spec.block p (sig.take 1224) c = chunk sig c := by
  simp only [Spec.block, chunk, ProofLib.ByteSlice.slice, hn, List.drop_take, List.take_take]
  congr 1
  · omega
  · rw [Nat.mul_comm]

/-- The WOTS+ public key the code compresses is `wots_pkFromSig` (Algorithm 8). -/
theorem node_eq (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 24) (hl : p.lgw = 4)
    (seed sig msg : List (BitVec 8)) (hm : msg.length = 24) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat) :
    Sponge.finishRef (pkP seed layer tree kp sig (WDig24.wdig msg) 51).1
        (pkP seed layer tree kp sig (WDig24.wdig msg) 51).2 24 =
      Spec.wotsPkFromSig p (sig.take 1224) msg seed
        { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := kp.toNat } := by
  have hlen := Xmss24.len51 p hn hl
  have hw : p.w - 1 = 15 := by simp only [Spec.Params.w, hl]
  have hdl := wdig_length msg hm
  have hlt := wdig_lt msg
  unfold Spec.wotsPkFromSig
  rw [WDig24.wotsDigits_eq p hn hl msg hm]
  simp only [Spec.T, Spec.chain, Spec.F, hf, hn, hlen, hw]
  simp only [pkP, result]
  rw [← Sponge.absorbL_append, ← Sponge.shake256_eq]
  have hT : (List.range 51).flatMap (vP seed layer tree kp sig (WDig24.wdig msg)) =
      (List.range 51).flatMap fun c =>
        (List.range (15 - (WDig24.wdig msg)[c]!)).foldl (fun tmp j => Spec.shake256 (seed ++
          Spec.Adrs.bytes { { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := kp.toNat } with
            word2 := c, word3 := (WDig24.wdig msg)[c]! + j } ++ tmp) 24)
          (Spec.block p (sig.take 1224) c) := by
    apply Xmss16.flatMap_range_congr
    intro c hc
    have hc' : (BitVec.ofNat 32 c).toNat = c := Xmss16.ofNat_toNat32 c (by omega)
    have hd : (WDig24.wdig msg)[c]! < 16 := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hlt c (by omega)
    simp only [vP]
    generalize (WDig24.wdig msg)[c]! = dc at *
    rw [Xmss24.chainH_foldl, block_wsig p hn sig c hc]
    refine Xmss16.foldl_range_congr _ _ (fun y k hk => ?_)
    simp only [Xmss24.Fh]
    refine congrArg (fun a : Spec.Adrs => Spec.shake256 (seed ++ a.bytes ++ y) 24) ?_
    simp [toSpec, Spec.Adrs.setTypeAndClear, Spec.WOTS_HASH, hla, htr, hc',
      Xmss16.ofNat_toNat32 (dc + k) (by omega)]
  rw [hT]
  refine congrArg (fun a : Spec.Adrs => Spec.shake256 (seed ++ a.bytes ++ _) 24) ?_
  simp [toSpec, Spec.wotsPkAdrs, Spec.Adrs.setTypeAndClear, Spec.WOTS_PK, hla, htr]

/-- `xmss_pk_from_sig::<24>` computes FIPS 205's `xmss_pkFromSig` (SHAKE, `n = 24`) for the
leaf index `idx = kp`, under any address whose layer and tree are the ones the code is given. -/
theorem xpk24_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 24) (hl : p.lgw = 4)
    (hp : Nat) (hhp : p.hp = hp) (hp32 : hp < 32)
    (seed sig msg : List (BitVec 8)) (hm : msg.length = 24) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat) :
    rootP seed layer tree kp sig (WDig24.wdig msg) hp =
      Spec.xmssPkFromSig p kp.toNat sig msg seed adrs := by
  have hlen := Xmss24.len51 p hn hl
  unfold Spec.xmssPkFromSig
  simp only [hlen, hn, hhp]
  rw [← node_eq p hf hn hl seed sig msg hm layer tree kp adrs hla htr]
  unfold rootP
  have hk := kp.isLt
  have e := Climb24.climb_eq p hf hn seed sig
    (Sponge.finishRef (pkP seed layer tree kp sig (WDig24.wdig msg) 51).1
      (pkP seed layer tree kp sig (WDig24.wdig msg) 51).2 24) layer tree 2#32 0#32
    (adrs.setTypeAndClear Spec.TREE) (by simp [Spec.Adrs.setTypeAndClear, hla])
    (by simp [Spec.Adrs.setTypeAndClear, htr]) (by simp [Spec.Adrs.setTypeAndClear, Spec.TREE])
    (by simp [Spec.Adrs.setTypeAndClear]) 0 kp.toNat hp 50 hp32 (by simpa using hk)
  simp only [Nat.zero_mul, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd] at e
  exact e

end Harness.Shake.Xpk24
