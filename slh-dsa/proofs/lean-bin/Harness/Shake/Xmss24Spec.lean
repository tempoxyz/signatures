/-
`xmssH` is FIPS 205's `xmss_node` (Algorithm 9) for the SHAKE parameter sets with `n = 24`:
`xmssH_eq_spec`. Together with `xmss24_ok` this says `xmss_node::<24>` computes `Spec.xmssNode`.
-/
import Harness.Shake.Xmss24Node
import Harness.Shake.Xmss16Spec
open Arm64 ProofLib Harness.Adrs
open Harness.Shake.Xmss16 (flatMap_range_congr foldl_range_congr ofNat_toNat32 shl_toNat shl_or_toNat)

namespace Harness.Shake.Xmss24

theorem len51 (p : Spec.Params) (hn : p.n = 24) (hl : p.lgw = 4) : p.len = 51 := by
  simp only [Spec.Params.len, Spec.Params.len1, Spec.Params.len2, Spec.Params.w, hn, hl]
  decide

theorem chainH_foldl (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i c : BitVec 32)
    (n : Nat) : ∀ (j : Nat) (m : List (BitVec 8)), chainH seed layer tree i c j n m =
      (List.range n).foldl (fun tmp k => Fh seed layer tree i c (BitVec.ofNat 32 (j + k)) tmp) m := by
  induction n with
  | zero => intro j m; rfl
  | succ n ih =>
    intro j m
    rw [chainH, ih, List.range_succ_eq_map, List.foldl_cons, List.foldl_map, Nat.add_zero]
    exact foldl_range_congr n _ (fun y k _ => by rw [show j + 1 + k = j + (k + 1) by omega])

/-- The leaf is `wots_pkGen` (Algorithm 6) under `xmss_node`'s WOTS_HASH address. -/
theorem wotsH_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 24) (hl : p.lgw = 4)
    (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (i : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat) :
    wotsH seed sk layer tree i =
      Spec.wotsPkGen p sk seed { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := i.toNat } := by
  have hlen := len51 p hn hl
  have hw : p.w - 1 = 15 := by simp only [Spec.Params.w, hl]
  unfold Spec.wotsPkGen
  simp only [Spec.T, Spec.PRF, Spec.chain, Spec.F, hf, hn, hlen, hw]
  have hT : tmpL seed sk layer tree i 51 = (List.range 51).flatMap fun c =>
      (List.range 15).foldl (fun tmp j => Spec.shake256 (seed ++ Spec.Adrs.bytes
        { { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := i.toNat } with
          word2 := c, word3 := 0 + j } ++ tmp) 24)
        (Spec.shake256 (seed ++ Spec.Adrs.bytes { Spec.wotsSkAdrs
          { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := i.toNat } with word2 := c } ++ sk) 24) := by
    apply flatMap_range_congr
    intro c hc
    have hc' : (BitVec.ofNat 32 c).toNat = c := ofNat_toNat32 c (by omega)
    simp only [vC, skC]
    rw [chainH_foldl]
    rw [show toSpec layer tree 5#32 i (BitVec.ofNat 32 c) 0#32 = { Spec.wotsSkAdrs
        { adrs.setTypeAndClear Spec.WOTS_HASH with keypair := i.toNat } with word2 := c } from by
      simp [toSpec, Spec.wotsSkAdrs, Spec.Adrs.setTypeAndClear, Spec.WOTS_PRF, hla, htr, hc']]
    refine foldl_range_congr 15 _ (fun y k hk => ?_)
    simp only [Fh]
    refine congrArg (fun a : Spec.Adrs => Spec.shake256 (seed ++ a.bytes ++ y) 24) ?_
    simp [toSpec, Spec.Adrs.setTypeAndClear, Spec.WOTS_HASH, hla, htr, hc', ofNat_toNat32 k (by omega)]
  unfold wotsH
  rw [hT]
  refine congrArg (fun a : Spec.Adrs => Spec.shake256 (seed ++ a.bytes ++ _) 24) ?_
  simp [toSpec, Spec.wotsPkAdrs, Spec.Adrs.setTypeAndClear, Spec.WOTS_PK, hla, htr]

/-- `xmssH` is `xmss_node` (Algorithm 9), for a node whose leaves have 32-bit indices. -/
theorem xmssH_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 24) (hl : p.lgw = 4)
    (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat) :
    ∀ (z : Nat) (i : BitVec 32), (i.toNat + 1) * 2 ^ z ≤ 2 ^ 32 →
      xmssH seed sk layer tree z i = Spec.xmssNode p sk i.toNat z seed adrs := by
  intro z
  induction z with
  | zero =>
    intro i _
    simp only [xmssH, Spec.xmssNode]
    exact wotsH_eq_spec p hf hn hl seed sk layer tree i adrs hla htr
  | succ z ih =>
    intro i hi
    have hP : 2 ^ (z + 1) = 2 * 2 ^ z := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ z := Nat.one_le_two_pow
    have hdbl : (2 * i.toNat + 2) * 2 ^ z = (i.toNat + 1) * 2 ^ (z + 1) := by
      rw [show 2 * i.toNat + 2 = 2 * (i.toNat + 1) by omega, Nat.mul_assoc, Nat.mul_left_comm, hP]
    have h2 : 2 * i.toNat < 2 ^ 32 := by
      have : 2 * i.toNat + 2 ≤ (2 * i.toNat + 2) * 2 ^ z := Nat.le_mul_of_pos_right _ hpos
      omega
    have hz : z + 1 < 2 ^ 32 := by
      have h1 : z + 1 < 2 ^ (z + 1) := Nat.lt_two_pow_self
      have h3 : 2 ^ (z + 1) ≤ (i.toNat + 1) * 2 ^ (z + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hl' : ((i <<< 1).toNat + 1) * 2 ^ z ≤ 2 ^ 32 := by
      rw [shl_toNat i h2]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (hdbl ▸ hi)
    have hr' : (((i <<< 1) ||| 1#32).toNat + 1) * 2 ^ z ≤ 2 ^ 32 := by
      rw [shl_or_toNat i h2, show 2 * i.toNat + 1 + 1 = 2 * i.toNat + 2 by omega, hdbl]
      exact hi
    simp only [xmssH, Spec.xmssNode, Spec.H, hf, hn]
    rw [ih _ hl', ih _ hr', shl_toNat i h2, shl_or_toNat i h2]
    simp only [List.append_assoc]
    refine congrArg (fun a : Spec.Adrs => Spec.shake256 (seed ++ (a.bytes ++ _)) 24) ?_
    simp [toSpec, Spec.Adrs.setTypeAndClear, Spec.TREE, hla, htr, ofNat_toNat32 (z + 1) hz]

/-- `xmss_node::<24>` computes FIPS 205's `xmss_node`: `xmss24_ok`'s output, by `xmssH_eq_spec`,
for the SHAKE parameter sets with `n = 24` (`SLH-DSA-SHAKE-192s`/`192f`). -/
theorem xmss24_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 24) (hl : p.lgw = 4)
    (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (z : Nat) (i : BitVec 32)
    (hi : (i.toNat + 1) * 2 ^ z ≤ 2 ^ 32) :
    xmssH seed sk layer tree z i =
      Spec.xmssNode p sk i.toNat z seed { Spec.Adrs.zero with layer := layer.toNat, tree := tree.toNat } :=
  xmssH_eq_spec p hf hn hl seed sk layer tree _ rfl rfl z i hi

end Harness.Shake.Xmss24
