/-
`xmssH` is FIPS 205's `xmss_node` (Algorithm 9) for the SHAKE parameter sets with `n = 32`:
`xmssH_eq_spec`. Together with `xmss32_ok` this says `xmss_node::<32>` computes `Spec.xmssNode`.
-/
import Harness.Shake.Xmss32Node
import Harness.Shake.Wots32Spec
open Arm64 ProofLib Harness.Adrs
open Harness.Shake.Xmss16 (flatMap_range_congr foldl_range_congr ofNat_toNat32 shl_toNat shl_or_toNat)

namespace Harness.Shake.Xmss32

/-- `xmssH` is `xmss_node` (Algorithm 9), for a node whose leaves have 32-bit indices. -/
theorem xmssH_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 32) (hl : p.lgw = 4)
    (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat) :
    ∀ (z : Nat) (i : BitVec 32), (i.toNat + 1) * 2 ^ z ≤ 2 ^ 32 →
      xmssH seed sk layer tree z i = Spec.xmssNode p sk i.toNat z seed adrs := by
  intro z
  induction z with
  | zero =>
    intro i _
    simp only [xmssH, Spec.xmssNode]
    exact Wots32.wotsPk_eq_spec p hf hn hl seed sk layer tree 0#32 i _
      (by simp [Spec.Adrs.setTypeAndClear, hla]) (by simp [Spec.Adrs.setTypeAndClear, htr])
      (by simp [Spec.Adrs.setTypeAndClear, Spec.WOTS_HASH]) rfl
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
    refine congrArg (fun a : Spec.Adrs => Spec.shake256 (seed ++ (a.bytes ++ _)) 32) ?_
    simp [toSpec, Spec.Adrs.setTypeAndClear, Spec.TREE, hla, htr, ofNat_toNat32 (z + 1) hz]

/-- `xmss_node::<32>` computes FIPS 205's `xmss_node`: `xmss32_ok`'s output, by `xmssH_eq_spec`,
for the SHAKE parameter sets with `n = 32` (`SLH-DSA-SHAKE-256s`/`256f`). -/
theorem xmss32_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 32) (hl : p.lgw = 4)
    (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (z : Nat) (i : BitVec 32)
    (hi : (i.toNat + 1) * 2 ^ z ≤ 2 ^ 32) :
    xmssH seed sk layer tree z i =
      Spec.xmssNode p sk i.toNat z seed { Spec.Adrs.zero with layer := layer.toNat, tree := tree.toNat } :=
  xmssH_eq_spec p hf hn hl seed sk layer tree _ rfl rfl z i hi

end Harness.Shake.Xmss32
