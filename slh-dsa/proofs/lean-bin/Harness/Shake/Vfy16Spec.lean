/-
`slh_verify_internal::<16>` against FIPS 205 Algorithm 20: what the binary computes, step by step,
is `Spec.slhVerifyInternal` on a valid SHAKE parameter set with `n = 16`.
-/
import Harness.Shake.HMsg16Ok
import Harness.Shake.Fpk16Spec
import Harness.Shake.Ht16Spec
open Arm64 ProofLib

namespace Harness.Shake.Vfy16

/-- The digest `h_msg` returns. -/
abbrev dig (p : Spec.Params) (msg sig pk : List (BitVec 8)) : List (BitVec 8) :=
  Sponge.finishRef (HMsg16.result (sig.take 16) (pk.take 16) ((pk.drop 16).take 16) msg).1
    (HMsg16.result (sig.take 16) (pk.take 16) ((pk.drop 16).take 16) msg).2 p.m

/-- The tree index as the binary computes it: the big-endian integer mod `2^64`, then the shift
pair. -/
abbrev treeB (p : Spec.Params) (d : List (BitVec 8)) : Nat :=
  Spec.toInt ((d.drop p.mdBytes).take p.treeBytes) % 2 ^ 64 % 2 ^ (p.h - p.hp)

/-- The leaf index as the binary computes it. -/
abbrev leafB (p : Spec.Params) (d : List (BitVec 8)) : Nat :=
  Spec.toInt ((d.drop (p.mdBytes + p.treeBytes)).take p.leafBytes) % 2 ^ 64 % 2 ^ p.hp

/-- `fors_pk_from_sig`'s output. -/
abbrev forsOut (p : Spec.Params) (msg sig pk : List (BitVec 8)) : List (BitVec 8) :=
  Sponge.finishRef
    (Fpk16.rootsSt (pk.take 16) 0#32 (BitVec.ofNat 64 (treeB p (dig p msg sig pk))) 3#32
      (BitVec.ofNat 32 (leafB p (dig p msg sig pk))) ((sig.drop 16).take p.forsSigBytes)
      (Fpk16.digits ((dig p msg sig pk).take p.mdBytes) p.a p.k) p.a p.k).1
    (Fpk16.rootsSt (pk.take 16) 0#32 (BitVec.ofNat 64 (treeB p (dig p msg sig pk))) 3#32
      (BitVec.ofNat 32 (leafB p (dig p msg sig pk))) ((sig.drop 16).take p.forsSigBytes)
      (Fpk16.digits ((dig p msg sig pk).take p.mdBytes) p.a p.k) p.a p.k).2 16

/-- The node the hypertree loop leaves at `sp + 0x70`. -/
abbrev nodeB (p : Spec.Params) (msg sig pk : List (BitVec 8)) : List (BitVec 8) :=
  ((List.range' 0 p.d).foldl
    (Ht16.htStep (pk.take 16) (sig.drop (16 + p.forsSigBytes)) p.hp (560 + 16 * p.hp))
    (forsOut p msg sig pk, treeB p (dig p msg sig pk), leafB p (dig p msg sig pk))).1

theorem len_eq (p : Spec.Params) (hn : p.n = 16) (hl : p.lgw = 4) : p.len = 35 := by
  simp only [Spec.Params.len, Spec.Params.len1, Spec.Params.len2, Spec.Params.w, hn, hl]
  decide

theorem xmss_eq (p : Spec.Params) (hn : p.n = 16) (hl : p.lgw = 4) :
    p.xmssSigBytes = 560 + 16 * p.hp := by
  simp only [Spec.Params.xmssSigBytes, len_eq p hn hl, hn]; omega

theorem sig_eq (p : Spec.Params) (hn : p.n = 16) (hl : p.lgw = 4) (hv : p.Valid) :
    p.sigBytes = 16 + 16 * (p.k * (p.a + 1)) + p.d * ((p.hp + 35) * 16) := by
  simp only [Spec.Params.sigBytes, len_eq p hn hl, hn, hv.h_eq]
  rw [Nat.add_comm 1 p.a]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  omega

theorem hdiv (p : Spec.Params) (hv : p.Valid) : p.h / p.d = p.hp := by
  rw [hv.h_eq, Nat.mul_div_cancel_left _ (by have := hv.d_ge; omega)]

/-- The verdict the binary computes is FIPS 205's. -/
theorem vfy16_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16) (hl : p.lgw = 4)
    (hv : p.Valid) (msg sig pk : List (BitVec 8)) (hsig : sig.length = p.sigBytes) :
    Spec.slhVerifyInternal p msg sig pk = (nodeB p msg sig pk == (pk.drop 16).take 16) := by
  have hhp := hv.hp_le
  have htr := hv.tree_le
  have hdg : Spec.Hmsg p (sig.take 16) (pk.take 16) ((pk.drop 16).take 16) msg = dig p msg sig pk :=
    (HMsg16.hMsg16_eq_spec p hf _ _ _ _).symm
  have hT : Spec.digestTree p (dig p msg sig pk) = treeB p (dig p msg sig pk) := by
    simp only [Spec.digestTree, treeB, hdiv p hv]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 htr)]
  have hL : Spec.digestLeaf p (dig p msg sig pk) = leafB p (dig p msg sig pk) := by
    simp only [Spec.digestLeaf, leafB, hdiv p hv]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : p.hp ≤ 64))]
  have hTlt : treeB p (dig p msg sig pk) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) htr)
  have hLlt : leafB p (dig p msg sig pk) < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hb0 : Spec.block p pk 0 = pk.take 16 := by simp [Spec.block, hn]
  have hb1 : Spec.block p pk 1 = (pk.drop 16).take 16 := by simp [Spec.block, hn]
  have hF := Fpk16.fpk16_eq_spec p hf hn (pk.take 16) ((sig.drop 16).take p.forsSigBytes)
    ((dig p msg sig pk).take p.mdBytes) 0#32 (BitVec.ofNat 64 (treeB p (dig p msg sig pk))) 3#32
    (BitVec.ofNat 32 (leafB p (dig p msg sig pk)))
    { { Spec.Adrs.zero with tree := treeB p (dig p msg sig pk) }.setTypeAndClear Spec.FORS_TREE with
      keypair := leafB p (dig p msg sig pk) }
    rfl (by simp [Spec.Adrs.setTypeAndClear, Nat.mod_eq_of_lt hTlt]) rfl
    (by simp [Spec.Adrs.setTypeAndClear, Nat.mod_eq_of_lt hLlt])
    p.a p.k (by have := hv.a_le; omega) rfl rfl
    (by
      have h1 : p.k ≤ 35 := hv.k_le
      have h2 : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hv.a_le
      calc p.k * 2 ^ p.a ≤ 35 * 2 ^ 14 := Nat.mul_le_mul h1 h2
        _ ≤ 2 ^ 32 := by decide)
  have hH := Ht16.ht16_eq_spec p hf hn hl p.hp rfl (by omega) (by have := hv.d_le; omega)
    (pk.take 16) (sig.drop (16 + p.forsSigBytes)) (forsOut p msg sig pk)
    (Xpk16.finishRef_length _ _ _) (treeB p (dig p msg sig pk)) (leafB p (dig p msg sig pk)) hTlt hLlt
    ((pk.drop 16).take 16)
  simp only [Spec.slhVerifyInternal, hsig, ne_eq, not_true_eq_false, ↓reduceIte, hb0, hb1, hn, hdg,
    hT, hL]
  rw [← hF, hH, xmss_eq p hn hl]

end Harness.Shake.Vfy16
