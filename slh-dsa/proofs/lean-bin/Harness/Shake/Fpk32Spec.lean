/-
`fors_pk_from_sig::<32>`'s output is FIPS 205's `fors_pkFromSig` (Algorithm 17) for the SHAKE
parameter sets with `n = 32`: `fpk32_eq_spec`, as for `n = 16`.
-/
import Harness.Shake.Fpk32Body
import Harness.Shake.Fpk16Spec
import Harness.Shake.Climb32
open Arm64 ProofLib Harness.Adrs Harness.Shake.Start32

namespace Harness.Shake.Fpk32

theorem block_sk (p : Spec.Params) (hn : p.n = 32) (sig : List (BitVec 8)) (x : Nat) :
    Spec.block p sig x = ProofLib.ByteSlice.slice sig (32 * x) 32 := by
  simp only [Spec.block, ProofLib.ByteSlice.slice, hn, Nat.mul_comm x 32]

theorem leaf_eq (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 32)
    (seed sig : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = typ.toNat) (hkp : adrs.keypair = kp.toNat) (x ti : Nat) (hti : ti < 2 ^ 32) :
    leafN seed layer tree typ kp sig x ti =
      Spec.F p seed { adrs with word2 := 0, word3 := ti } (Spec.block p sig x) := by
  simp only [leafN, Spec.F, hf, hn]
  rw [show (0#32 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
    Climb16.adrs_eq adrs layer tree typ kp hla htr hty hkp 0 ti (by decide) hti, block_sk p hn]

/-- `fors_pk_from_sig::<32>` computes FIPS 205's `fors_pkFromSig` (SHAKE, `n = 32`) under any
address whose layer, tree, type and key pair are the words the code reads. -/
theorem fpk32_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 32)
    (seed sig md : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = typ.toNat) (hkp : adrs.keypair = kp.toNat)
    (a K : Nat) (ha : a < 32) (hpa : p.a = a) (hpk : p.k = K) (hKa : K * 2 ^ a ≤ 2 ^ 32) :
    Sponge.finishRef (rootsSt seed layer tree typ kp sig (Fpk16.digits md a K) a K).1
        (rootsSt seed layer tree typ kp sig (Fpk16.digits md a K) a K).2 32 =
      Spec.forsPkFromSig p sig md seed adrs := by
  simp only [rootsSt, tStart, Start32.result]
  rw [← Sponge.absorbL_append, ← Sponge.shake256_eq]
  simp only [Spec.forsPkFromSig, Spec.T, hf, hn, hpa, hpk]
  rw [Fpk16.adrs_roots adrs layer tree kp hla htr hkp]
  congr 2
  simp only [rootsFrom]
  rw [List.range_eq_range']
  refine Fpk16.flatMap_congr' fun j hj => ?_
  have hjK : j < K := by simp [List.mem_range'] at hj; omega
  have hl : j < (Fpk16.digits md a K).length := by rw [Fpk16.b2bGo_length]; exact hjK
  have hdlt : (Fpk16.digits md a K)[j] < 2 ^ a := Fpk16.b2bGo_lt md a K 0 0 0 _ (List.getElem_mem hl)
  have hgd : (Fpk16.digits md a K).getD j 0 = (Spec.base2b md a K)[j]! := by
    simp only [Spec.base2b, Fpk16.digits, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
    rfl
  have hd : (Spec.base2b md a K)[j]! < 2 ^ a := by
    simp only [Spec.base2b, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl,
      Option.getD_some]
    exact hdlt
  have hT : j * 2 ^ a + (Spec.base2b md a K)[j]! < 2 ^ 32 := by
    have h1 : (j + 1) * 2 ^ a ≤ K * 2 ^ a := Nat.mul_le_mul_right _ hjK
    rw [Nat.succ_mul] at h1
    omega
  simp only [rootN]
  rw [show 32 * (j * (a + 1) + 1) = 32 * (j * (a + 1)) + 32 from by omega]
  rw [hgd, Nat.add_comm _ (j * 2 ^ a), leaf_eq p hf hn seed sig layer tree typ kp adrs hla htr hty hkp
    _ _ hT, Climb32.climb_eq p hf hn seed sig _ layer tree typ kp adrs hla htr hty hkp j _ a _ ha hT]

end Harness.Shake.Fpk32
