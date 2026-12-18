/-
`fors_pk_from_sig::<16>`'s output is FIPS 205's `fors_pkFromSig` (Algorithm 17) for the SHAKE
parameter sets with `n = 16`: `fpk16_eq_spec`. The code climbs on the parity of the tree index
`ti = i·2^a + d`; the standard on the parity of the digit `d`; below height `a` they agree.
-/
import Harness.Shake.Fpk16Body
open Arm64 ProofLib Harness.Adrs Harness.Shake.Start16

namespace Harness.Shake.Fpk16

theorem adrs_roots (adrs : Spec.Adrs) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hkp : adrs.keypair = kp.toNat) :
    toSpec layer tree 4#32 kp 0#32 0#32 =
      { adrs.setTypeAndClear Spec.FORS_ROOTS with keypair := adrs.keypair } := by
  obtain ⟨l, t, ty, k, w2, w3⟩ := adrs
  simp only at hla htr hkp
  simp [toSpec, Spec.Adrs.setTypeAndClear, Spec.FORS_ROOTS, hla, htr, hkp]

theorem block_sk (p : Spec.Params) (hn : p.n = 16) (sig : List (BitVec 8)) (x : Nat) :
    Spec.block p sig x = ProofLib.ByteSlice.slice sig (16 * x) 16 := by
  simp only [Spec.block, ProofLib.ByteSlice.slice, hn, Nat.mul_comm x 16]

theorem flatMap_congr' {α : Type} {l : List Nat} {f g : Nat → List α} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem leaf_eq (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16)
    (seed sig : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = typ.toNat) (hkp : adrs.keypair = kp.toNat) (x ti : Nat) (hti : ti < 2 ^ 32) :
    leafN seed layer tree typ kp sig x ti =
      Spec.F p seed { adrs with word2 := 0, word3 := ti } (Spec.block p sig x) := by
  simp only [leafN, Spec.F, hf, hn]
  rw [show (0#32 : BitVec 32) = BitVec.ofNat 32 0 from rfl,
    Climb16.adrs_eq adrs layer tree typ kp hla htr hty hkp 0 ti (by decide) hti, block_sk p hn]

/-- `fors_pk_from_sig::<16>` computes FIPS 205's `fors_pkFromSig` (SHAKE, `n = 16`) under any
address whose layer, tree, type and key pair are the words the code reads. -/
theorem fpk16_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16)
    (seed sig md : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = typ.toNat) (hkp : adrs.keypair = kp.toNat)
    (a K : Nat) (ha : a < 32) (hpa : p.a = a) (hpk : p.k = K) (hKa : K * 2 ^ a ≤ 2 ^ 32) :
    Sponge.finishRef (rootsSt seed layer tree typ kp sig (digits md a K) a K).1
        (rootsSt seed layer tree typ kp sig (digits md a K) a K).2 16 =
      Spec.forsPkFromSig p sig md seed adrs := by
  simp only [rootsSt, tStart, result]
  rw [← Sponge.absorbL_append, ← Sponge.shake256_eq]
  simp only [Spec.forsPkFromSig, Spec.T, hf, hn, hpa, hpk]
  rw [adrs_roots adrs layer tree kp hla htr hkp]
  congr 2
  simp only [rootsFrom]
  rw [List.range_eq_range']
  refine flatMap_congr' fun j hj => ?_
  have hjK : j < K := by simp [List.mem_range'] at hj; omega
  have hl : j < (digits md a K).length := by rw [b2bGo_length]; exact hjK
  have hdlt : (digits md a K)[j] < 2 ^ a := b2bGo_lt md a K 0 0 0 _ (List.getElem_mem hl)
  have hgd : (digits md a K).getD j 0 = (Spec.base2b md a K)[j]! := by
    simp only [Spec.base2b, digits, List.getD_eq_getElem?_getD, List.getElem!_eq_getElem?_getD]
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
  rw [show 16 * (j * (a + 1) + 1) = 16 * (j * (a + 1)) + 16 from by omega]
  rw [hgd, Nat.add_comm _ (j * 2 ^ a), leaf_eq p hf hn seed sig layer tree typ kp adrs hla htr hty hkp
    _ _ hT, Climb16.climb_eq p hf hn seed sig _ layer tree typ kp adrs hla htr hty hkp j _ a _ ha hT]

end Harness.Shake.Fpk16
