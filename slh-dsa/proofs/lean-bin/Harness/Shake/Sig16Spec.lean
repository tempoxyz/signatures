/-
`slh_sign_internal::<16>` against FIPS 205 Algorithm 19, over pure data: the signature the binary
assembles (`signB`: `R`, the FORS signature, the hypertree signature, each as the binary's pieces
compute it) is `Spec.slhSignInternal` on a valid SHAKE parameter set with `n = 16`. No addresses,
registers or step counts.
-/
import Harness.Shake.Sig16FSpec
import Harness.Shake.Sig16HMath
import Harness.Shake.Vfy16Spec
open Arm64 ProofLib

namespace Harness.Shake.Sig16

/-- `R = PRF_msg(SK.prf, addrnd, M)`. -/
abbrev rB (msg sk addrnd : List (BitVec 8)) : List (BitVec 8) :=
  Spec.shake256 ((sk.drop 16).take 16 ++ addrnd ++ msg) 16

/-- The digest `h_msg` returns. -/
abbrev digB (p : Spec.Params) (msg sk addrnd : List (BitVec 8)) : List (BitVec 8) :=
  Sponge.finishRef
    (HMsg16.result (rB msg sk addrnd) ((sk.drop 32).take 16) ((sk.drop 48).take 16) msg).1
    (HMsg16.result (rB msg sk addrnd) ((sk.drop 32).take 16) ((sk.drop 48).take 16) msg).2 p.m

/-- The FORS indices: `base_2b` of the message digest. -/
abbrev dsB (p : Spec.Params) (msg sk addrnd : List (BitVec 8)) : List Nat :=
  Fpk16.digits ((digB p msg sk addrnd).take p.mdBytes) p.a p.k

/-- The tree and leaf indices. -/
abbrev tB (p : Spec.Params) (msg sk addrnd : List (BitVec 8)) : Nat :=
  Vfy16.treeB p (digB p msg sk addrnd)

abbrev lB (p : Spec.Params) (msg sk addrnd : List (BitVec 8)) : Nat :=
  Vfy16.leafB p (digB p msg sk addrnd)

/-- The FORS signature. -/
abbrev sigFB (p : Spec.Params) (msg sk addrnd : List (BitVec 8)) : List (BitVec 8) :=
  forsSigL ((sk.drop 32).take 16) (sk.take 16) 0#32 (BitVec.ofNat 64 (tB p msg sk addrnd))
    (BitVec.ofNat 32 (lB p msg sk addrnd)) p.a (dsB p msg sk addrnd) p.k

/-- The FORS public key `fors_pk_from_sig` returns. -/
abbrev pkFB (p : Spec.Params) (msg sk addrnd : List (BitVec 8)) : List (BitVec 8) :=
  Sponge.finishRef
    (Fpk16.rootsSt ((sk.drop 32).take 16) 0#32 (BitVec.ofNat 64 (tB p msg sk addrnd)) 3#32
      (BitVec.ofNat 32 (lB p msg sk addrnd)) (sigFB p msg sk addrnd) (dsB p msg sk addrnd) p.a p.k).1
    (Fpk16.rootsSt ((sk.drop 32).take 16) 0#32 (BitVec.ofNat 64 (tB p msg sk addrnd)) 3#32
      (BitVec.ofNat 32 (lB p msg sk addrnd)) (sigFB p msg sk addrnd) (dsB p msg sk addrnd) p.a p.k).2 16

/-- The hypertree signature. -/
abbrev sigHB (p : Spec.Params) (msg sk addrnd : List (BitVec 8)) : List (BitVec 8) :=
  ((List.range p.d).foldl (htStepS ((sk.drop 32).take 16) (sk.take 16) p.hp)
    ([], pkFB p msg sk addrnd, tB p msg sk addrnd, lB p msg sk addrnd)).1

/-- The signature the binary assembles. -/
abbrev signB (p : Spec.Params) (msg sk addrnd : List (BitVec 8)) : List (BitVec 8) :=
  rB msg sk addrnd ++ sigFB p msg sk addrnd ++ sigHB p msg sk addrnd

/-- The signature the binary assembles is FIPS 205's. -/
theorem sign16_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16)
    (hl : p.lgw = 4) (hv : p.Valid) (msg sk addrnd : List (BitVec 8)) :
    Spec.slhSignInternal p msg sk addrnd = signB p msg sk addrnd := by
  have hhp := hv.hp_le
  have htr := hv.tree_le
  generalize hD : digB p msg sk addrnd = D
  have hb0 : Spec.block p sk 0 = sk.take 16 := by simp [Spec.block, hn]
  have hb1 : Spec.block p sk 1 = (sk.drop 16).take 16 := by simp [Spec.block, hn]
  have hb2 : Spec.block p sk 2 = (sk.drop 32).take 16 := by simp [Spec.block, hn]
  have hb3 : Spec.block p sk 3 = (sk.drop 48).take 16 := by simp [Spec.block, hn]
  have hr : Spec.PRFmsg p ((sk.drop 16).take 16) addrnd msg = rB msg sk addrnd := by
    simp [Spec.PRFmsg, hf, hn, rB]
  have hdg : Spec.Hmsg p (rB msg sk addrnd) ((sk.drop 32).take 16) ((sk.drop 48).take 16) msg = D := by
    rw [← hD]; exact (HMsg16.hMsg16_eq_spec p hf _ _ _ _).symm
  have hT : Spec.digestTree p D = Vfy16.treeB p D := by
    simp only [Spec.digestTree, Vfy16.treeB, Vfy16.hdiv p hv]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 htr)]
  have hL : Spec.digestLeaf p D = Vfy16.leafB p D := by
    simp only [Spec.digestLeaf, Vfy16.leafB, Vfy16.hdiv p hv]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : p.hp ≤ 64))]
  have hTlt : Vfy16.treeB p D < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) htr)
  have hLh : Vfy16.leafB p D < 2 ^ p.hp := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hLlt : Vfy16.leafB p D < 2 ^ 32 :=
    Nat.lt_of_lt_of_le hLh (Nat.pow_le_pow_right (by decide) (by omega))
  have hka : p.k * 2 ^ p.a ≤ 2 ^ 32 := by
    have h1 : p.k ≤ 35 := hv.k_le
    have h2 : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hv.a_le
    calc p.k * 2 ^ p.a ≤ 35 * 2 ^ 14 := Nat.mul_le_mul h1 h2
      _ ≤ 2 ^ 32 := by decide
  have hadrs : ({ { Spec.Adrs.zero with tree := Vfy16.treeB p D }.setTypeAndClear Spec.FORS_TREE with
      keypair := Vfy16.leafB p D } : Spec.Adrs) =
      ⟨(0#32 : BitVec 32).toNat, (BitVec.ofNat 64 (Vfy16.treeB p D)).toNat, Spec.FORS_TREE,
        (BitVec.ofNat 32 (Vfy16.leafB p D)).toNat, 0, 0⟩ := by
    simp [Spec.Adrs.setTypeAndClear, Spec.Adrs.zero, Nat.mod_eq_of_lt hTlt, Nat.mod_eq_of_lt hLlt]
  -- the FORS signature
  have hds : Spec.base2b (D.take p.mdBytes) p.a p.k = Fpk16.digits (D.take p.mdBytes) p.a p.k := rfl
  have hF := forsSigL_spec p hf hn ((sk.drop 32).take 16) (sk.take 16) (D.take p.mdBytes) 0#32
    (BitVec.ofNat 64 (Vfy16.treeB p D)) (BitVec.ofNat 32 (Vfy16.leafB p D))
    (Fpk16.digits (D.take p.mdBytes) p.a p.k) hds (Fpk16.b2bGo_length _ _ _ _ _ _)
    (fun x hx => Fpk16.b2bGo_lt _ _ _ _ _ _ x hx) hka
  -- the FORS public key
  have hP := Fpk16.fpk16_eq_spec p hf hn ((sk.drop 32).take 16)
    (forsSigL ((sk.drop 32).take 16) (sk.take 16) 0#32 (BitVec.ofNat 64 (Vfy16.treeB p D))
      (BitVec.ofNat 32 (Vfy16.leafB p D)) p.a (Fpk16.digits (D.take p.mdBytes) p.a p.k) p.k)
    (D.take p.mdBytes) 0#32 (BitVec.ofNat 64 (Vfy16.treeB p D)) 3#32
    (BitVec.ofNat 32 (Vfy16.leafB p D))
    ⟨(0#32 : BitVec 32).toNat, (BitVec.ofNat 64 (Vfy16.treeB p D)).toNat, Spec.FORS_TREE,
      (BitVec.ofNat 32 (Vfy16.leafB p D)).toNat, 0, 0⟩
    rfl rfl rfl rfl p.a p.k (by have := hv.a_le; omega) rfl rfl hka
  -- the hypertree signature
  have hH := htS_eq_spec p hf hn hl p.hp rfl (by omega) (by have := hv.d_le; omega)
    ((sk.drop 32).take 16) (sk.take 16)
    (Sponge.finishRef
      (Fpk16.rootsSt ((sk.drop 32).take 16) 0#32 (BitVec.ofNat 64 (Vfy16.treeB p D)) 3#32
        (BitVec.ofNat 32 (Vfy16.leafB p D))
        (forsSigL ((sk.drop 32).take 16) (sk.take 16) 0#32 (BitVec.ofNat 64 (Vfy16.treeB p D))
          (BitVec.ofNat 32 (Vfy16.leafB p D)) p.a (Fpk16.digits (D.take p.mdBytes) p.a p.k) p.k)
        (Fpk16.digits (D.take p.mdBytes) p.a p.k) p.a p.k).1
      (Fpk16.rootsSt ((sk.drop 32).take 16) 0#32 (BitVec.ofNat 64 (Vfy16.treeB p D)) 3#32
        (BitVec.ofNat 32 (Vfy16.leafB p D))
        (forsSigL ((sk.drop 32).take 16) (sk.take 16) 0#32 (BitVec.ofNat 64 (Vfy16.treeB p D))
          (BitVec.ofNat 32 (Vfy16.leafB p D)) p.a (Fpk16.digits (D.take p.mdBytes) p.a p.k) p.k)
        (Fpk16.digits (D.take p.mdBytes) p.a p.k) p.a p.k).2 16)
    (Xpk16.finishRef_length _ _ _) (Vfy16.treeB p D) (Vfy16.leafB p D) hTlt hLh
  simp only [signB, rB, sigFB, sigHB, pkFB, dsB, tB, lB, hD]
  simp only [Spec.slhSignInternal, hb0, hb1, hb2, hb3, hr, hdg, hT, hL, hadrs]
  rw [← hF, ← hP, ← hH]

end Harness.Shake.Sig16
