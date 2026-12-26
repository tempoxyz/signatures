/-
`slh_verify_internal` against FIPS 205 Algorithm 20 for any `n`: address-free. Given the three
callee models' equations with `Spec.Hmsg`, `Spec.forsPkFromSig` and `Spec.htVerify`, the verdict
is the final node compared with `PK.root`. The per-`n` files only supply those three equations.
-/
import Harness.Shake.Vfy16Spec
open Arm64 ProofLib

namespace Harness.Shake.VfySpec

open Harness.Shake.Vfy16 (treeB leafB hdiv)

/-- `len = 2n + 3` for every valid parameter set (`lg_w = 4`, `n ∈ {16, 24, 32}`). -/
theorem len_eq (p : Spec.Params) (hv : p.Valid) : p.len = 2 * p.n + 3 := by
  have hl := hv.lgw_eq
  rcases hv.n_cases with hn | hn | hn <;>
    simp only [Spec.Params.len, Spec.Params.len1, Spec.Params.len2, Spec.Params.w, hn, hl] <;> decide

theorem xmss_eq (p : Spec.Params) (hv : p.Valid) :
    p.xmssSigBytes = (p.hp + (2 * p.n + 3)) * p.n := by
  simp only [Spec.Params.xmssSigBytes, len_eq p hv, Nat.add_comm p.hp]

/-- The signature size in the order the length check computes it. -/
theorem sig_eq (p : Spec.Params) (hv : p.Valid) :
    p.sigBytes = p.n + p.n * (p.k * (p.a + 1)) + p.d * ((p.hp + (2 * p.n + 3)) * p.n) := by
  simp only [Spec.Params.sigBytes, len_eq p hv, hv.h_eq]
  rw [Nat.add_comm 1 p.a]
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  omega

theorem fors_eq (p : Spec.Params) : p.forsSigBytes = p.n * (p.k * (p.a + 1)) := by
  unfold Spec.Params.forsSigBytes; rw [Nat.add_comm 1 p.a, Nat.mul_comm]

/-- The FORS address of Algorithm 20, line 11, from the binary's tree and leaf indices. -/
abbrev forsAdrs (t l : Nat) : Spec.Adrs :=
  { { Spec.Adrs.zero with tree := t }.setTypeAndClear Spec.FORS_TREE with keypair := l }

theorem forsAdrs_layer (t l : Nat) : (forsAdrs t l).layer = (0#32 : BitVec 32).toNat := rfl

theorem forsAdrs_tree (t l : Nat) (ht : t < 2 ^ 64) :
    (forsAdrs t l).tree = (BitVec.ofNat 64 t).toNat := by
  simp [Spec.Adrs.setTypeAndClear, Nat.mod_eq_of_lt ht]

theorem forsAdrs_typ (t l : Nat) : (forsAdrs t l).typ = (3#32 : BitVec 32).toNat := rfl

theorem forsAdrs_keypair (t l : Nat) (hl : l < 2 ^ 32) :
    (forsAdrs t l).keypair = (BitVec.ofNat 32 l).toNat := by
  simp [Spec.Adrs.setTypeAndClear, Nat.mod_eq_of_lt hl]

theorem treeB_lt (p : Spec.Params) (hv : p.Valid) (dg : List (BitVec 8)) : treeB p dg < 2 ^ 64 :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hv.tree_le)

theorem leafB_lt (p : Spec.Params) (hv : p.Valid) (dg : List (BitVec 8)) : leafB p dg < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
    (Nat.pow_le_pow_right (by decide) (by have := hv.hp_le; omega))

theorem ka_le (p : Spec.Params) (hv : p.Valid) : p.k * 2 ^ p.a ≤ 2 ^ 32 := by
  have h1 : p.k ≤ 35 := hv.k_le
  have h2 : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hv.a_le
  calc p.k * 2 ^ p.a ≤ 35 * 2 ^ 14 := Nat.mul_le_mul h1 h2
    _ ≤ 2 ^ 32 := by decide

/-- Algorithm 20 from the three callee equations: `dg` is `H_msg`'s digest, `fo` the FORS public
key for it, and `node` the hypertree's last node, compared with `PK.root`. -/
theorem vfy_eq_spec (p : Spec.Params) (hv : p.Valid) (msg sig pk : List (BitVec 8))
    (hsig : sig.length = p.sigBytes) (dg fo node : List (BitVec 8))
    (hdg : Spec.Hmsg p (sig.take p.n) (pk.take p.n) ((pk.drop p.n).take p.n) msg = dg)
    (hfo : Spec.forsPkFromSig p ((sig.drop p.n).take p.forsSigBytes) (dg.take p.mdBytes)
      (pk.take p.n) (forsAdrs (treeB p dg) (leafB p dg)) = fo)
    (hht : Spec.htVerify p fo (sig.drop (p.n + p.forsSigBytes)) (pk.take p.n) (treeB p dg)
      (leafB p dg) ((pk.drop p.n).take p.n) = (node == (pk.drop p.n).take p.n)) :
    Spec.slhVerifyInternal p msg sig pk = (node == (pk.drop p.n).take p.n) := by
  have htr := hv.tree_le
  have hhp := hv.hp_le
  have hT : Spec.digestTree p dg = treeB p dg := by
    simp only [Spec.digestTree, treeB, hdiv p hv]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 htr)]
  have hL : Spec.digestLeaf p dg = leafB p dg := by
    simp only [Spec.digestLeaf, leafB, hdiv p hv]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : p.hp ≤ 64))]
  have hb0 : Spec.block p pk 0 = pk.take p.n := by simp [Spec.block]
  have hb1 : Spec.block p pk 1 = (pk.drop p.n).take p.n := by simp [Spec.block]
  simp only [Spec.slhVerifyInternal, hsig, ne_eq, not_true_eq_false, ↓reduceIte, hb0, hb1, hdg, hT,
    hL]
  rw [hfo, hht]

end Harness.Shake.VfySpec
