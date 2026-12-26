/-
Pure-math and separation-logic helpers shared by 16-byte authentication-path climbs
(`xmss_pk_from_sig::<16>` and `fors_pk_from_sig::<16>`).
-/
import Harness.Shake.Adrs
import Harness.Sponge.Finish
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Adrs

namespace Harness.Shake.Climb16

arm64_proof_prelude

theorem lsr1_32 (ti : Nat) (h : ti < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 ti)) >>> 1) =
      BitVec.ofNat 32 (ti / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem lsr1_64 (ti : Nat) (h : ti < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 ti)) >>> 1)) =
      BitVec.ofNat 64 (ti / 2) := by
  rw [lsr1_32 ti h]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem lsb0 (ti : Nat) : (BitVec.ofNat 64 ti).getLsbD 0 = decide (ti % 2 = 1) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_zero]; simp

theorem trunc_ofNat (x : Nat) (h : x < 2 ^ 32) :
    BitVec.truncate 32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem len16 (l : List (BitVec 8)) (h : l.length = 16) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8,
      l = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] := by
  match l, h with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15], _ =>
    exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, rfl⟩

theorem split16 (p : BitVec 64) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8) :
    (p ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) =
      (p ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7]) ∗
        ((p + 8#64) ↦ₛ [c8, c9, c10, c11, c12, c13, c14, c15]) := by
  rw [show [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] =
    [c0, c1, c2, c3, c4, c5, c6, c7] ++ [c8, c9, c10, c11, c12, c13, c14, c15] from rfl,
    pointsToBytes_append]; rfl

private theorem byte0 (y : BitVec 64) : y.setWidth 8 = y.extractLsb' 0 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi]

private theorem shift_ext (y : BitVec 64) (n : Nat) : (y >>> n).extractLsb' 0 8 = y.extractLsb' n 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb', hi, Nat.add_comm]

/-- The first 16 bytes of `finishRef L k` equal `unpack64 c0 ++ unpack64 c1`. -/
theorem fin16_bytes (L : Sponge.Lanes) (k : Nat) (c0 c1 : BitVec 64) (t : List (BitVec 64))
    (hlt : Ref.keccakF (Sponge.pad L k) = c0 :: c1 :: t) :
    Sponge.finishRef L k 16 = unpack64 c0 ++ unpack64 c1 := by
  unfold Sponge.finishRef; rw [hlt]
  simp [Sponge.sqz, Sponge.byteAt, unpack64, byte0, shift_ext]

/-- One climb step: hash `node` and `auth` in the order the parity of `ti` selects. -/
def up (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (j ti : Nat) (node auth : List (BitVec 8)) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))).bytes ++
    (if ti % 2 = 1 then auth ++ node else node ++ auth)) 16

theorem up_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (j ti : Nat) (node auth : List (BitVec 8)) :
    (up seed layer tree typ kp j ti node auth).length = 16 := by
  simp [up, Spec.shake256_length]

def climbF (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (base : Nat) (acc : List (BitVec 8) × Nat) (j : Nat) :
    List (BitVec 8) × Nat :=
  (up seed layer tree typ kp j acc.2 acc.1 (ProofLib.ByteSlice.slice sig (base + 16 * j) 16), acc.2 / 2)

theorem climbF_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp : BitVec 32) (sig : List (BitVec 8)) (base j m : Nat) (node : List (BitVec 8))
    (hnode : node.length = 16) (ti : Nat) :
    ((List.range' j m).foldl (climbF seed layer tree typ kp sig base) (node, ti)).1.length = 16 := by
  induction m generalizing j node ti with
  | zero => exact hnode
  | succ m ih =>
    rw [List.range'_succ, List.foldl_cons]
    exact ih (j + 1) _ (up_length _ _ _ _ _ _ _ _ _) _

abbrev climbR (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (base j m : Nat) (node : List (BitVec 8)) (ti : Nat) :
    List (BitVec 8) × Nat :=
  (List.range' j m).foldl (climbF seed layer tree typ kp sig base) (node, ti)

theorem climbR_succ (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (base j m : Nat) (node : List (BitVec 8)) (ti : Nat) :
    climbR seed layer tree typ kp sig base j (m + 1) node ti =
      climbR seed layer tree typ kp sig base (j + 1) m
        (up seed layer tree typ kp j ti node (ProofLib.ByteSlice.slice sig (base + 16 * j) 16))
        (ti / 2) := by
  simp only [climbR, List.range'_succ, List.foldl_cons, climbF]

theorem adrs_eq (adrs : Spec.Adrs) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = typ.toNat) (hkp : adrs.keypair = kp.toNat) (u v : Nat)
    (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) :
    toSpec layer tree typ kp (BitVec.ofNat 32 u) (BitVec.ofNat 32 v) =
      { adrs with word2 := u, word3 := v } := by
  obtain ⟨l, t, ty, k, w2, w3⟩ := adrs
  simp only at hla htr hty hkp
  simp [toSpec, hla, htr, hty, hkp, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv]

theorem ti_par (i d a jj : Nat) (hj : jj < a) :
    ((i * 2 ^ a + d) / 2 ^ jj) % 2 = (d / 2 ^ jj) % 2 := by
  have hp : 2 ^ a = 2 * 2 ^ (a - jj - 1) * 2 ^ jj := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  rw [hp, show i * (2 * 2 ^ (a - jj - 1) * 2 ^ jj) + d = d + (2 * (i * 2 ^ (a - jj - 1))) * 2 ^ jj
      from by simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm],
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos jj), Nat.add_mul_mod_self_left]

theorem block_auth (p : Spec.Params) (hn : p.n = 16) (sig : List (BitVec 8)) (x a jj : Nat)
    (hj : jj < a) :
    Spec.block p ((sig.drop ((x + 1) * 16)).take (a * 16)) jj =
      ProofLib.ByteSlice.slice sig (16 * x + 16 + 16 * jj) 16 := by
  simp only [Spec.block, ProofLib.ByteSlice.slice, hn, List.drop_take, List.take_take,
    List.drop_drop]
  congr 2 <;> omega

theorem climb_fold (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (x a T : Nat)
    (g : List (BitVec 8) × Nat → Nat → List (BitVec 8) × Nat)
    (hg : ∀ jj nd, jj < a → g (nd, T / 2 ^ jj) jj =
      climbF seed layer tree typ kp sig (16 * x + 16) (nd, T / 2 ^ jj) jj) :
    ∀ rem jj nd, jj + rem = a →
      (List.range' jj rem).foldl (climbF seed layer tree typ kp sig (16 * x + 16)) (nd, T / 2 ^ jj) =
        (List.range' jj rem).foldl g (nd, T / 2 ^ jj) := by
  intro rem
  induction rem with
  | zero => intros; rfl
  | succ r ih =>
    intro jj nd hjr
    have hc : climbF seed layer tree typ kp sig (16 * x + 16) (nd, T / 2 ^ jj) jj =
        ((climbF seed layer tree typ kp sig (16 * x + 16) (nd, T / 2 ^ jj) jj).1, T / 2 ^ (jj + 1)) := by
      simp only [climbF, Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [List.range'_succ, List.foldl_cons, List.foldl_cons, hg jj nd (by omega), hc]
    exact ih (jj + 1) _ (by omega)

theorem climb_eq (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16)
    (seed sig node : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = typ.toNat) (hkp : adrs.keypair = kp.toNat)
    (i d a x : Nat) (ha : a < 32) (hT : i * 2 ^ a + d < 2 ^ 32) :
    (climbR seed layer tree typ kp sig (16 * x + 16) 0 a node (i * 2 ^ a + d)).1 =
      Spec.climb p node d (i * 2 ^ a + d) ((sig.drop ((x + 1) * 16)).take (a * 16)) a seed adrs := by
  unfold Spec.climb
  simp only [climbR]
  rw [List.range_eq_range', show (node, i * 2 ^ a + d) = (node, (i * 2 ^ a + d) / 2 ^ 0) from by simp]
  refine congrArg Prod.fst (climb_fold seed layer tree typ kp sig x a (i * 2 ^ a + d) _
    (fun jj nd hj => ?_) a 0 node (by omega))
  have hpar := ti_par i d a jj hj
  have hlt : (i * 2 ^ a + d) / 2 ^ jj / 2 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)) hT
  simp only [climbF, up, Spec.H, hf, hn]
  by_cases h0 : d / 2 ^ jj % 2 = 0
  · have hev : ¬ (i * 2 ^ a + d) / 2 ^ jj % 2 = 1 := by
      generalize (i * 2 ^ a + d) / 2 ^ jj = t at hpar ⊢
      generalize d / 2 ^ jj = u at hpar h0
      omega
    rw [if_pos h0, if_neg hev, adrs_eq adrs layer tree typ kp hla htr hty hkp (jj + 1) _
      (by omega) hlt, block_auth p hn sig x a jj hj]
  · have hodd : ((i * 2 ^ a + d) / 2 ^ jj - 1) / 2 = (i * 2 ^ a + d) / 2 ^ jj / 2 := by
      generalize (i * 2 ^ a + d) / 2 ^ jj = t at hpar ⊢
      generalize d / 2 ^ jj = u at hpar h0
      omega
    have hodd1 : (i * 2 ^ a + d) / 2 ^ jj % 2 = 1 := by
      generalize (i * 2 ^ a + d) / 2 ^ jj = t at hpar ⊢
      generalize d / 2 ^ jj = u at hpar h0
      omega
    rw [if_neg h0, if_pos hodd1, hodd, adrs_eq adrs layer tree typ kp hla htr hty hkp (jj + 1) _
      (by omega) hlt, block_auth p hn sig x a jj hj]

end Harness.Shake.Climb16
