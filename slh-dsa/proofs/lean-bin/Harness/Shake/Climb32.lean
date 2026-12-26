/-
Pure-math and separation-logic helpers shared by 32-byte authentication-path climbs
(`xmss_pk_from_sig::<32>`).
-/
import Harness.Shake.Climb16
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Adrs

namespace Harness.Shake.Climb32

arm64_proof_prelude

theorem len32 (l : List (BitVec 8)) (h : l.length = 32) :
    ∃ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 : BitVec 8,
      l = [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31] := by
  match l, h with
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31], _ =>
    exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, rfl⟩

theorem split32 (p : BitVec 64) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 c31 : BitVec 8) :
    (p ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31]) =
      (p ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7]) ∗ ((p + 8#64) ↦ₛ [c8, c9, c10, c11, c12, c13, c14, c15]) ∗
        ((p + 16#64) ↦ₛ [c16, c17, c18, c19, c20, c21, c22, c23]) ∗ ((p + 24#64) ↦ₛ [c24, c25, c26, c27, c28, c29, c30, c31]) := by
  rw [show [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31] = [c0, c1, c2, c3, c4, c5, c6, c7] ++ ([c8, c9, c10, c11, c12, c13, c14, c15] ++
      ([c16, c17, c18, c19, c20, c21, c22, c23] ++ [c24, c25, c26, c27, c28, c29, c30, c31])) from rfl,
    pointsToBytes_append, pointsToBytes_append, pointsToBytes_append]
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd]

/-- A byte of an `orr`/`lsl` assembly equals its source, bit by bit. -/
macro "gather_byte32" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  iterate 8 (
    rcases j with _ | j
    · simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        BitVec.getLsbD_setWidth])
  omega))

set_option maxHeartbeats 8000000 in
theorem gather_lo (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 8) :
    unpack64 (BitVec.zeroExtend 64 c2 <<< 16 ||| BitVec.zeroExtend 64 c3 <<< 24 |||
        (BitVec.zeroExtend 64 c0 ||| BitVec.zeroExtend 64 c1 <<< 8) |||
      BitVec.setWidth 64
          (BitVec.setWidth 32 (BitVec.zeroExtend 64 c6 <<< 16) ||| BitVec.zeroExtend 32 c7 <<< 24 |||
            (BitVec.zeroExtend 32 c4 ||| BitVec.zeroExtend 32 c5 <<< 8)) <<< 32) = [c0, c1, c2, c3, c4, c5, c6, c7] := by
  simp only [unpack64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> gather_byte32

set_option maxHeartbeats 8000000 in
theorem gather_hi (c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8) :
    unpack64 (BitVec.zeroExtend 64 c10 <<< 16 ||| BitVec.zeroExtend 64 c11 <<< 24 |||
        (BitVec.zeroExtend 64 c8 ||| BitVec.zeroExtend 64 c9 <<< 8) |||
      BitVec.setWidth 64
          (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.zeroExtend 64 c14)) <<< 16) |||
              BitVec.setWidth 32 (BitVec.zeroExtend 64 c15) <<< 24 |||
            (BitVec.setWidth 32 (BitVec.zeroExtend 64 c12) |||
              BitVec.setWidth 32 (BitVec.zeroExtend 64 c13) <<< 8)) <<< 32) = [c8, c9, c10, c11, c12, c13, c14, c15] := by
  simp only [unpack64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> gather_byte32

/-- The node one climb level up, 32 bytes. -/
def up (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (j ti : Nat) (node auth : List (BitVec 8)) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree typ kp (BitVec.ofNat 32 (j + 1))
    (BitVec.ofNat 32 (ti / 2))).bytes ++ (if ti % 2 = 1 then auth ++ node else node ++ auth)) 32

theorem up_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (j ti : Nat) (node auth : List (BitVec 8)) : (up seed layer tree typ kp j ti node auth).length = 32 := by
  simp [up, Spec.shake256_length]

/-- One climb level at height `jj`, the path block read from `sig` at `base + 32·jj`. -/
def climbF (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (base : Nat) (st : List (BitVec 8) × Nat) (jj : Nat) :
    List (BitVec 8) × Nat :=
  (up seed layer tree typ kp jj st.2 st.1 (ProofLib.ByteSlice.slice sig (base + 32 * jj) 32), st.2 / 2)

theorem climbF_length (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp : BitVec 32) (sig : List (BitVec 8)) (base : Nat) (st : List (BitVec 8) × Nat)
    (l : List Nat) (h : st.1.length = 32) :
    (l.foldl (climbF seed layer tree typ kp sig base) st).1.length = 32 := by
  induction l generalizing st with
  | nil => exact h
  | cons x l ih => exact ih _ (by simp [climbF, up, Spec.shake256_length])

/-- The climb result after the levels `j .. j + rem - 1`. -/
abbrev climbR (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (base j rem : Nat) (node : List (BitVec 8)) (ti : Nat) :
    List (BitVec 8) × Nat :=
  (List.range' j rem).foldl (climbF seed layer tree typ kp sig base) (node, ti)

theorem climbR_succ (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (base j r : Nat) (node : List (BitVec 8)) (ti : Nat) :
    climbR seed layer tree typ kp sig base j (r + 1) node ti =
      climbR seed layer tree typ kp sig base (j + 1) r
        (up seed layer tree typ kp j ti node (ProofLib.ByteSlice.slice sig (base + 32 * j) 32)) (ti / 2) := by
  simp only [climbR]; rw [List.range'_succ]; rfl

theorem block_auth (p : Spec.Params) (hn : p.n = 32) (sig : List (BitVec 8)) (x a jj : Nat)
    (hj : jj < a) :
    Spec.block p ((sig.drop ((x + 1) * 32)).take (a * 32)) jj =
      ProofLib.ByteSlice.slice sig (32 * x + 32 + 32 * jj) 32 := by
  simp only [Spec.block, ProofLib.ByteSlice.slice, hn, List.drop_take, List.take_take,
    List.drop_drop]
  congr 2 <;> omega

/-- The climb as a fold whose state stays `(node, T / 2^j)`: any step that agrees with the code's
on such states gives the same fold. -/
theorem climb_fold (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (x a T : Nat)
    (g : List (BitVec 8) × Nat → Nat → List (BitVec 8) × Nat)
    (hg : ∀ jj nd, jj < a → g (nd, T / 2 ^ jj) jj =
      climbF seed layer tree typ kp sig (32 * x + 32) (nd, T / 2 ^ jj) jj) :
    ∀ rem jj nd, jj + rem = a →
      (List.range' jj rem).foldl (climbF seed layer tree typ kp sig (32 * x + 32)) (nd, T / 2 ^ jj) =
        (List.range' jj rem).foldl g (nd, T / 2 ^ jj) := by
  intro rem
  induction rem with
  | zero => intros; rfl
  | succ r ih =>
    intro jj nd hjr
    have hc : climbF seed layer tree typ kp sig (32 * x + 32) (nd, T / 2 ^ jj) jj =
        ((climbF seed layer tree typ kp sig (32 * x + 32) (nd, T / 2 ^ jj) jj).1, T / 2 ^ (jj + 1)) := by
      simp only [climbF, Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [List.range'_succ, List.foldl_cons, List.foldl_cons, hg jj nd (by omega), hc]
    exact ih (jj + 1) _ (by omega)

theorem climb_eq (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 32)
    (seed sig node : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = typ.toNat) (hkp : adrs.keypair = kp.toNat)
    (i d a x : Nat) (ha : a < 32) (hT : i * 2 ^ a + d < 2 ^ 32) :
    (climbR seed layer tree typ kp sig (32 * x + 32) 0 a node (i * 2 ^ a + d)).1 =
      Spec.climb p node d (i * 2 ^ a + d) ((sig.drop ((x + 1) * 32)).take (a * 32)) a seed adrs := by
  unfold Spec.climb
  simp only [climbR]
  rw [List.range_eq_range', show (node, i * 2 ^ a + d) = (node, (i * 2 ^ a + d) / 2 ^ 0) from by simp]
  refine congrArg Prod.fst (climb_fold seed layer tree typ kp sig x a (i * 2 ^ a + d) _
    (fun jj nd hj => ?_) a 0 node (by omega))
  have hpar := Climb16.ti_par i d a jj hj
  have hlt : (i * 2 ^ a + d) / 2 ^ jj / 2 < 2 ^ 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)) hT
  simp only [climbF, up, Spec.H, hf, hn]
  by_cases h0 : d / 2 ^ jj % 2 = 0
  · have hev : ¬ (i * 2 ^ a + d) / 2 ^ jj % 2 = 1 := by
      generalize (i * 2 ^ a + d) / 2 ^ jj = t at hpar ⊢
      generalize d / 2 ^ jj = u at hpar h0
      omega
    rw [if_pos h0, if_neg hev, Climb16.adrs_eq adrs layer tree typ kp hla htr hty hkp (jj + 1) _
      (by omega) hlt, block_auth p hn sig x a jj hj]
  · have hodd : ((i * 2 ^ a + d) / 2 ^ jj - 1) / 2 = (i * 2 ^ a + d) / 2 ^ jj / 2 := by
      generalize (i * 2 ^ a + d) / 2 ^ jj = t at hpar ⊢
      generalize d / 2 ^ jj = u at hpar h0
      omega
    have hodd1 : (i * 2 ^ a + d) / 2 ^ jj % 2 = 1 := by
      generalize (i * 2 ^ a + d) / 2 ^ jj = t at hpar ⊢
      generalize d / 2 ^ jj = u at hpar h0
      omega
    rw [if_neg h0, if_pos hodd1, hodd, Climb16.adrs_eq adrs layer tree typ kp hla htr hty hkp (jj + 1) _
      (by omega) hlt, block_auth p hn sig x a jj hj]

end Harness.Shake.Climb32
