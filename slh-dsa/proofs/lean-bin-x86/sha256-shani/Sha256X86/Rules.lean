/-
Lane-level rules for the instructions of the function: `PALIGNR`, `PBLENDW`, and the SHA-NI
instructions on lanes that hold words of the unrolled specification (Sha256X86.Values).
-/
import Sha256X86.Values

namespace Sha256X86
open Spec Spec.SHA256
open Janus.Arm64 Janus.Amd64 Janus.Amd64.ExecCrypto

/-! ## Shuffles -/

theorem elem_concat (a b i : Nat) (hb : b < 2 ^ 128) :
    elem (a * 2 ^ 128 + b) 32 i = if i < 4 then elem b 32 i else elem a 32 (i - 4) := by
  split
  · rename_i hi
    rw [← elem_mod_two_pow (k := 128) (by omega), Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  · rename_i hi
    have := elem_div_pow (a * 2 ^ 128 + b) 32 4 (i - 4)
    rw [show i - 4 + 4 = i by omega] at this
    rw [← this, show (2:Nat) ^ (32 * 4) = 2 ^ 128 by rfl, Nat.mul_comm,
      Nat.mul_add_div (by decide), Nat.div_eq_of_lt hb, Nat.add_zero]

theorem elem_palignr (a b imm j : Nat) (hb : b < 2 ^ 128) (h4 : imm % 4 = 0) (h16 : imm < 16)
    (hj : j < 4) :
    elem (ExecSSE.pimmOp .palignr a b imm) 32 j =
      if j + imm / 4 < 4 then elem b 32 (j + imm / 4) else elem a 32 (j + imm / 4 - 4) := by
  simp only [ExecSSE.pimmOp, show ¬ (imm ≥ 32) by omega, ite_false]
  rw [elem_mod_two_pow (by omega), show 8 * imm = 32 * (imm / 4) by omega, elem_div_pow,
    elem_concat _ _ _ hb]

theorem elem_pblendw240 (a b j : Nat) (hj : j < 4) :
    elem (ExecSSE.pimmOp .pblendw a b 240) 32 j = if j < 2 then elem a 32 j else elem b 32 j := by
  simp only [ExecSSE.pimmOp, ExecSSE.lanes]
  rw [show (32:Nat) = 2 * 16 by rfl, elem_two, elem_two, elem_two,
    elem_ofElems _ (by omega), elem_ofElems _ (by omega)]
  match j, hj with
  | 0, _ => simp [Nat.mod_eq_of_lt (elem_lt _ _ _)]
  | 1, _ => simp [Nat.mod_eq_of_lt (elem_lt _ _ _)]
  | 2, _ => simp [Nat.mod_eq_of_lt (elem_lt _ _ _)]
  | 3, _ => simp [Nat.mod_eq_of_lt (elem_lt _ _ _)]

/-! ## SHA-NI on specification words -/

/-- SHA256RNDS2 on the lanes the function keeps: dst = (e t, e t+1, a t, a t+1),
src = (e t+2, e t+3, a t+2, a t+3), XMM0 = (K t + W t, K t+1 + W t+1, ...) gives
(e t+4, e t+5, a t+4, a t+5). -/
theorem rnds2_spec (st : List Word) (blk : Bytes) (t a b k : Nat)
    (ha0 : elem a 32 0 = (eV st blk t).toNat) (ha1 : elem a 32 1 = (eV st blk (t + 1)).toNat)
    (ha2 : elem a 32 2 = (aV st blk t).toNat) (ha3 : elem a 32 3 = (aV st blk (t + 1)).toNat)
    (hb0 : elem b 32 0 = (eV st blk (t + 2)).toNat) (hb1 : elem b 32 1 = (eV st blk (t + 3)).toNat)
    (hb2 : elem b 32 2 = (aV st blk (t + 2)).toNat) (hb3 : elem b 32 3 = (aV st blk (t + 3)).toNat)
    (hk0 : elem k 32 0 = (K[t]! + (schedule blk)[t]!).toNat)
    (hk1 : elem k 32 1 = (K[t + 1]! + (schedule blk)[t + 1]!).toNat) :
    elem (sha256rnds2 a b k) 32 0 = (eV st blk (t + 4)).toNat ∧
    elem (sha256rnds2 a b k) 32 1 = (eV st blk (t + 5)).toNat ∧
    elem (sha256rnds2 a b k) 32 2 = (aV st blk (t + 4)).toNat ∧
    elem (sha256rnds2 a b k) 32 3 = (aV st blk (t + 5)).toNat := by
  have h0 : (elem b 32 3, elem b 32 2, elem a 32 3, elem a 32 2,
      elem b 32 1, elem b 32 0, elem a 32 1, elem a 32 0) = N8 (S (schedule blk) (init st) t) := by
    rw [seq_eq]; simp only [N8, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
  have h2 : sha256Round (sha256Round (N8 (S (schedule blk) (init st) t)) (elem k 32 0)) (elem k 32 1)
      = N8 (S (schedule blk) (init st) (t + 2)) := by
    rw [hk0, hk1, sha256Round_N8, ← S_succ, sha256Round_N8, ← S_succ]
  simp only [sha256rnds2]
  rw [h0, h2, seq_eq]
  simp only [N8]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [elem_ofElems _ (by decide)]
    simp only [show t + 2 + 3 = t + 5 by omega, show t + 2 + 2 = t + 4 by omega]
    exact Nat.mod_eq_of_lt (BitVec.isLt _)

/-- SHA256MSG1 on four consecutive schedule words and the next one. -/
theorem msg1_spec (blk : Bytes) (i a b j : Nat) (hj : j < 4)
    (ha : ∀ j, j < 4 → elem a 32 j = ((schedule blk)[i + j]!).toNat)
    (hb : elem b 32 0 = ((schedule blk)[i + 4]!).toNat) :
    elem (sha256msg1 a b) 32 j =
      ((schedule blk)[i + j]! + ssig0 (schedule blk)[i + j + 1]!).toNat := by
  simp only [sha256msg1]
  rw [elem_ofElems _ hj]
  have e : (if j = 3 then elem b 32 0 else elem a 32 (j + 1)) = ((schedule blk)[i + j + 1]!).toNat := by
    split
    · rename_i h; subst h; rw [hb]
    · rw [ha (j + 1) (by omega), Nat.add_assoc]
  rw [e, ha j hj, ssig0_eq, add32_eq]
  exact Nat.mod_eq_of_lt (BitVec.isLt _)

/-- The schedule recurrence, rearranged as the function computes it. -/
theorem sch_step (blk : Bytes) (n : Nat) (h1 : 16 ≤ n) (h2 : n < 64) :
    (schedule blk)[n - 16]! + ssig0 (schedule blk)[n - 15]! + (schedule blk)[n - 7]! +
      ssig1 (schedule blk)[n - 2]! = (schedule blk)[n]! := by
  rw [sch_rec blk h1 h2]; bv_omega

/-- SHA256MSG2 on the partial words W i+j + σ0(W i+j+1) + W i+j+9 and W i+14, W i+15. -/
theorem msg2_spec (blk : Bytes) (i a b : Nat) (hi : i + 19 < 64)
    (ha : ∀ j, j < 4 → elem a 32 j = ((schedule blk)[i + j]! + ssig0 (schedule blk)[i + j + 1]! +
      (schedule blk)[i + j + 9]!).toNat)
    (hb2 : elem b 32 2 = ((schedule blk)[i + 14]!).toNat)
    (hb3 : elem b 32 3 = ((schedule blk)[i + 15]!).toNat) :
    ∀ j, j < 4 → elem (sha256msg2 a b) 32 j = ((schedule blk)[i + 16 + j]!).toNat := by
  have w16 : add32 (elem a 32 0) (sigma1 (elem b 32 2)) = ((schedule blk)[i + 16]!).toNat := by
    rw [ha 0 (by decide), hb2, ssig1_eq, add32_eq, ← sch_step blk (i + 16) (by omega) (by omega)]
    simp only [show i + 16 - 16 = i + 0 by omega, show i + 16 - 15 = i + 0 + 1 by omega,
      show i + 16 - 7 = i + 0 + 9 by omega, show i + 16 - 2 = i + 14 by omega]
  have w17 : add32 (elem a 32 1) (sigma1 (elem b 32 3)) = ((schedule blk)[i + 17]!).toNat := by
    rw [ha 1 (by decide), hb3, ssig1_eq, add32_eq, ← sch_step blk (i + 17) (by omega) (by omega)]
    simp only [show i + 17 - 16 = i + 1 by omega, show i + 17 - 15 = i + 1 + 1 by omega,
      show i + 17 - 7 = i + 1 + 9 by omega, show i + 17 - 2 = i + 15 by omega]
  have w18 : add32 (elem a 32 2) (sigma1 ((schedule blk)[i + 16]!).toNat) =
      ((schedule blk)[i + 18]!).toNat := by
    rw [ha 2 (by decide), ssig1_eq, add32_eq, ← sch_step blk (i + 18) (by omega) (by omega)]
    simp only [show i + 18 - 16 = i + 2 by omega, show i + 18 - 15 = i + 2 + 1 by omega,
      show i + 18 - 7 = i + 2 + 9 by omega, show i + 18 - 2 = i + 16 by omega]
  have w19 : add32 (elem a 32 3) (sigma1 ((schedule blk)[i + 17]!).toNat) =
      ((schedule blk)[i + 19]!).toNat := by
    rw [ha 3 (by decide), ssig1_eq, add32_eq, ← sch_step blk (i + 19) (by omega) (by omega)]
    simp only [show i + 19 - 16 = i + 3 by omega, show i + 19 - 15 = i + 3 + 1 by omega,
      show i + 19 - 7 = i + 3 + 9 by omega, show i + 19 - 2 = i + 17 by omega]
  intro j hj
  simp only [sha256msg2]
  rw [w16, w17, w18, w19, elem_ofElems _ hj]
  match j, hj with
  | 0, _ => simp; exact BitVec.isLt _
  | 1, _ => simp [Nat.add_assoc]; exact BitVec.isLt _
  | 2, _ => simp [Nat.add_assoc]; exact BitVec.isLt _
  | 3, _ => simp [Nat.add_assoc]; exact BitVec.isLt _

end Sha256X86
