/-
Lane-level facts about Janus' vector arithmetic: 64-bit lanes (elem x 64 j) of the values the
AVX-512 / AVX operations used by absorb compute. Pure natural-number lemmas.
-/
import KeccakAvx.Machine
import Janus.Arm64.MemoryLemmas

namespace KeccakAvx
open Janus.Amd64
open Janus.Arm64 (elem ofElems)

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem testBit_elem (x e j i : Nat) :
    (elem x e j).testBit i = (decide (i < e) && x.testBit (e * j + i)) := by
  unfold elem
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm i]

theorem ofElems_lt' (e n : Nat) (f : Nat → Nat) : ofElems e n f < 2 ^ (e * n) := by
  induction n with
  | zero => simp [ofElems]
  | succ n ih =>
    simp only [ofElems]
    have h1 : f n % 2 ^ e < 2 ^ e := Nat.mod_lt _ (Nat.two_pow_pos e)
    have h2 : 2 ^ (e * (n + 1)) = 2 ^ (e * n) * 2 ^ e := by rw [Nat.mul_succ, Nat.pow_add]
    rw [h2]
    have : 2 ^ (e * n) * (f n % 2 ^ e) + 2 ^ (e * n) ≤ 2 ^ (e * n) * 2 ^ e := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
    omega

theorem testBit_ofElems (e : Nat) (he : 0 < e) (f : Nat → Nat) :
    ∀ n i, (ofElems e n f).testBit i = (decide (i < e * n) && (f (i / e)).testBit (i % e)) := by
  intro n
  induction n with
  | zero => intro i; simp [ofElems]
  | succ n ih =>
    intro i
    simp only [ofElems]
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (ofElems_lt' e n f)]
    split
    · rename_i h
      rw [ih]
      have : i < e * (n + 1) := by rw [Nat.mul_succ]; omega
      simp [h, this]
    · rename_i h
      rw [Nat.testBit_mod_two_pow]
      have hq : i / e = n ∨ e * (n + 1) ≤ i := by
        by_cases h2 : i < e * (n + 1)
        · left
          apply Nat.le_antisymm
          · have := (Nat.div_lt_iff_lt_mul he).2 (by rw [Nat.mul_comm]; exact h2)
            omega
          · exact (Nat.le_div_iff_mul_le he).2 (by rw [Nat.mul_comm]; omega)
        · right; omega
      rcases hq with hq | hq
      · have h3 : i % e = i - e * n := by
          have := Nat.div_add_mod i e
          rw [hq] at this; omega
        have h4 := Nat.mod_lt i he
        have h1 : i - e * n < e := by omega
        have h2 : i < e * (n + 1) := by rw [Nat.mul_succ]; omega
        simp [h1, h2, hq, h3]
      · have h1 : ¬ (i - e * n < e) := by rw [Nat.mul_succ] at hq; omega
        have h2 : ¬ (i < e * (n + 1)) := by omega
        simp [h1, h2]

theorem elem_lt (x e j : Nat) : elem x e j < 2 ^ e := Nat.mod_lt _ (Nat.two_pow_pos e)

/-- Lanes of a value truncated to a multiple of 64 bits. -/
theorem elem64_mod (v m j : Nat) :
    elem (v % 2 ^ (64 * m)) 64 j = if j < m then elem v 64 j else 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_elem, Nat.testBit_mod_two_pow]
  split
  · rename_i h
    rw [testBit_elem]
    by_cases hi : i < 64
    · have : 64 * j + i < 64 * m := by
        have : j + 1 ≤ m := h
        rw [Nat.mul_comm 64 m]
        omega
      simp [hi, this]
    · simp [hi]
  · rename_i h
    have : ¬ (64 * j + i < 64 * m) := by
      have : m ≤ j := by omega
      have : 64 * m ≤ 64 * j := Nat.mul_le_mul_left 64 this
      omega
    simp [this]

theorem elem_ofElems' (e : Nat) (he : 0 < e) (n : Nat) (f : Nat → Nat) {j : Nat} (hj : j < n) :
    elem (ofElems e n f) e j = f j % 2 ^ e := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_elem, Nat.testBit_mod_two_pow, testBit_ofElems e he]
  by_cases hi : i < e
  · have h1 : e * j + i < e * n := by
      have : e * (j + 1) ≤ e * n := Nat.mul_le_mul_left e hj
      rw [Nat.mul_succ] at this; omega
    have h2 : (e * j + i) / e = j := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ he, Nat.div_eq_of_lt hi]; simp
    have h3 : (e * j + i) % e = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
    simp [hi, h1, h2, h3]
  · simp [hi]

theorem elem64_ofElems64 (f : Nat → Nat) {j : Nat} (hj : j < 8) :
    elem (ofElems 64 8 f) 64 j = f j % 2 ^ 64 := elem_ofElems' 64 (by decide) 8 f hj

theorem elem64_of128 (x q r : Nat) (hr : r < 2) : elem (elem x 128 q) 64 r = elem x 64 (2 * q + r) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_elem, testBit_elem, testBit_elem]
  by_cases hi : i < 64
  · have : 64 * r + i < 128 := by omega
    have e : 128 * q + (64 * r + i) = 64 * (2 * q + r) + i := by rw [Nat.mul_add, ← Nat.mul_assoc]; omega
    simp [hi, this, e]
  · simp [hi]

/-- The 64-bit lanes of a vector built from 128-bit elements. -/
theorem elem64_ofElems128 (n : Nat) (f : Nat → Nat) {j : Nat} (hj : j < 2 * n) :
    elem (ofElems 128 n f) 64 j = elem (f (j / 2)) 64 (j % 2) := by
  have h1 := elem64_of128 (ofElems 128 n f) (j / 2) (j % 2) (by omega)
  rw [show 2 * (j / 2) + j % 2 = j by omega] at h1
  rw [← h1, elem_ofElems' 128 (by decide) n f (by omega)]
  have := elem64_mod (f (j / 2)) 2 (j % 2)
  rw [if_pos (by omega)] at this
  exact this

/-! ## Rotation -/

theorem rotl_eq (x c : Nat) (hx : x < 2 ^ 64) (hc : c < 64) :
    ExecEVEX.rotl 64 x c = ((BitVec.ofNat 64 x).rotateLeft c).toNat := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [BitVec.testBit_toNat, BitVec.getLsbD_rotateLeft]
  unfold ExecEVEX.rotl
  have e1 : x * 2 ^ c % 2 ^ 64 = 2 ^ c * (x % 2 ^ (64 - c)) := by
    rw [show (2 : Nat) ^ 64 = 2 ^ (64 - c) * 2 ^ c by rw [← Nat.pow_add]; congr 1; omega,
      Nat.mul_mod_mul_right, Nat.mul_comm]
  have e2 : x / 2 ^ (64 - c) < 2 ^ c := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      show c + (64 - c) = 64 by omega]; exact hx
  rw [e1, Nat.testBit_two_pow_mul_add _ e2, Nat.mod_eq_of_lt hc]
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  by_cases h1 : i < c
  · simp only [h1, if_true]
    have : 64 - c + i < 64 := by omega
    simp [this, Nat.add_comm i]
  · simp only [h1, if_false]
    by_cases h2 : i < 64
    · have : i - c < 64 - c := by omega
      have : i - c < 64 := by omega
      simp [*]
    · have : ¬ (i - c < 64 - c) := by omega
      simp [*]

/-! ## Ternary logic -/

theorem getLsbD_of_lane {x : Nat} {j : Nat} {w : BitVec 64} (h : elem x 64 j = w.toNat) (i : Nat) :
    w.getLsbD i = (decide (i < 64) && x.testBit (64 * j + i)) := by
  rw [← BitVec.testBit_toNat, ← h, testBit_elem]

theorem testBit_orN (n : Nat) (f : Nat → Nat) (k : Nat) :
    (ExecSSE.orN n f).testBit k = (List.range n).any (fun t => (f t).testBit k) := by
  induction n with
  | zero => simp [ExecSSE.orN]
  | succ n ih => simp [ExecSSE.orN, Nat.testBit_or, ih, List.range_succ, List.any_append]

theorem ternlog_testBit (l imm a b c k : Nat) (hk : k < l) :
    (ExecEVEX.ternlog l imm a b c).testBit k =
      (List.range 8).any (fun t => decide (imm / 2 ^ t % 2 = 1) &&
        (decide (t / 4 % 2 = 1) == a.testBit k) && (decide (t / 2 % 2 = 1) == b.testBit k) &&
        (decide (t % 2 = 1) == c.testBit k)) := by
  have hp : ∀ (bit : Prop) [Decidable bit] (x : Nat),
      ((if bit then x % 2 ^ l else x ^^^ (2 ^ l - 1)).testBit k) = (decide bit == x.testBit k) := by
    intro bit _ x
    by_cases hb : bit
    · simp [hb, Nat.testBit_mod_two_pow, hk]
    · simp [hb, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hk]
  unfold ExecEVEX.ternlog
  rw [testBit_orN]
  congr 1
  funext t
  by_cases hi : imm / 2 ^ t % 2 = 1
  · simp only [hi, if_true, Nat.testBit_and, hp, decide_true, Bool.true_and, decide_eq_true_eq]
  · simp [hi]

theorem tern_lane {imm : Nat} {ea eb ec e : E} {env : Nat → W} {a b c j : Nat}
    (h : ternE imm ea eb ec = some e) (hj : j < 8)
    (ha : elem a 64 j = (ea.eval env).toNat) (hb : elem b 64 j = (eb.eval env).toNat)
    (hc : elem c 64 j = (ec.eval env).toNat) :
    elem (ExecEVEX.ternlog 512 imm a b c) 64 j = (e.eval env).toNat := by
  have ga := getLsbD_of_lane ha
  have gb := getLsbD_of_lane hb
  have gc := getLsbD_of_lane hc
  have hlt : ∀ i, i < 64 → 64 * j + i < 512 := fun i hi => by omega
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_elem, BitVec.testBit_toNat]
  by_cases hi : i < 64
  · rw [ternlog_testBit _ _ _ _ _ _ (hlt i hi)]
    unfold ternE at h
    split at h
    · rename_i himm; subst himm; cases h
      simp only [E.eval, BitVec.getLsbD_xor, ga, gb, gc, hi, decide_true, Bool.true_and]
      cases a.testBit (64 * j + i) <;> cases b.testBit (64 * j + i) <;> cases c.testBit (64 * j + i) <;> decide
    · split at h
      · rename_i _ himm; subst himm; cases h
        simp only [E.eval, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, ga, gb, gc, hi,
          decide_true, Bool.true_and]
        cases a.testBit (64 * j + i) <;> cases b.testBit (64 * j + i) <;> cases c.testBit (64 * j + i) <;> decide
      · split at h
        · rename_i _ _ himm; subst himm; cases h
          simp only [E.eval, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, ga, gb, gc, hi,
            decide_true, Bool.true_and]
          cases a.testBit (64 * j + i) <;> cases b.testBit (64 * j + i) <;> cases c.testBit (64 * j + i) <;> decide
        · cases h
  · simp only [hi, decide_false, Bool.false_and]
    exact (BitVec.getLsbD_of_ge _ _ (by omega)).symm
