/-
Lane-level facts about the Janus x86-64 vector semantics (`elem v 32 i` is dword `i` of `v`).
The first group restates element lemmas from Janus' `Janus.Tactic.Vector`, `Janus.Tactic.Neon`
and `Janus.Amd64.TacticSSE` (same statements and proofs) so that this project only depends on
the Janus modules the executor itself needs.
-/
import Janus.Amd64.Run
import Janus.Arm64.MemoryLemmas

namespace Sha256X86
open Janus.Arm64 Janus.Amd64

theorem elem_lt (x e i : Nat) : elem x e i < 2 ^ e := Nat.mod_lt _ (Nat.two_pow_pos e)

theorem elem_mod_two_pow {x k e i : Nat} (h : e * (i + 1) ≤ k) :
    elem (x % 2 ^ k) e i = elem x e i := by
  unfold elem
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  rw [Nat.mul_add, Nat.mul_one] at h
  by_cases hj : j < e
  · have : j + e * i < k := by omega
    simp [hj, this]
  · simp [hj]

theorem ofElems_lt (e n : Nat) (f : Nat → Nat) : ofElems e n f < 2 ^ (e * n) := by
  induction n with
  | zero => simp [ofElems]
  | succ n ih =>
    simp only [ofElems]
    have h1 : f n % 2 ^ e < 2 ^ e := Nat.mod_lt _ (Nat.two_pow_pos e)
    have h2 : 2 ^ (e * (n + 1)) = 2 ^ (e * n) * 2 ^ e := by
      rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
    rw [h2]
    have : 2 ^ (e * n) * (f n % 2 ^ e) ≤ 2 ^ (e * n) * (2 ^ e - 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : 2 ^ (e * n) * (2 ^ e - 1) + 2 ^ (e * n) = 2 ^ (e * n) * 2 ^ e := by
      have := Nat.two_pow_pos e
      rw [Nat.mul_sub, Nat.mul_one]; have := Nat.le_mul_of_pos_right (2 ^ (e*n)) this; omega
    omega

theorem elem_ofElems {e n i : Nat} (f : Nat → Nat) (h : i < n) :
    elem (ofElems e n f) e i = f i % 2 ^ e := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [ofElems]
    have hlt := ofElems_lt e n f
    by_cases hi : i < n
    · rw [← elem_mod_two_pow (k := e * n) (by
          have := Nat.mul_le_mul_left e (show i + 1 ≤ n by omega); simpa using this),
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      exact ih hi
    · have : i = n := by omega
      subst this
      unfold elem
      rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlt, Nat.zero_add,
        Nat.mod_mod]

theorem elem_readLE (m : Janus.Arm64.Memory) {a n k i : Nat} (h : k * (i + 1) ≤ n) :
    elem (m.readLE a n) (8 * k) i = m.readLE (a + k * i) k := by
  unfold elem
  have e1 : 2 ^ (8 * k * i) = 256 ^ (k * i) := by
    rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul, Nat.mul_assoc]
  have e2 : 2 ^ (8 * k) = 256 ^ k := by rw [show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]
  rw [e1, e2, Memory.readLE_div m a n (k * i) (by rw [Nat.mul_add] at h; omega),
    Memory.readLE_mod m _ _ k (by rw [Nat.mul_add, Nat.mul_one] at h; omega)]

theorem elem_readLE_32 (m : Janus.Arm64.Memory) {a n i : Nat} (h : 4 * (i + 1) ≤ n) :
    elem (m.readLE a n) 32 i = m.readLE (a + 4 * i) 4 := elem_readLE m (k := 4) h

theorem elem_two (v e j : Nat) : elem v (2 * e) j = elem v e (2 * j) + 2 ^ e * elem v e (2 * j + 1) := by
  unfold elem
  have h1 : 2 ^ (e * (2 * j + 1)) = 2 ^ (2 * e * j) * 2 ^ e := by
    rw [← Nat.pow_add]; congr 1; rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.mul_assoc]
  have h2 : e * (2 * j) = 2 * e * j := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  have h3 : 2 ^ (2 * e) = 2 ^ e * 2 ^ e := by rw [← Nat.pow_add, Nat.two_mul]
  rw [h1, h2, ← Nat.div_div_eq_div_mul, h3, Nat.mod_mul]

theorem elem_div_pow (v e k i : Nat) : elem (v / 2 ^ (e * k)) e i = elem v e (i + k) := by
  unfold elem
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add, Nat.add_comm (e * i)]

theorem pshufd_ofElems (a imm : Nat) :
    pshufdNat a imm = ofElems 32 4 fun i => elem a 32 (imm / 4 ^ i % 4) := by
  simp only [pshufdNat, ofElems, elem, Nat.mod_mod]
  simp

theorem elem_pshufd (a imm : Nat) {i : Nat} (hi : i < 4) :
    elem (pshufdNat a imm) 32 i = elem a 32 (imm / 4 ^ i % 4) := by
  rw [pshufd_ofElems, elem_ofElems _ hi, Nat.mod_eq_of_lt (elem_lt _ _ _)]

theorem elem_pintOp_add {e i : Nat} (a b : Nat) (h : i < 128 / e) :
    elem (ExecSSE.pintOp (.add e) a b) e i = (elem a e i + elem b e i) % 2 ^ e := by
  simp only [ExecSSE.pintOp, ExecSSE.lanes]; rw [elem_ofElems _ h]

/-! ## Facts for this function -/

theorem lanes4 (v : Nat) (h : v < 2 ^ 128) :
    v = elem v 32 0 + 2 ^ 32 * elem v 32 1 + 2 ^ 64 * elem v 32 2 + 2 ^ 96 * elem v 32 3 := by
  unfold elem; simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]; omega

/-- Byte reversal of a 32-bit value. -/
def bswap32 (v : Nat) : Nat :=
  v % 256 * 2 ^ 24 + v / 256 % 256 * 2 ^ 16 + v / 65536 % 256 * 256 + v / 2 ^ 24 % 256

/-- The `PSHUFB` mask of the function (loaded from `.rodata`): byte-swap every dword. -/
def bswapMask : Nat := 0x00010203 + 2 ^ 32 * 0x04050607 + 2 ^ 64 * 0x08090a0b + 2 ^ 96 * 0x0c0d0e0f

theorem elem8_cons0 (a b : Nat) (ha : a < 256) : elem (a + 256 * b) 8 0 = a := by
  unfold elem; simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]; omega

theorem elem8_cons (a b k : Nat) (ha : a < 256) : elem (a + 256 * b) 8 (k + 1) = elem b 8 k := by
  unfold elem
  rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
    show (2:Nat) ^ 8 = 256 by rfl, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt ha,
    Nat.zero_add]

theorem elem32_bytes (v j : Nat) : elem v 32 j = elem v 8 (4 * j) + 2 ^ 8 * elem v 8 (4 * j + 1) +
    2 ^ 16 * elem v 8 (4 * j + 2) + 2 ^ 24 * elem v 8 (4 * j + 3) := by
  rw [show (32:Nat) = 2 * 16 by rfl, elem_two, show (16:Nat) = 2 * 8 by rfl, elem_two, elem_two]
  rw [show 2 * (2 * j) = 4 * j by omega, show 2 * (2 * j + 1) = 4 * j + 2 by omega,
    show 4 * j + 2 + 1 = 4 * j + 3 by omega]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

theorem bswap32_bytes (b0 b1 b2 b3 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256)
    (h3 : b3 < 256) :
    bswap32 (b0 + 2 ^ 8 * b1 + 2 ^ 16 * b2 + 2 ^ 24 * b3) =
      b3 + 2 ^ 8 * b2 + 2 ^ 16 * b1 + 2 ^ 24 * b0 := by
  unfold bswap32; omega

theorem mod256_lt (y : Nat) : y % 256 < 256 := Nat.mod_lt _ (by decide)

theorem pshufb_mask (x : Nat) (j : Nat) (hj : j < 4) :
    elem (pshufbGo x 16 bswapMask) 32 j = bswap32 (elem x 32 j) := by
  rw [elem32_bytes x j, bswap32_bytes _ _ _ _ (elem_lt _ _ _) (elem_lt _ _ _) (elem_lt _ _ _)
    (elem_lt _ _ _), elem32_bytes]
  simp only [pshufbGo, bswapMask]
  simp only [Nat.reduceMod, Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow, ge_iff_le,
    Nat.reduceLeDiff, ite_false, Nat.mul_zero, Nat.add_zero]
  match j, hj with
  | 0, _ => simp only [elem8_cons0, elem8_cons, mod256_lt, Nat.reduceMul, Nat.reduceAdd]; unfold elem; simp
  | 1, _ => simp only [elem8_cons0, elem8_cons, mod256_lt, Nat.reduceMul, Nat.reduceAdd]; unfold elem; simp
  | 2, _ => simp only [elem8_cons0, elem8_cons, mod256_lt, Nat.reduceMul, Nat.reduceAdd]; unfold elem; simp
  | 3, _ => simp only [elem8_cons0, elem8_cons, mod256_lt, Nat.reduceMul, Nat.reduceAdd]; unfold elem; simp

end Sha256X86
