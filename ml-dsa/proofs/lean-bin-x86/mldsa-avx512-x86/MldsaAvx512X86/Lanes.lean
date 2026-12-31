/-
Lane-level lemmas for 512-bit AVX-512 EVEX operations in Janus
(`vpbroadcastd`, `vpmuldq`, `vpsrlq`, `vpternlogq`, `vpmulld`, `vpaddd`, `vpsubd`,
and 64-byte `readLE` / `writeLE`).
-/
import Janus.Amd64.Run
import Janus.Arm64.MemoryLemmas

namespace MldsaAvx512X86
open Janus.Amd64
open Janus.Arm64 (elem ofElems sint truncInt)
open Janus.Arm64.Memory

set_option exponentiation.threshold 600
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

theorem elem_ofElems {e n j : Nat} (he : 0 < e) (hj : j < n) (f : Nat → Nat) :
    elem (ofElems e n f) e j = f j % 2 ^ e := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_elem, testBit_ofElems e he f n, Nat.testBit_mod_two_pow]
  by_cases hi : i < e
  · have hlt : e * j + i < e * n := by
      have : j + 1 ≤ n := hj
      calc e * j + i < e * j + e := by omega
        _ = e * (j + 1) := by rw [Nat.mul_succ]
        _ ≤ e * n := Nat.mul_le_mul_left e this
    have hdiv : (e * j + i) / e = j := by
      rw [Nat.mul_add_div he, Nat.div_eq_of_lt hi, Nat.add_zero]
    have hmod : (e * j + i) % e = i := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    simp [hi, hlt, hdiv, hmod]
  · simp [hi]

theorem elem32_elem128 (x l k : Nat) (hk : k < 4) :
    elem (elem x 128 l) 32 k = elem x 32 (4 * l + k) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_elem, testBit_elem, testBit_elem]
  by_cases hi : i < 32
  · have hlt : 32 * k + i < 128 := by omega
    have heq : 128 * l + (32 * k + i) = 32 * (4 * l + k) + i := by omega
    simp [hi, hlt, heq]
  · simp [hi]

theorem elem64_elem128 (x l k : Nat) (hk : k < 2) :
    elem (elem x 128 l) 64 k = elem x 64 (2 * l + k) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_elem, testBit_elem, testBit_elem]
  by_cases hi : i < 64
  · have hlt : 64 * k + i < 128 := by omega
    have heq : 128 * l + (64 * k + i) = 64 * (2 * l + k) + i := by omega
    simp [hi, hlt, heq]
  · simp [hi]

theorem elem32_elem64 (x l k : Nat) (hk : k < 2) :
    elem (elem x 64 l) 32 k = elem x 32 (2 * l + k) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_elem, testBit_elem, testBit_elem]
  by_cases hi : i < 32
  · have hlt : 32 * k + i < 64 := by omega
    have heq : 64 * l + (32 * k + i) = 32 * (2 * l + k) + i := by omega
    simp [hi, hlt, heq]
  · simp [hi]

theorem elem32_perLane512_lanes32 (f : Nat → Nat → Nat → Nat) (a b : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecAVX.perLane 512 (fun _ x y => ExecSSE.lanes 32 (f x y)) a b) 32 j =
      f (elem a 128 (j / 4)) (elem b 128 (j / 4)) (j % 4) % 2 ^ 32 := by
  unfold ExecAVX.perLane ExecSSE.lanes
  simp only [show (512 : Nat) ≠ 128 by decide, ↓reduceIte, show 512 / 128 = 4 from rfl,
    show 128 / 32 = 4 from rfl]
  have h1 : j = 4 * (j / 4) + j % 4 := by omega
  have h2 := elem32_elem128 (ofElems 128 4 fun j => ofElems 32 4 (f (elem a 128 j) (elem b 128 j))) (j / 4) (j % 4) (by omega)
  rw [← h1] at h2
  rw [← h2, elem_ofElems (by decide) (by omega)]
  have hlt := ofElems_lt' 32 4 (f (elem a 128 (j / 4)) (elem b 128 (j / 4)))
  rw [Nat.mod_eq_of_lt (by simpa using hlt)]
  exact elem_ofElems (by decide) (by omega) _

theorem elem64_perLane512_lanes64 (f : Nat → Nat → Nat → Nat) (a b : Nat) {j : Nat} (hj : j < 8) :
    elem (ExecAVX.perLane 512 (fun _ x y => ExecSSE.lanes 64 (f x y)) a b) 64 j =
      f (elem a 128 (j / 2)) (elem b 128 (j / 2)) (j % 2) % 2 ^ 64 := by
  unfold ExecAVX.perLane ExecSSE.lanes
  simp only [show (512 : Nat) ≠ 128 by decide, ↓reduceIte, show 512 / 128 = 4 from rfl,
    show 128 / 64 = 2 from rfl]
  have h1 : j = 2 * (j / 2) + j % 2 := by omega
  have h2 := elem64_elem128 (ofElems 128 4 fun j => ofElems 64 2 (f (elem a 128 j) (elem b 128 j))) (j / 2) (j % 2) (by omega)
  rw [← h1] at h2
  rw [← h2, elem_ofElems (by decide) (by omega)]
  have hlt := ofElems_lt' 64 2 (f (elem a 128 (j / 2)) (elem b 128 (j / 2)))
  rw [Nat.mod_eq_of_lt (by simpa using hlt)]
  exact elem_ofElems (by decide) (by omega) _

/-- `(setZ s 512 n v).zmm n = v % 2^512`. -/
theorem zmm_setZ_self (s : State) (n v : Nat) :
    (ExecEVEX.setZ s 512 n v).zmm n = v % 2 ^ 512 := by
  simp only [ExecEVEX.setZ, State.zmm, State.ymm, ymmJoin, ↓reduceIte,
    show (512 : Nat) ≠ 128 by decide, BitVec.toNat_ofNat]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_mod_two_pow]
  have hlt1 : (v / 2 ^ 128) % 2 ^ 128 * 2 ^ 128 + v % 2 ^ 128 < 2 ^ 256 := by
    have h1 := Nat.mod_lt (v / 2 ^ 128) (Nat.two_pow_pos 128)
    have h2 := Nat.mod_lt v (Nat.two_pow_pos 128)
    have h3 : (2 : Nat) ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← Nat.pow_add]
    rw [h3]
    have : (v / 2 ^ 128 % 2 ^ 128) * 2 ^ 128 + 2 ^ 128 ≤ 2 ^ 128 * 2 ^ 128 := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h1
    omega
  rw [Nat.mul_comm _ (2 ^ 256), Nat.testBit_two_pow_mul_add _ hlt1]
  split
  · rename_i hi256
    rw [Nat.mul_comm _ (2 ^ 128), Nat.testBit_two_pow_mul_add _ (Nat.mod_lt v (Nat.two_pow_pos 128))]
    split
    · rename_i hi128
      rw [Nat.testBit_mod_two_pow]
      simp [hi128, show i < 512 by omega]
    · rename_i hi128
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
      simp [show i - 128 < 128 by omega, show i - 128 + 128 = i by omega, show i < 512 by omega]
  · rename_i hi256
    rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
    by_cases hi512 : i < 512
    · simp [show i - 256 < 256 by omega, show i - 256 + 256 = i by omega, hi512]
    · simp [show ¬(i - 256 < 256) by omega, hi512]

theorem zmm_setZ_ne (s : State) {m n : Nat} (h : m ≠ n) (v : Nat) :
    (ExecEVEX.setZ s 512 n v).zmm m = s.zmm m := by
  simp [ExecEVEX.setZ, State.zmm, State.ymm, h]

theorem zmm_lt (s : State) (n : Nat) : s.zmm n < 2 ^ 512 := by
  unfold State.zmm State.ymm ymmJoin
  have h1 := (s.zmmHi n).isLt
  have h2 := (s.ymmHi n).isLt
  have h3 := (s.xmm n).isLt
  have hp1 : (2 : Nat) ^ 256 = 2 ^ 128 * 2 ^ 128 := by rw [← Nat.pow_add]
  have hp2 : (2 : Nat) ^ 512 = 2 ^ 256 * 2 ^ 256 := by rw [← Nat.pow_add]
  have hlo : (s.ymmHi n).toNat * 2 ^ 128 + (s.xmm n).toNat < 2 ^ 256 := by
    calc (s.ymmHi n).toNat * 2 ^ 128 + (s.xmm n).toNat
        < (s.ymmHi n).toNat * 2 ^ 128 + 2 ^ 128 := Nat.add_lt_add_left h3 _
      _ = ((s.ymmHi n).toNat + 1) * 2 ^ 128 := by rw [Nat.succ_mul]
      _ ≤ 2 ^ 128 * 2 ^ 128 := Nat.mul_le_mul_right _ h2
      _ = 2 ^ 256 := hp1.symm
  calc (s.zmmHi n).toNat * 2 ^ 256 + ((s.ymmHi n).toNat * 2 ^ 128 + (s.xmm n).toNat)
      < (s.zmmHi n).toNat * 2 ^ 256 + 2 ^ 256 := Nat.add_lt_add_left hlo _
    _ = ((s.zmmHi n).toNat + 1) * 2 ^ 256 := by rw [Nat.succ_mul]
    _ ≤ 2 ^ 256 * 2 ^ 256 := Nat.mul_le_mul_right _ h1
    _ = 2 ^ 512 := hp2.symm

/-- `elem (v % 2^512) 32 j = elem v 32 j` for `j < 16`. -/
theorem elem32_mod512 (v : Nat) {j : Nat} (hj : j < 16) :
    elem (v % 2 ^ 512) 32 j = elem v 32 j := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_elem, testBit_elem, Nat.testBit_mod_two_pow]
  by_cases hi : i < 32
  · have : 32 * j + i < 512 := by omega
    simp [hi, this]
  · simp [hi]

/-- `elem (v % 2^512) 64 j = elem v 64 j` for `j < 8`. -/
theorem elem64_mod512 (v : Nat) {j : Nat} (hj : j < 8) :
    elem (v % 2 ^ 512) 64 j = elem v 64 j := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_elem, testBit_elem, Nat.testBit_mod_two_pow]
  by_cases hi : i < 64
  · have : 64 * j + i < 512 := by omega
    simp [hi, this]
  · simp [hi]

/-- `readLE` of a 4-byte lane inside a 64-byte read equals `elem (readLE P 64) 32 j`. -/
theorem elem32_readLE64 (m : Memory) (P : Nat) {j : Nat} (hj : j < 16) :
    elem (m.readLE P 64) 32 j = m.readLE (P + 4 * j) 4 := by
  have h1 : m.readLE P 64 = m.readLE P (4 * j) + 256 ^ (4 * j) * m.readLE (P + 4 * j) (64 - 4 * j) := by
    have := readLE_add m P (4 * j) (64 - 4 * j)
    rw [show 4 * j + (64 - 4 * j) = 64 by omega] at this
    exact this
  have h2 : m.readLE (P + 4 * j) (64 - 4 * j) =
      m.readLE (P + 4 * j) 4 + 256 ^ 4 * m.readLE (P + 4 * j + 4) (64 - 4 * j - 4) := by
    have := readLE_add m (P + 4 * j) 4 (64 - 4 * j - 4)
    rw [show 4 + (64 - 4 * j - 4) = 64 - 4 * j by omega] at this
    exact this
  have hpow1 : 256 ^ (4 * j) = 2 ^ (32 * j) := by
    have h8 : (256 : Nat) = 2 ^ 8 := by decide
    have hmul : (2 ^ 8) ^ (4 * j) = 2 ^ (8 * (4 * j)) := (Nat.pow_mul 2 8 (4 * j)).symm
    have hexp : 8 * (4 * j) = 32 * j := by omega
    rw [h8, hmul, hexp]
  have hpow2 : (256 : Nat) ^ 4 = 2 ^ 32 := by
    have h8 : (256 : Nat) = 2 ^ 8 := by decide
    have hmul : (2 ^ 8) ^ 4 = 2 ^ (8 * 4) := (Nat.pow_mul 2 8 4).symm
    rw [h8, hmul]
  have hlt1 : m.readLE P (4 * j) < 2 ^ (32 * j) := by
    have := readLE_lt m P (4 * j); rwa [hpow1] at this
  have hlt2 : m.readLE (P + 4 * j) 4 < 2 ^ 32 := by
    have := readLE_lt m (P + 4 * j) 4; rwa [hpow2] at this
  unfold elem
  rw [h1, h2, hpow1, hpow2]
  rw [Nat.add_comm (m.readLE P (4 * j)), Nat.mul_add_div (Nat.two_pow_pos (32 * j)),
      Nat.div_eq_of_lt hlt1, Nat.add_zero]
  rw [Nat.add_comm (m.readLE (P + 4 * j) 4), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]

/-- Bit-level characterization of `ternlog 512 248 a b c`:
    `248 = 0xF8 = 0b11111000`, which computes `(a ||| (b &&& c)) % 2^512`. -/
theorem testBit_ternlog_248 (a b c i : Nat) (ha : a < 2 ^ 512) (hb : b < 2 ^ 512) (hc : c < 2 ^ 512)
    (hi : i < 512) :
    (ExecEVEX.ternlog 512 248 a b c).testBit i = (a.testBit i || (b.testBit i && c.testBit i)) := by
  unfold ExecEVEX.ternlog ExecSSE.orN
  dsimp only [ExecSSE.orN]
  have hm : (2 ^ 512 - 1 : Nat).testBit i = true := by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
  simp only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc,
    show (248 / 2 ^ 0 % 2 = 1) = false by decide,
    show (248 / 2 ^ 1 % 2 = 1) = false by decide,
    show (248 / 2 ^ 2 % 2 = 1) = false by decide,
    show (248 / 2 ^ 3 % 2 = 1) = true by decide,
    show (248 / 2 ^ 4 % 2 = 1) = true by decide,
    show (248 / 2 ^ 5 % 2 = 1) = true by decide,
    show (248 / 2 ^ 6 % 2 = 1) = true by decide,
    show (248 / 2 ^ 7 % 2 = 1) = true by decide,
    show (0 / 4 % 2 = 1) = false by decide, show (0 / 2 % 2 = 1) = false by decide, show (0 % 2 = 1) = false by decide,
    show (1 / 4 % 2 = 1) = false by decide, show (1 / 2 % 2 = 1) = false by decide, show (1 % 2 = 1) = true by decide,
    show (2 / 4 % 2 = 1) = false by decide, show (2 / 2 % 2 = 1) = true by decide, show (2 % 2 = 1) = false by decide,
    show (3 / 4 % 2 = 1) = false by decide, show (3 / 2 % 2 = 1) = true by decide, show (3 % 2 = 1) = true by decide,
    show (4 / 4 % 2 = 1) = true by decide, show (4 / 2 % 2 = 1) = false by decide, show (4 % 2 = 1) = false by decide,
    show (5 / 4 % 2 = 1) = true by decide, show (5 / 2 % 2 = 1) = false by decide, show (5 % 2 = 1) = true by decide,
    show (6 / 4 % 2 = 1) = true by decide, show (6 / 2 % 2 = 1) = true by decide, show (6 % 2 = 1) = false by decide,
    show (7 / 4 % 2 = 1) = true by decide, show (7 / 2 % 2 = 1) = true by decide, show (7 % 2 = 1) = true by decide,
    ↓reduceIte, decide_true, decide_false, Bool.false_eq_true,
    Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, hm, Nat.zero_testBit]
  cases a.testBit i <;> cases b.testBit i <;> cases c.testBit i <;> rfl

/-- `elem (ternlog 512 248 a b (repl 64 512 0xFFFFFFFF00000000)) 32 j` picks:
    - `elem a 32 j` for even `j`, and
    - `elem a 32 j ||| elem b 32 j` for odd `j`. -/
theorem elem32_ternlog_248_hi32mask (a b : Nat) (ha : a < 2 ^ 512) (hb : b < 2 ^ 512)
    {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.ternlog 512 248 a b (ExecEVEX.repl 64 512 0xFFFFFFFF00000000)) 32 j =
      if j % 2 = 0 then elem a 32 j else (elem a 32 j ||| elem b 32 j) := by
  have hc : ExecEVEX.repl 64 512 0xFFFFFFFF00000000 < 2 ^ 512 := by
    unfold ExecEVEX.repl; simpa using ofElems_lt' 64 8 (fun _ => 0xFFFFFFFF00000000)
  have hmask : ∀ k < 32, (ExecEVEX.repl 64 512 0xFFFFFFFF00000000).testBit (32 * j + k) = decide (j % 2 = 1) := by
    intro k hk
    unfold ExecEVEX.repl
    rw [testBit_ofElems 64 (by decide) _ 8]
    have hlt : 32 * j + k < 64 * 8 := by omega
    simp only [hlt, decide_true, Bool.true_and]
    by_cases hev : j % 2 = 0
    · have hmod : (32 * j + k) % 64 = k := by omega
      rw [hmod]
      have hbit : (0xFFFFFFFF00000000 : Nat).testBit k = false := by
        rw [show (0xFFFFFFFF00000000 : Nat) = 0xFFFFFFFF * 2 ^ 32 by omega,
            Nat.testBit_mul_two_pow]
        simp [show ¬(32 ≤ k) by omega]
      simp [hbit, hev]
    · have hmod : (32 * j + k) % 64 = 32 + k := by omega
      rw [hmod]
      have hbit : (0xFFFFFFFF00000000 : Nat).testBit (32 + k) = true := by
        rw [show (0xFFFFFFFF00000000 : Nat) = 0xFFFFFFFF * 2 ^ 32 by omega,
            Nat.testBit_mul_two_pow]
        have hge : 32 ≤ 32 + k := by omega
        simp only [hge, decide_true, Bool.true_and, show 32 + k - 32 = k by omega]
        rw [show (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 by omega, Nat.testBit_two_pow_sub_one]
        exact decide_eq_true hk
      simp [hbit, show j % 2 = 1 by omega]
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 32
  · rw [testBit_elem, testBit_ternlog_248 a b _ (32 * j + k) ha hb hc (by omega), hmask k hk]
    by_cases hev : j % 2 = 0
    · simp [hev, hk, testBit_elem]
    · simp [hev, show j % 2 = 1 by omega, hk, testBit_elem, Nat.testBit_or]
  · split <;> simp [testBit_elem, Nat.testBit_or, hk]

/-- `readLE` of an 8-byte lane inside a 64-byte read equals `elem (readLE P 64) 64 k`. -/
theorem elem64_readLE64 (m : Memory) (P : Nat) {k : Nat} (hk : k < 8) :
    elem (m.readLE P 64) 64 k = m.readLE (P + 8 * k) 8 := by
  have h1 : m.readLE P 64 = m.readLE P (8 * k) + 256 ^ (8 * k) * m.readLE (P + 8 * k) (64 - 8 * k) := by
    have := readLE_add m P (8 * k) (64 - 8 * k)
    rw [show 8 * k + (64 - 8 * k) = 64 by omega] at this
    exact this
  have h2 : m.readLE (P + 8 * k) (64 - 8 * k) =
      m.readLE (P + 8 * k) 8 + 256 ^ 8 * m.readLE (P + 8 * k + 8) (64 - 8 * k - 8) := by
    have := readLE_add m (P + 8 * k) 8 (64 - 8 * k - 8)
    rw [show 8 + (64 - 8 * k - 8) = 64 - 8 * k by omega] at this
    exact this
  have hpow1 : 256 ^ (8 * k) = 2 ^ (64 * k) := by
    have h8 : (256 : Nat) = 2 ^ 8 := by decide
    have hmul : (2 ^ 8) ^ (8 * k) = 2 ^ (8 * (8 * k)) := (Nat.pow_mul 2 8 (8 * k)).symm
    have hexp : 8 * (8 * k) = 64 * k := by omega
    rw [h8, hmul, hexp]
  have hpow2 : (256 : Nat) ^ 8 = 2 ^ 64 := by
    have h8 : (256 : Nat) = 2 ^ 8 := by decide
    have hmul : (2 ^ 8) ^ 8 = 2 ^ (8 * 8) := (Nat.pow_mul 2 8 8).symm
    rw [h8, hmul]
  have hlt1 : m.readLE P (8 * k) < 2 ^ (64 * k) := by
    have := readLE_lt m P (8 * k); rwa [hpow1] at this
  have hlt2 : m.readLE (P + 8 * k) 8 < 2 ^ 64 := by
    have := readLE_lt m (P + 8 * k) 8; rwa [hpow2] at this
  unfold elem
  rw [h1, h2, hpow1, hpow2]
  rw [Nat.add_comm (m.readLE P (8 * k)), Nat.mul_add_div (Nat.two_pow_pos (64 * k)),
      Nat.div_eq_of_lt hlt1, Nat.add_zero]
  rw [Nat.add_comm (m.readLE (P + 8 * k) 8), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]

theorem elem_lt' (x e j : Nat) : elem x e j < 2 ^ e :=
  Nat.mod_lt _ (Nat.two_pow_pos e)

theorem elem64_repl64 (x : Nat) {k : Nat} (hk : k < 8) :
    elem (ExecEVEX.repl 64 512 x) 64 k = x % 2 ^ 64 :=
  elem_ofElems (by decide) hk (fun _ => x)

theorem elem32_even_repl64 (x : Nat) {k : Nat} (hk : k < 8) :
    elem (ExecEVEX.repl 64 512 x) 32 (2 * k) = x % 2 ^ 32 := by
  have h := elem32_elem64 (ExecEVEX.repl 64 512 x) k 0 (by decide)
  rw [show 2 * k + 0 = 2 * k by omega] at h
  rw [← h, elem64_repl64 x hk]
  unfold elem
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  exact Nat.mod_mod_of_dvd x ⟨2 ^ 32, by rw [← Nat.pow_add]⟩

theorem elem64_unpckl64 (old a b : Nat) {k : Nat} (hk : k < 8) :
    elem (ExecEVEX.evalOp (.pint (.unpckl 64)) 64 512 old a b) 64 k =
      if k % 2 = 0 then elem a 64 (2 * (k / 2)) else elem b 64 (2 * (k / 2)) := by
  dsimp only [ExecEVEX.evalOp, ExecAVX.pintV, ExecAVX.countOp]
  simp only [Bool.false_eq_true, ↓reduceIte, ExecSSE.pintOp]
  rw [elem64_perLane512_lanes64 _ _ _ hk]
  have hmod : k % 2 % 2 = k % 2 := by omega
  have hdiv : k % 2 / 2 = 0 := by omega
  rw [hmod, hdiv]
  split <;> rw [elem64_elem128 _ _ _ (by decide), Nat.add_zero, Nat.mod_eq_of_lt (elem_lt' _ _ _)]

theorem elem64_unpckh64 (old a b : Nat) {k : Nat} (hk : k < 8) :
    elem (ExecEVEX.evalOp (.pint (.unpckh 64)) 64 512 old a b) 64 k =
      if k % 2 = 0 then elem a 64 (2 * (k / 2) + 1) else elem b 64 (2 * (k / 2) + 1) := by
  dsimp only [ExecEVEX.evalOp, ExecAVX.pintV, ExecAVX.countOp]
  simp only [Bool.false_eq_true, ↓reduceIte, ExecSSE.pintOp]
  rw [elem64_perLane512_lanes64 _ _ _ hk]
  have hmod : k % 2 % 2 = k % 2 := by omega
  have hdiv : 64 / 64 + k % 2 / 2 = 1 := by omega
  rw [hmod, hdiv]
  split <;> rw [elem64_elem128 _ _ _ (by decide), Nat.mod_eq_of_lt (elem_lt' _ _ _)]

theorem elem32_unpckl64 (old a b : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.evalOp (.pint (.unpckl 64)) 64 512 old a b) 32 j =
      let q := j / 2
      if q % 2 = 0 then elem a 32 (4 * (q / 2) + j % 2) else elem b 32 (4 * (q / 2) + j % 2) := by
  have hj2 : j = 2 * (j / 2) + j % 2 := by omega
  rw [hj2, ← elem32_elem64 _ (j / 2) (j % 2) (by omega), elem64_unpckl64 _ _ _ (by omega)]
  dsimp only
  simp only [show (2 * (j / 2) + j % 2) / 2 = j / 2 by omega,
             show (2 * (j / 2) + j % 2) % 2 = j % 2 by omega]
  split <;> rw [elem32_elem64 _ _ _ (by omega)] <;> congr 1 <;> omega

theorem elem32_unpckh64 (old a b : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.evalOp (.pint (.unpckh 64)) 64 512 old a b) 32 j =
      let q := j / 2
      if q % 2 = 0 then elem a 32 (4 * (q / 2) + 2 + j % 2) else elem b 32 (4 * (q / 2) + 2 + j % 2) := by
  have hj2 : j = 2 * (j / 2) + j % 2 := by omega
  rw [hj2, ← elem32_elem64 _ (j / 2) (j % 2) (by omega), elem64_unpckh64 _ _ _ (by omega)]
  dsimp only
  simp only [show (2 * (j / 2) + j % 2) / 2 = j / 2 by omega,
             show (2 * (j / 2) + j % 2) % 2 = j % 2 by omega]
  split <;> rw [elem32_elem64 _ _ _ (by omega)] <;> congr 1 <;> omega

theorem elem64_shuf128 (imm e old a b : Nat) {k : Nat} (hk : k < 8) :
    elem (ExecEVEX.evalOp (.shuf128 imm) e 512 old a b) 64 k =
      let c := k / 2
      let sel := imm / 2 ^ (2 * c) % 4
      elem (if c < 2 then a else b) 64 (2 * sel + k % 2) := by
  have hk2 : k = 2 * (k / 2) + k % 2 := by omega
  rw [hk2, ← elem64_elem128 _ (k / 2) (k % 2) (by omega)]
  dsimp only [ExecEVEX.evalOp]
  simp only [show 512 / 128 = 4 from rfl, ↓reduceIte, show 4 / 2 = 2 from rfl,
             show 2 ^ 2 = 4 from rfl]
  rw [elem_ofElems (by decide) (by omega), Nat.mod_eq_of_lt (elem_lt' _ _ _),
      elem64_elem128 _ _ _ (by omega)]
  simp only [show (2 * (k / 2) + k % 2) / 2 = k / 2 by omega,
             show (2 * (k / 2) + k % 2) % 2 = k % 2 by omega]

theorem elem32_shuf128 (imm e old a b : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.evalOp (.shuf128 imm) e 512 old a b) 32 j =
      let c := j / 4
      let sel := imm / 2 ^ (2 * c) % 4
      elem (if c < 2 then a else b) 32 (4 * sel + j % 4) := by
  have hj4 : j = 4 * (j / 4) + j % 4 := by omega
  rw [hj4, ← elem32_elem128 _ (j / 4) (j % 4) (by omega)]
  dsimp only [ExecEVEX.evalOp]
  simp only [show 512 / 128 = 4 from rfl, ↓reduceIte, show 4 / 2 = 2 from rfl,
             show 2 ^ 2 = 4 from rfl]
  rw [elem_ofElems (by decide) (by omega), Nat.mod_eq_of_lt (elem_lt' _ _ _),
      elem32_elem128 _ _ _ (by omega)]
  simp only [show (4 * (j / 4) + j % 4) / 4 = j / 4 by omega,
             show (4 * (j / 4) + j % 4) % 4 = j % 4 by omega]

theorem elem32_elem256 (x l k : Nat) (hk : k < 8) :
    elem (elem x 256 l) 32 k = elem x 32 (8 * l + k) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_elem, testBit_elem, testBit_elem]
  by_cases hi : i < 32
  · have hlt : 32 * k + i < 256 := by omega
    have heq : 256 * l + (32 * k + i) = 32 * (8 * l + k) + i := by omega
    simp [hi, hlt, heq]
  · simp [hi]

theorem elem32_insert256_1 (a b : Nat) {j : Nat} (hj : j < 16) :
    elem (ofElems 256 2 fun c => if c = 1 then b % 2 ^ 256 else elem a 256 c) 32 j =
      if j < 8 then elem a 32 j else elem b 32 (j - 8) := by
  have hj8 : j = 8 * (j / 8) + j % 8 := by omega
  have h1 : elem (ofElems 256 2 fun c => if c = 1 then b % 2 ^ 256 else elem a 256 c) 32 j =
      elem (elem (ofElems 256 2 fun c => if c = 1 then b % 2 ^ 256 else elem a 256 c) 256 (j / 8)) 32 (j % 8) := by
    rw [elem32_elem256 _ _ _ (by omega), ← hj8]
  rw [h1, elem_ofElems (by decide) (by omega)]
  by_cases hlt : j < 8
  · have hq : j / 8 = 0 := by omega
    have hr : j % 8 = j := by omega
    simp only [hq, hr, hlt, show (0 : Nat) ≠ 1 by decide, ↓reduceIte,
      Nat.mod_eq_of_lt (elem_lt' _ _ _), elem32_elem256 _ _ _ (by omega), Nat.mul_zero, Nat.zero_add]
  · have hq : j / 8 = 1 := by omega
    have hr : j % 8 = j - 8 := by omega
    simp only [hq, hr, hlt, ↓reduceIte, Nat.mod_mod]
    have h0 : b % 2 ^ 256 = elem b 256 0 := by unfold elem; simp
    rw [h0, elem32_elem256 _ _ _ (by omega), Nat.mul_zero, Nat.zero_add]

theorem elem32_shufps (imm old a b : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.evalOp (.shufps imm) 32 512 old a b) 32 j =
      let lane := j / 4
      let k := j % 4
      let sel := imm / 4 ^ k % 4
      if k < 2 then elem a 32 (4 * lane + sel) else elem b 32 (4 * lane + sel) := by
  dsimp only [ExecEVEX.evalOp, ExecAVX.pimmV, ExecAVX.laneImm]
  have hli : ∀ c, (if c = 0 then imm else imm) = imm := fun c => by split <;> rfl
  simp only [hli, ExecSSE.pimmOp]
  rw [elem32_perLane512_lanes32 _ _ _ hj]
  split
  · rw [elem32_elem128 _ _ _ (by omega), Nat.mod_eq_of_lt (elem_lt' _ _ _)]
  · rw [elem32_elem128 _ _ _ (by omega), Nat.mod_eq_of_lt (elem_lt' _ _ _)]

theorem elem32_permt2d (d idx src2 : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.evalOp .permt2 32 512 d idx src2) 32 j =
      let sel := elem idx 32 j % 32
      if sel < 16 then elem d 32 sel else elem src2 32 (sel - 16) := by
  dsimp only [ExecEVEX.evalOp]
  simp only [show 512 / 32 = 16 from rfl, show 2 * 16 = 32 from rfl]
  rw [elem_ofElems (by decide) hj]
  split <;> exact Nat.mod_eq_of_lt (elem_lt' _ _ _)

theorem elem64_permt2q (d idx src2 : Nat) {k : Nat} (hk : k < 8) :
    elem (ExecEVEX.evalOp .permt2 64 512 d idx src2) 64 k =
      let sel := elem idx 64 k % 16
      if sel < 8 then elem d 64 sel else elem src2 64 (sel - 8) := by
  dsimp only [ExecEVEX.evalOp]
  simp only [show 512 / 64 = 8 from rfl, show 2 * 8 = 16 from rfl]
  rw [elem_ofElems (by decide) hk]
  split <;> exact Nat.mod_eq_of_lt (elem_lt' _ _ _)

theorem elem32_permt2q (d idx src2 : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.evalOp .permt2 64 512 d idx src2) 32 j =
      let sel := elem idx 64 (j / 2) % 16
      if sel < 8 then elem d 32 (2 * sel + j % 2) else elem src2 32 (2 * (sel - 8) + j % 2) := by
  have hj2 : j = 2 * (j / 2) + j % 2 := by omega
  rw [hj2, ← elem32_elem64 _ (j / 2) (j % 2) (by omega), elem64_permt2q _ _ _ (by omega)]
  dsimp only
  simp only [show (2 * (j / 2) + j % 2) / 2 = j / 2 by omega,
             show (2 * (j / 2) + j % 2) % 2 = j % 2 by omega]
  split <;> rw [elem32_elem64 _ _ _ (by omega)]

theorem elem32_minu32 (old a b : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.evalOp (.pint (.minu 32)) 32 512 old a b) 32 j =
      min (elem a 32 j) (elem b 32 j) := by
  dsimp only [ExecEVEX.evalOp, ExecAVX.pintV, ExecAVX.countOp]
  simp only [Bool.false_eq_true, ↓reduceIte, ExecSSE.pintOp]
  rw [elem32_perLane512_lanes32 _ _ _ hj,
      elem32_elem128 _ _ _ (by omega), elem32_elem128 _ _ _ (by omega),
      show 4 * (j / 4) + j % 4 = j by omega]
  have h1 := elem_lt' a 32 j
  have h2 := elem_lt' b 32 j
  exact Nat.mod_eq_of_lt (by omega)

theorem elem32_merge_masked (s : State) (d k r : Nat) (hk : k ≠ 0) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.merge s 32 512 d k false r) 32 j =
      if ExecEVEX.kb s k j then elem r 32 j else elem (s.zmm d) 32 j := by
  unfold ExecEVEX.merge ExecEVEX.getZ
  simp only [hk, Bool.false_eq_true, ↓reduceIte, show 512 / 32 = 16 from rfl]
  rw [elem_ofElems (by decide) hj]
  split <;> exact Nat.mod_eq_of_lt (elem_lt' _ _ _)

end MldsaAvx512X86
