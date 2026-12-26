/-
Lanes of ZMM registers after the register writes of the Janus x86 model.
-/
import KeccakAvx.Lanes

namespace KeccakAvx
open Janus.Amd64
open Janus.Arm64 (elem ofElems)

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem split512 (v : Nat) :
    (v / 2 ^ 256 % 2 ^ 256) * 2 ^ 256 + ((v / 2 ^ 128 % 2 ^ 128) * 2 ^ 128 + v % 2 ^ 128) = v % 2 ^ 512 := by
  omega

theorem split256 (v : Nat) : (v / 2 ^ 128 % 2 ^ 128) * 2 ^ 128 + v % 2 ^ 128 = v % 2 ^ 256 := by
  omega

theorem zmm_setZ (s : State) (d v r : Nat) :
    (ExecEVEX.setZ s 512 d v).zmm r = if r = d then v % 2 ^ 512 else s.zmm r := by
  unfold ExecEVEX.setZ State.zmm State.ymm ymmJoin
  by_cases h : r = d
  · subst h; simp only [if_true, BitVec.toNat_ofNat, show (512:Nat) ≠ 128 by decide, if_false]
    omega
  · simp [h]

theorem lane_mod512 (v j : Nat) (hj : j < 8) : elem (v % 2 ^ 512) 64 j = elem v 64 j := by
  have := elem64_mod v 8 j
  simp only [hj, if_true] at this
  exact this

theorem lane_setZ (s : State) (d v r j : Nat) (hj : j < 8) :
    elem ((ExecEVEX.setZ s 512 d v).zmm r) 64 j = if r = d then elem v 64 j else elem (s.zmm r) 64 j := by
  rw [zmm_setZ]; split
  · exact lane_mod512 v j hj
  · rfl

theorem zmm_setVA (s : State) (l d v r : Nat) (hl : l = 128 ∨ l = 256) :
    (ExecAVX.setV s l d v).zmm r = if r = d then v % 2 ^ l else s.zmm r := by
  unfold ExecAVX.setV State.zmm State.ymm ymmJoin
  by_cases h : r = d
  · subst h
    rcases hl with hl | hl <;> subst hl <;> simp only [if_true, BitVec.toNat_ofNat] <;> simp <;> omega
  · simp [h]

theorem zmm_setVS (s : State) (l d v r : Nat) (hl : l = 128 ∨ l = 256) :
    (s.setV l d v).zmm r = if r = d then v % 2 ^ l else s.zmm r := by
  unfold State.setV State.setXmm State.setYmmHi State.setZmmHi State.zmm State.ymm ymmJoin
  by_cases h : r = d
  · subst h
    rcases hl with hl | hl <;> subst hl <;> simp only [if_true, BitVec.toNat_ofNat] <;> simp <;> omega
  · simp [h]

theorem lane_modl (v l j : Nat) (hl : l = 128 ∨ l = 256) :
    elem (v % 2 ^ l) 64 j = if j < l / 64 then elem v 64 j else 0 := by
  rcases hl with hl | hl <;> subst hl
  · exact elem64_mod v 2 j
  · exact elem64_mod v 4 j

theorem xmm_eq (s : State) (n : Nat) : (s.xmm n).toNat = s.zmm n % 2 ^ 128 := by
  unfold State.zmm State.ymm ymmJoin
  have := (s.xmm n).isLt
  omega

theorem ymm_eq (s : State) (n : Nat) : s.ymm n = s.zmm n % 2 ^ 256 := by
  unfold State.zmm State.ymm ymmJoin
  have := (s.xmm n).isLt
  have := (s.ymmHi n).isLt
  omega

theorem zmm_vzu (s : State) (r : Nat) :
    ({ s with ymmHi := fun i => if i < 16 then 0 else s.ymmHi i,
              zmmHi := fun i => if i < 16 then 0 else s.zmmHi i } : State).zmm r =
      if r < 16 then s.zmm r % 2 ^ 128 else s.zmm r := by
  unfold State.zmm State.ymm ymmJoin
  by_cases h : r < 16
  · simp only [h, if_true]; have := (s.xmm r).isLt; simp; omega
  · simp only [h, if_false]

/-! ## Lane lemmas for the vector operations -/

theorem elem_xor (a b e j : Nat) : elem (a ^^^ b) e j = elem a e j ^^^ elem b e j := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_elem, Nat.testBit_xor, Nat.testBit_xor, testBit_elem, testBit_elem]
  cases decide (i < e) <;> simp

theorem elem64_of256 (x q r : Nat) (hr : r < 4) : elem (elem x 256 q) 64 r = elem x 64 (4 * q + r) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_elem, testBit_elem, testBit_elem]
  by_cases hi : i < 64
  · simp only [hi, decide_true, Bool.true_and]
    rw [show 64 * (4 * q + r) + i = 256 * q + (64 * r + i) by omega]
    simp only [show 64 * r + i < 256 by omega, decide_true, Bool.true_and]
  · simp [hi]

theorem elem64_ofElems256 (n : Nat) (f : Nat → Nat) {j : Nat} (hj : j < 4 * n) :
    elem (ofElems 256 n f) 64 j = elem (f (j / 4)) 64 (j % 4) := by
  have h1 := elem64_of256 (ofElems 256 n f) (j / 4) (j % 4) (by omega)
  rw [show 4 * (j / 4) + j % 4 = j by omega] at h1
  rw [← h1, elem_ofElems' 256 (by decide) n f (by omega)]
  have := elem64_mod (f (j / 4)) 4 (j % 4)
  simp only [show j % 4 < 4 by omega, if_true] at this
  exact this

theorem lane64_32 (x q : Nat) : elem x 64 q = elem x 32 (2 * q) + 2 ^ 32 * elem x 32 (2 * q + 1) := by
  unfold elem
  rw [show 32 * (2 * q + 1) = 64 * q + 32 by omega, show 32 * (2 * q) = 64 * q by omega, Nat.pow_add,
    ← Nat.div_div_eq_div_mul]
  generalize x / 2 ^ (64 * q) = z
  omega

theorem lane64_ofElems32 (h : Nat → Nat) {q : Nat} (hq : q < 2) :
    elem (ofElems 32 4 h) 64 q = h (2 * q) % 2 ^ 32 + 2 ^ 32 * (h (2 * q + 1) % 2 ^ 32) := by
  rw [lane64_32, elem_ofElems' 32 (by decide) 4 h (by omega), elem_ofElems' 32 (by decide) 4 h (by omega)]

theorem elem32_lt (x i : Nat) : elem x 32 i % 2 ^ 32 = elem x 32 i := Nat.mod_eq_of_lt (elem_lt _ _ _)

/-- One 128-bit lane of blendps with dword-pair-uniform immediate bits. -/
theorem blend128 (a b imm q : Nat) (hq : q < 2)
    (hu : (imm / 2 ^ (2 * q) % 2 = 1) ↔ (imm / 2 ^ (2 * q + 1) % 2 = 1)) :
    elem (ExecSSE.pimmOp .blendps a b imm) 64 q =
      if imm / 2 ^ (2 * q) % 2 = 1 then elem b 64 q else elem a 64 q := by
  simp only [ExecSSE.pimmOp, ExecSSE.lanes, show 128 / 32 = 4 from rfl]
  rw [lane64_ofElems32 _ hq]
  by_cases h : imm / 2 ^ (2 * q) % 2 = 1
  · have h' := hu.1 h
    simp only [h, h', if_true, elem32_lt]
    rw [lane64_32 b q]
  · have h' : ¬ (imm / 2 ^ (2 * q + 1) % 2 = 1) := fun x => h (hu.2 x)
    simp only [h, h', if_false, elem32_lt]
    rw [lane64_32 a q]

/-- The 64-bit lanes of the 512-bit four-lane shuffle. -/
theorem lane_shuf128 (a b imm j : Nat) (hj : j < 8) :
    elem (ExecEVEX.evalOp (.shuf128 imm) 64 512 0 a b) 64 j =
      if j / 2 < 2 then elem a 64 (imm / 4 ^ (j / 2) % 4 * 2 + j % 2)
      else elem b 64 (imm / 4 ^ (j / 2) % 4 * 2 + j % 2) := by
  simp only [ExecEVEX.evalOp, show 512 / 128 = 4 from rfl, if_true, show 4 / 2 = 2 from rfl]
  rw [elem64_ofElems128 4 _ (by omega)]
  have h4 : ∀ q : Nat, (2 : Nat) ^ (2 * q) = 4 ^ q := fun q => by rw [Nat.pow_mul]
  rw [h4]
  split
  · rw [elem64_of128 _ _ _ (by omega)]
    have : imm / 4 ^ (j / 2) % 2 ^ 2 < 4 := Nat.mod_lt _ (by decide)
    rw [show 2 * (imm / 4 ^ (j / 2) % 2 ^ 2) + j % 2 = imm / 4 ^ (j / 2) % 4 * 2 + j % 2 by
      rw [show (2 : Nat) ^ 2 = 4 from rfl]; omega]
  · rw [elem64_of128 _ _ _ (by omega)]
    rw [show 2 * (imm / 4 ^ (j / 2) % 2 ^ 2) + j % 2 = imm / 4 ^ (j / 2) % 4 * 2 + j % 2 by
      rw [show (2 : Nat) ^ 2 = 4 from rfl]; omega]

/-! ## Memory -/

open Janus.Arm64.Memory in
theorem elem_readLE64 (m : Memory) (a j : Nat) (hj : j < 8) :
    elem (m.readLE a 64) 64 j = m.readLE (a + 8 * j) 8 := by
  unfold elem
  rw [show (2 : Nat) ^ (64 * j) = 256 ^ (8 * j) by rw [Nat.pow_mul, Nat.pow_mul],
    readLE_div _ _ _ _ (by omega), show (2 : Nat) ^ 64 = 256 ^ 8 from rfl, readLE_mod _ _ _ _ (by omega)]

end KeccakAvx
