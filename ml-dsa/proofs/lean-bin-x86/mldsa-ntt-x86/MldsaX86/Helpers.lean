/-
Shared fetch, decode, register, flag, and step transition helpers for the 6 ML-DSA ELF kernels.
-/
import MldsaX86.Code
import MldsaX86.Spec
import MldsaX86.Decodes
import Janus.Amd64.Run
import Janus.Arm64.MemoryLemmas

namespace MldsaX86
open Janus.Amd64
open Janus.Arm64.Memory

theorem step_of_decode {w : List Nat} {i : Instr} {n : Nat} {s : State}
    (h : decode w = some (i, n)) :
    Janus.Amd64.step w s = exec i n s := by
  simp [Janus.Amd64.step, h]

theorem stub_none (a : Nat) : program.stubAt a = none := rfl

theorem putReg_64 (s : State) (r : Nat) (v : BitVec 64) :
    s.putReg 64 r v = s.setReg r v := by
  simp [State.putReg, State.setReg, BitVec.setWidth_eq]

theorem putReg_32 (s : State) (r : Nat) (v : BitVec 32) :
    s.putReg 32 r v = s.setReg r (v.setWidth 64) := by
  simp [State.putReg, State.setReg]

theorem setWidth_32_setWidth_64 (x : BitVec 32) :
    (x.setWidth 64).setWidth 32 = x := by
  ext i hi; simp

theorem setWidth_8_setWidth_64 (x : BitVec 32) :
    (x.setWidth 64).setWidth 8 = x.setWidth 8 := by
  ext i hi; simp

theorem setWidth_32_add_64 (a b : BitVec 64) :
    (a + b).setWidth 32 = a.setWidth 32 + b.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, Nat.add_mod]

theorem bv32_xor_self (x : BitVec 32) : x ^^^ x = 0#32 := by
  ext i; simp

theorem setWidth_8_64_32_8 (b : BitVec 8) : ((b.setWidth 32).setWidth 64).setWidth 8 = b := by
  ext i hi; simp

/-- Collapse a ctutils red-zone store/reload barrier (`setcc`/`movzbl`/`test`) back to its predicate. -/
theorem ct_barrier_eq_zero (P : Prop) [Decidable P] :
    (BitVec.ofNat 8 ((if P then 1#8 else 0#8).toNat % 256) = 0#8) ↔ ¬ P := by
  by_cases h : P <;> simp [h]

theorem ct_barrier_inv_eq_zero (P : Prop) [Decidable P] :
    (BitVec.ofNat 8 ((if P then 0#8 else 1#8).toNat % 256) = 0#8) ↔ P := by
  by_cases h : P <;> simp [h]

theorem ite_not_eq {α : Type _} (P : Prop) [Decidable P] (a b : α) :
    (if ¬ P then a else b) = (if P then b else a) := by
  by_cases h : P <;> simp [h]

theorem reg_toNat_mod_eq {r : BitVec 64} {x : BitVec 32} (hx : r.setWidth 32 = x) :
    r.toNat % 4294967296 = x.toNat := by
  simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat hx

theorem bv8_and_1_eq_zero_iff (h : BitVec 32) :
    (h.setWidth 8 &&& 1#8 = 0#8) ↔ (h &&& 1#32 = 0#32) := by
  have h1 : (h.setWidth 8 &&& 1#8).toNat = h.toNat % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      show 1 % 2 ^ 8 = 1 from rfl, Nat.and_one_is_mod]
    omega
  have h2 : (h &&& 1#32).toNat = h.toNat % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat,
      show 1 % 2 ^ 32 = 1 from rfl, Nat.and_one_is_mod]
  constructor <;> intro heq <;> apply BitVec.eq_of_toNat_eq
  · have := congrArg BitVec.toNat heq; rw [h1] at this; rw [h2]; simpa using this
  · have := congrArg BitVec.toNat heq; rw [h2] at this; rw [h1]; simpa using this

theorem sp_add_neg1 {SP : Nat} (hlo : 2 ≤ SP) (hhi : SP < 2 ^ 64) :
    (BitVec.ofNat 64 SP + BitVec.ofNat 64 0xffffffffffffffff).toNat = SP - 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem sp_add_neg2 {SP : Nat} (hlo : 2 ≤ SP) (hhi : SP < 2 ^ 64) :
    (BitVec.ofNat 64 SP + BitVec.ofNat 64 0xfffffffffffffffe).toNat = SP - 2 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem sp_add_neg_k {SP k : Nat} (hk : 1 ≤ k) (hlo : k ≤ SP) (hhi : SP < 2 ^ 64) :
    (BitVec.ofNat 64 SP + BitVec.ofNat 64 (2 ^ 64 - k)).toNat = SP - k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem code_butterfly_length : code_butterfly.length = 73 := by decide +kernel
theorem code_highBits44_length : code_highBits44.length = 35 := by decide +kernel
theorem code_highBits6587_length : code_highBits6587.length = 25 := by decide +kernel
theorem code_useHint44_length : code_useHint44.length = 90 := by decide +kernel
theorem code_useHint6587_length : code_useHint6587.length = 82 := by decide +kernel
theorem code_modPlusMinus_length : code_modPlusMinus.length = 95 := by decide +kernel
theorem code_power2round_length : code_power2round.length = 122 := by decide +kernel
theorem code_normReaches_length : code_normReaches.length = 17 := by decide +kernel
theorem code_elemInfinityNorm_length : code_elemInfinityNorm.length = 34 := by decide +kernel
theorem code_elemDecompose44_length : code_elemDecompose44.length = 346 := by decide +kernel
theorem code_elemDecompose6587_length : code_elemDecompose6587.length = 340 := by decide +kernel

theorem fetch_butterfly {off : Nat} (hoff : off < codeLen_butterfly) :
    program.fetch (base_butterfly + off) = some (window_butterfly off) := by
  simp only [program, Program.fetch, Program.fetchIn, base_butterfly,
    codeLen_butterfly, window_butterfly] at hoff ⊢
  have hlen0 := code_butterfly_length
  have hle : 0x201310 ≤ 0x201310 + off := Nat.le_add_right _ _
  have hlt : 0x201310 + off < 0x201310 + code_butterfly.length := by omega
  simp [hle, hlt]

theorem fetch_highBits44 {off : Nat} (hoff : off < codeLen_highBits44) :
    program.fetch (base_highBits44 + off) = some (window_highBits44 off) := by
  simp only [program, Program.fetch, Program.fetchIn, base_butterfly, base_highBits44,
    codeLen_highBits44, window_highBits44] at hoff ⊢
  have hlen0 := code_butterfly_length
  have hlen1 := code_highBits44_length
  have hmiss0 : ¬(0x201310 ≤ 0x201650 + off ∧ 0x201650 + off < 0x201310 + code_butterfly.length) := by omega
  have hle : 0x201650 ≤ 0x201650 + off := Nat.le_add_right _ _
  have hlt : 0x201650 + off < 0x201650 + code_highBits44.length := by omega
  simp [hmiss0, hle, hlt]

theorem fetch_highBits6587 {off : Nat} (hoff : off < codeLen_highBits6587) :
    program.fetch (base_highBits6587 + off) = some (window_highBits6587 off) := by
  simp only [program, Program.fetch, Program.fetchIn, base_butterfly, base_highBits44, base_highBits6587,
    codeLen_highBits6587, window_highBits6587] at hoff ⊢
  have hlen0 := code_butterfly_length
  have hlen1 := code_highBits44_length
  have hlen2 := code_highBits6587_length
  have hmiss0 : ¬(0x201310 ≤ 0x201680 + off ∧ 0x201680 + off < 0x201310 + code_butterfly.length) := by omega
  have hmiss1 : ¬(0x201650 ≤ 0x201680 + off ∧ 0x201680 + off < 0x201650 + code_highBits44.length) := by omega
  have hle : 0x201680 ≤ 0x201680 + off := Nat.le_add_right _ _
  have hlt : 0x201680 + off < 0x201680 + code_highBits6587.length := by omega
  simp [hmiss0, hmiss1, hle, hlt]

theorem fetch_useHint44 {off : Nat} (hoff : off < codeLen_useHint44) :
    program.fetch (base_useHint44 + off) = some (window_useHint44 off) := by
  simp only [program, Program.fetch, Program.fetchIn, base_butterfly, base_highBits44, base_highBits6587, base_useHint44,
    codeLen_useHint44, window_useHint44] at hoff ⊢
  have hlen0 := code_butterfly_length
  have hlen1 := code_highBits44_length
  have hlen2 := code_highBits6587_length
  have hlen3 := code_useHint44_length
  have hmiss0 : ¬(0x201310 ≤ 0x201860 + off ∧ 0x201860 + off < 0x201310 + code_butterfly.length) := by omega
  have hmiss1 : ¬(0x201650 ≤ 0x201860 + off ∧ 0x201860 + off < 0x201650 + code_highBits44.length) := by omega
  have hmiss2 : ¬(0x201680 ≤ 0x201860 + off ∧ 0x201860 + off < 0x201680 + code_highBits6587.length) := by omega
  have hle : 0x201860 ≤ 0x201860 + off := Nat.le_add_right _ _
  have hlt : 0x201860 + off < 0x201860 + code_useHint44.length := by omega
  simp [hmiss0, hmiss1, hmiss2, hle, hlt]

theorem fetch_useHint6587 {off : Nat} (hoff : off < codeLen_useHint6587) :
    program.fetch (base_useHint6587 + off) = some (window_useHint6587 off) := by
  simp only [program, Program.fetch, Program.fetchIn, base_butterfly, base_highBits44, base_highBits6587, base_useHint44, base_useHint6587,
    codeLen_useHint6587, window_useHint6587] at hoff ⊢
  have hlen0 := code_butterfly_length
  have hlen1 := code_highBits44_length
  have hlen2 := code_highBits6587_length
  have hlen3 := code_useHint44_length
  have hlen4 := code_useHint6587_length
  have hmiss0 : ¬(0x201310 ≤ 0x2018c0 + off ∧ 0x2018c0 + off < 0x201310 + code_butterfly.length) := by omega
  have hmiss1 : ¬(0x201650 ≤ 0x2018c0 + off ∧ 0x2018c0 + off < 0x201650 + code_highBits44.length) := by omega
  have hmiss2 : ¬(0x201680 ≤ 0x2018c0 + off ∧ 0x2018c0 + off < 0x201680 + code_highBits6587.length) := by omega
  have hmiss3 : ¬(0x201860 ≤ 0x2018c0 + off ∧ 0x2018c0 + off < 0x201860 + code_useHint44.length) := by omega
  have hle : 0x2018c0 ≤ 0x2018c0 + off := Nat.le_add_right _ _
  have hlt : 0x2018c0 + off < 0x2018c0 + code_useHint6587.length := by omega
  simp [hmiss0, hmiss1, hmiss2, hmiss3, hle, hlt]

theorem fetch_modPlusMinus {off : Nat} (hoff : off < codeLen_modPlusMinus) :
    program.fetch (base_modPlusMinus + off) = some (window_modPlusMinus off) := by
  simp only [program, Program.fetch, Program.fetchIn, base_butterfly, base_highBits44, base_highBits6587, base_useHint44, base_useHint6587, base_modPlusMinus,
    codeLen_modPlusMinus, window_modPlusMinus] at hoff ⊢
  have hlen0 := code_butterfly_length
  have hlen1 := code_highBits44_length
  have hlen2 := code_highBits6587_length
  have hlen3 := code_useHint44_length
  have hlen4 := code_useHint6587_length
  have hlen5 := code_modPlusMinus_length
  have hmiss0 : ¬(0x201310 ≤ 0x2016a0 + off ∧ 0x2016a0 + off < 0x201310 + code_butterfly.length) := by omega
  have hmiss1 : ¬(0x201650 ≤ 0x2016a0 + off ∧ 0x2016a0 + off < 0x201650 + code_highBits44.length) := by omega
  have hmiss2 : ¬(0x201680 ≤ 0x2016a0 + off ∧ 0x2016a0 + off < 0x201680 + code_highBits6587.length) := by omega
  have hmiss3 : ¬(0x201860 ≤ 0x2016a0 + off ∧ 0x2016a0 + off < 0x201860 + code_useHint44.length) := by omega
  have hmiss4 : ¬(0x2018c0 ≤ 0x2016a0 + off ∧ 0x2016a0 + off < 0x2018c0 + code_useHint6587.length) := by omega
  have hle : 0x2016a0 ≤ 0x2016a0 + off := Nat.le_add_right _ _
  have hlt : 0x2016a0 + off < 0x2016a0 + code_modPlusMinus.length := by omega
  simp [hmiss0, hmiss1, hmiss2, hmiss3, hmiss4, hle, hlt]

theorem fetch_power2round {off : Nat} (hoff : off < codeLen_power2round) :
    program.fetch (base_power2round + off) = some (window_power2round off) := by
  simp only [program, Program.fetch, Program.fetchIn, base_butterfly, base_highBits44, base_highBits6587, base_useHint44, base_useHint6587, base_modPlusMinus, base_power2round,
    codeLen_power2round, window_power2round] at hoff ⊢
  have hlen0 := code_butterfly_length
  have hlen1 := code_highBits44_length
  have hlen2 := code_highBits6587_length
  have hlen3 := code_useHint44_length
  have hlen4 := code_useHint6587_length
  have hlen5 := code_modPlusMinus_length
  have hlen6 := code_power2round_length
  have hmiss0 : ¬(0x201310 ≤ 0x2017e0 + off ∧ 0x2017e0 + off < 0x201310 + code_butterfly.length) := by omega
  have hmiss1 : ¬(0x201650 ≤ 0x2017e0 + off ∧ 0x2017e0 + off < 0x201650 + code_highBits44.length) := by omega
  have hmiss2 : ¬(0x201680 ≤ 0x2017e0 + off ∧ 0x2017e0 + off < 0x201680 + code_highBits6587.length) := by omega
  have hmiss3 : ¬(0x201860 ≤ 0x2017e0 + off ∧ 0x2017e0 + off < 0x201860 + code_useHint44.length) := by omega
  have hmiss4 : ¬(0x2018c0 ≤ 0x2017e0 + off ∧ 0x2017e0 + off < 0x2018c0 + code_useHint6587.length) := by omega
  have hmiss5 : ¬(0x2016a0 ≤ 0x2017e0 + off ∧ 0x2017e0 + off < 0x2016a0 + code_modPlusMinus.length) := by omega
  have hle : 0x2017e0 ≤ 0x2017e0 + off := Nat.le_add_right _ _
  have hlt : 0x2017e0 + off < 0x2017e0 + code_power2round.length := by omega
  simp [hmiss0, hmiss1, hmiss2, hmiss3, hmiss4, hmiss5, hle, hlt]

theorem fetch_normReaches {off : Nat} (hoff : off < codeLen_normReaches) :
    program.fetch (base_normReaches + off) = some (window_normReaches off) := by
  simp only [program, Program.fetch, Program.fetchIn, base_butterfly, base_highBits44, base_highBits6587, base_useHint44, base_useHint6587, base_modPlusMinus, base_power2round, base_normReaches,
    codeLen_normReaches, window_normReaches] at hoff ⊢
  have hlen0 := code_butterfly_length
  have hlen1 := code_highBits44_length
  have hlen2 := code_highBits6587_length
  have hlen3 := code_useHint44_length
  have hlen4 := code_useHint6587_length
  have hlen5 := code_modPlusMinus_length
  have hlen6 := code_power2round_length
  have hlen7 := code_normReaches_length
  have hmiss0 : ¬(0x201310 ≤ 0x201700 + off ∧ 0x201700 + off < 0x201310 + code_butterfly.length) := by omega
  have hmiss1 : ¬(0x201650 ≤ 0x201700 + off ∧ 0x201700 + off < 0x201650 + code_highBits44.length) := by omega
  have hmiss2 : ¬(0x201680 ≤ 0x201700 + off ∧ 0x201700 + off < 0x201680 + code_highBits6587.length) := by omega
  have hmiss3 : ¬(0x201860 ≤ 0x201700 + off ∧ 0x201700 + off < 0x201860 + code_useHint44.length) := by omega
  have hmiss4 : ¬(0x2018c0 ≤ 0x201700 + off ∧ 0x201700 + off < 0x2018c0 + code_useHint6587.length) := by omega
  have hmiss5 : ¬(0x2016a0 ≤ 0x201700 + off ∧ 0x201700 + off < 0x2016a0 + code_modPlusMinus.length) := by omega
  have hmiss6 : ¬(0x2017e0 ≤ 0x201700 + off ∧ 0x201700 + off < 0x2017e0 + code_power2round.length) := by omega
  have hle : 0x201700 ≤ 0x201700 + off := Nat.le_add_right _ _
  have hlt : 0x201700 + off < 0x201700 + code_normReaches.length := by omega
  simp [hmiss0, hmiss1, hmiss2, hmiss3, hmiss4, hmiss5, hmiss6, hle, hlt]

theorem fetch_elemInfinityNorm {off : Nat} (hoff : off < codeLen_elemInfinityNorm) :
    program.fetch (base_elemInfinityNorm + off) = some (window_elemInfinityNorm off) := by
  simp only [program, Program.fetch, Program.fetchIn, base_butterfly, base_highBits44, base_highBits6587, base_useHint44, base_useHint6587, base_modPlusMinus, base_power2round, base_normReaches, base_elemInfinityNorm,
    codeLen_elemInfinityNorm, window_elemInfinityNorm] at hoff ⊢
  have hlen0 := code_butterfly_length
  have hlen1 := code_highBits44_length
  have hlen2 := code_highBits6587_length
  have hlen3 := code_useHint44_length
  have hlen4 := code_useHint6587_length
  have hlen5 := code_modPlusMinus_length
  have hlen6 := code_power2round_length
  have hlen7 := code_normReaches_length
  have hlen8 := code_elemInfinityNorm_length
  have hmiss0 : ¬(0x201310 ≤ 0x201620 + off ∧ 0x201620 + off < 0x201310 + code_butterfly.length) := by omega
  have hmiss1 : ¬(0x201650 ≤ 0x201620 + off ∧ 0x201620 + off < 0x201650 + code_highBits44.length) := by omega
  have hmiss2 : ¬(0x201680 ≤ 0x201620 + off ∧ 0x201620 + off < 0x201680 + code_highBits6587.length) := by omega
  have hmiss3 : ¬(0x201860 ≤ 0x201620 + off ∧ 0x201620 + off < 0x201860 + code_useHint44.length) := by omega
  have hmiss4 : ¬(0x2018c0 ≤ 0x201620 + off ∧ 0x201620 + off < 0x2018c0 + code_useHint6587.length) := by omega
  have hmiss5 : ¬(0x2016a0 ≤ 0x201620 + off ∧ 0x201620 + off < 0x2016a0 + code_modPlusMinus.length) := by omega
  have hmiss6 : ¬(0x2017e0 ≤ 0x201620 + off ∧ 0x201620 + off < 0x2017e0 + code_power2round.length) := by omega
  have hmiss7 : ¬(0x201700 ≤ 0x201620 + off ∧ 0x201620 + off < 0x201700 + code_normReaches.length) := by omega
  have hle : 0x201620 ≤ 0x201620 + off := Nat.le_add_right _ _
  have hlt : 0x201620 + off < 0x201620 + code_elemInfinityNorm.length := by omega
  simp [hmiss0, hmiss1, hmiss2, hmiss3, hmiss4, hmiss5, hmiss6, hmiss7, hle, hlt]

theorem fetch_elemDecompose44 {off : Nat} (hoff : off < codeLen_elemDecompose44) :
    program.fetch (base_elemDecompose44 + off) = some (window_elemDecompose44 off) := by
  simp only [program, Program.fetch, Program.fetchIn, base_butterfly, base_highBits44, base_highBits6587, base_useHint44, base_useHint6587, base_modPlusMinus, base_power2round, base_normReaches, base_elemInfinityNorm, base_elemDecompose44,
    codeLen_elemDecompose44, window_elemDecompose44] at hoff ⊢
  have hlen0 := code_butterfly_length
  have hlen1 := code_highBits44_length
  have hlen2 := code_highBits6587_length
  have hlen3 := code_useHint44_length
  have hlen4 := code_useHint6587_length
  have hlen5 := code_modPlusMinus_length
  have hlen6 := code_power2round_length
  have hlen7 := code_normReaches_length
  have hlen8 := code_elemInfinityNorm_length
  have hlen9 := code_elemDecompose44_length
  have hmiss0 : ¬(0x201310 ≤ 0x201360 + off ∧ 0x201360 + off < 0x201310 + code_butterfly.length) := by omega
  have hmiss1 : ¬(0x201650 ≤ 0x201360 + off ∧ 0x201360 + off < 0x201650 + code_highBits44.length) := by omega
  have hmiss2 : ¬(0x201680 ≤ 0x201360 + off ∧ 0x201360 + off < 0x201680 + code_highBits6587.length) := by omega
  have hmiss3 : ¬(0x201860 ≤ 0x201360 + off ∧ 0x201360 + off < 0x201860 + code_useHint44.length) := by omega
  have hmiss4 : ¬(0x2018c0 ≤ 0x201360 + off ∧ 0x201360 + off < 0x2018c0 + code_useHint6587.length) := by omega
  have hmiss5 : ¬(0x2016a0 ≤ 0x201360 + off ∧ 0x201360 + off < 0x2016a0 + code_modPlusMinus.length) := by omega
  have hmiss6 : ¬(0x2017e0 ≤ 0x201360 + off ∧ 0x201360 + off < 0x2017e0 + code_power2round.length) := by omega
  have hmiss7 : ¬(0x201700 ≤ 0x201360 + off ∧ 0x201360 + off < 0x201700 + code_normReaches.length) := by omega
  have hmiss8 : ¬(0x201620 ≤ 0x201360 + off ∧ 0x201360 + off < 0x201620 + code_elemInfinityNorm.length) := by omega
  have hle : 0x201360 ≤ 0x201360 + off := Nat.le_add_right _ _
  have hlt : 0x201360 + off < 0x201360 + code_elemDecompose44.length := by omega
  simp [hmiss0, hmiss1, hmiss2, hmiss3, hmiss4, hmiss5, hmiss6, hmiss7, hmiss8, hle, hlt]

theorem fetch_elemDecompose6587 {off : Nat} (hoff : off < codeLen_elemDecompose6587) :
    program.fetch (base_elemDecompose6587 + off) = some (window_elemDecompose6587 off) := by
  simp only [program, Program.fetch, Program.fetchIn, base_butterfly, base_highBits44, base_highBits6587, base_useHint44, base_useHint6587, base_modPlusMinus, base_power2round, base_normReaches, base_elemInfinityNorm, base_elemDecompose44, base_elemDecompose6587,
    codeLen_elemDecompose6587, window_elemDecompose6587] at hoff ⊢
  have hlen0 := code_butterfly_length
  have hlen1 := code_highBits44_length
  have hlen2 := code_highBits6587_length
  have hlen3 := code_useHint44_length
  have hlen4 := code_useHint6587_length
  have hlen5 := code_modPlusMinus_length
  have hlen6 := code_power2round_length
  have hlen7 := code_normReaches_length
  have hlen8 := code_elemInfinityNorm_length
  have hlen9 := code_elemDecompose44_length
  have hlen10 := code_elemDecompose6587_length
  have hmiss0 : ¬(0x201310 ≤ 0x2014c0 + off ∧ 0x2014c0 + off < 0x201310 + code_butterfly.length) := by omega
  have hmiss1 : ¬(0x201650 ≤ 0x2014c0 + off ∧ 0x2014c0 + off < 0x201650 + code_highBits44.length) := by omega
  have hmiss2 : ¬(0x201680 ≤ 0x2014c0 + off ∧ 0x2014c0 + off < 0x201680 + code_highBits6587.length) := by omega
  have hmiss3 : ¬(0x201860 ≤ 0x2014c0 + off ∧ 0x2014c0 + off < 0x201860 + code_useHint44.length) := by omega
  have hmiss4 : ¬(0x2018c0 ≤ 0x2014c0 + off ∧ 0x2014c0 + off < 0x2018c0 + code_useHint6587.length) := by omega
  have hmiss5 : ¬(0x2016a0 ≤ 0x2014c0 + off ∧ 0x2014c0 + off < 0x2016a0 + code_modPlusMinus.length) := by omega
  have hmiss6 : ¬(0x2017e0 ≤ 0x2014c0 + off ∧ 0x2014c0 + off < 0x2017e0 + code_power2round.length) := by omega
  have hmiss7 : ¬(0x201700 ≤ 0x2014c0 + off ∧ 0x2014c0 + off < 0x201700 + code_normReaches.length) := by omega
  have hmiss8 : ¬(0x201620 ≤ 0x2014c0 + off ∧ 0x2014c0 + off < 0x201620 + code_elemInfinityNorm.length) := by omega
  have hmiss9 : ¬(0x201360 ≤ 0x2014c0 + off ∧ 0x2014c0 + off < 0x201360 + code_elemDecompose44.length) := by omega
  have hle : 0x2014c0 ≤ 0x2014c0 + off := Nat.le_add_right _ _
  have hlt : 0x2014c0 + off < 0x2014c0 + code_elemDecompose6587.length := by omega
  simp [hmiss0, hmiss1, hmiss2, hmiss3, hmiss4, hmiss5, hmiss6, hmiss7, hmiss8, hmiss9, hle, hlt]

theorem rip_toNat_gen {b off : Nat} (hb : b + off < 2 ^ 64) :
    (BitVec.ofNat 64 (b + off)).toNat = b + off := by
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt hb

theorem rip_ne_exit_gen {b off : Nat} (hbpos : 0 < b) (hb : b + off < 2 ^ 64) :
    (BitVec.ofNat 64 (b + off)).toNat ≠ program.exitAddr := by
  rw [rip_toNat_gen hb]; simp only [program]; omega

/-- Generic register+flags step transition for any kernel segment. -/
theorem run_step_reg_flags {n b off len dst : Nat} {w : List Nat} {s : State} {val : BitVec 64}
    {f : Flags}
    (hbpos : 0 < b) (hb : b + off < 2 ^ 64)
    (hfetch : program.fetch (b + off) = some w)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hstep : Janus.Amd64.step w s =
      .ok (((s.setReg dst val).setFlags f).setRip (BitVec.ofNat 64 (b + (off + len))))) :
    ∃ s', program.run (n + 1) s = program.run n s' ∧
      s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧
      s'.mem = s.mem ∧
      s'.flags = f ∧
      s'.regs = fun i => if i = dst then val else s.regs i := by
  refine ⟨((s.setReg dst val).setFlags f).setRip (BitVec.ofNat 64 (b + (off + len))), ?_, rfl, rfl, rfl, rfl⟩
  exact Program.run_succ_step
    (by rw [hrip]; exact rip_ne_exit_gen hbpos hb)
    (stub_none _)
    (by rw [hrip, rip_toNat_gen hb]; exact hfetch)
    hstep

/-- Generic register-only (no flags modified) step transition. -/
theorem run_step_reg_noflags {n b off len dst : Nat} {w : List Nat} {s : State} {val : BitVec 64}
    (hbpos : 0 < b) (hb : b + off < 2 ^ 64)
    (hfetch : program.fetch (b + off) = some w)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hstep : Janus.Amd64.step w s =
      .ok ((s.setReg dst val).setRip (BitVec.ofNat 64 (b + (off + len))))) :
    ∃ s', program.run (n + 1) s = program.run n s' ∧
      s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧
      s'.mem = s.mem ∧
      s'.flags = s.flags ∧
      s'.regs = fun i => if i = dst then val else s.regs i := by
  refine ⟨(s.setReg dst val).setRip (BitVec.ofNat 64 (b + (off + len))), ?_, rfl, rfl, rfl, rfl⟩
  exact Program.run_succ_step
    (by rw [hrip]; exact rip_ne_exit_gen hbpos hb)
    (stub_none _)
    (by rw [hrip, rip_toNat_gen hb]; exact hfetch)
    hstep

/-- Generic flags-only (CMP, TEST) step transition. -/
theorem run_step_flags_only {n b off len : Nat} {w : List Nat} {s : State} {f : Flags}
    (hbpos : 0 < b) (hb : b + off < 2 ^ 64)
    (hfetch : program.fetch (b + off) = some w)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hstep : Janus.Amd64.step w s =
      .ok ((s.setFlags f).setRip (BitVec.ofNat 64 (b + (off + len))))) :
    ∃ s', program.run (n + 1) s = program.run n s' ∧
      s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧
      s'.mem = s.mem ∧
      s'.flags = f ∧
      s'.regs = s.regs := by
  refine ⟨(s.setFlags f).setRip (BitVec.ofNat 64 (b + (off + len))), ?_, rfl, rfl, rfl, rfl⟩
  exact Program.run_succ_step
    (by rw [hrip]; exact rip_ne_exit_gen hbpos hb)
    (stub_none _)
    (by rw [hrip, rip_toNat_gen hb]; exact hfetch)
    hstep

/-- Generic RET 0 + exit termination step for any kernel. -/
theorem run_ret_exit {b off SP : Nat} {w : List Nat} {s : State}
    (hbpos : 0 < b) (hb : b + off < 2 ^ 64)
    (hfetch : program.fetch (b + off) = some w)
    (hdec : decode w = some (.ret 0, 1))
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hSP : s.regs 4 = BitVec.ofNat 64 SP)
    (hSPbound : SP + 8 ≤ 2 ^ 48)
    (hSPacc : s.mem.accessible SP 8 false = true)
    (hra : s.mem.readLE SP 8 = 0) :
    let s1 := (s.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0)
    program.run 2 s = .ok (.returned s1) := by
  intro s1
  have hSPmod : (BitVec.ofNat 64 SP).toNat = SP := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hSPadd : BitVec.ofNat 64 SP + BitVec.ofNat 64 (8 + 0) = BitVec.ofNat 64 (SP + 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, hSPmod]
    simp only [BitVec.toNat_ofNat]
  have hs : Janus.Amd64.step w s = .ok s1 := by
    rw [step_of_decode hdec]
    simp only [exec, load, branchTo, hSP, hSPmod, hSPacc, hra, hSPadd,
      BitVec.toNat_ofNat, ite_true]
    rfl
  have hr1 : program.run 2 s = program.run 1 s1 :=
    Program.run_succ_step (by rw [hrip]; exact rip_ne_exit_gen hbpos hb) (stub_none _)
      (by rw [hrip, rip_toNat_gen hb]; exact hfetch) hs
  have hr2 : program.run 1 s1 = .ok (.returned s1) :=
    Program.run_succ_exit (by simp [s1, State.setRip, program])
  rw [hr1, hr2]

end MldsaX86
