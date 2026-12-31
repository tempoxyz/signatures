/-
Binary-level functional correctness and coupled live `execTrace` constant-time non-interference
proofs for live-linked `mldsa_transpose_8x8_avx512` (AVX-512F 8×8 `u64` lane-slice transpose
from `ml-dsa/src/sampling/parallel.rs`, 274 bytes at `0x204ef0`, 42 instructions).
-/
import MldsaAvx512X86.Code
import MldsaAvx512X86.Decodes
import MldsaAvx512X86.Spec
import MldsaAvx512X86.Lanes
import MldsaAvx512X86.CtTrace
import MldsaAvx512X86.EvexStep
import Janus.Amd64.Run
import Janus.Arm64.MemoryLemmas

namespace MldsaAvx512X86
open Janus.Amd64
open Janus.Arm64 (elem ofElems)
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1024

/-- Exact secret-independent side-channel trace of `mldsa_transpose_8x8_avx512`:
    8 × 64-byte reads from `Pin`, 24 register-only EVEX shuffle/unpack ops,
    8 × 64-byte writes to `Pout`, `vzeroupper`, and 8-byte return-address read at `SP`. -/
def transpose8x8ExpectedTrace (Pin Pout SP : Nat) : List StepObs := [
  { rip := baseTrans + 0,   mem := [.read (Pin + 0) 64] },
  { rip := baseTrans + 6,   mem := [.read (Pin + 64) 64] },
  { rip := baseTrans + 13,  mem := [.read (Pin + 128) 64] },
  { rip := baseTrans + 20,  mem := [.read (Pin + 192) 64] },
  { rip := baseTrans + 27,  mem := [.read (Pin + 256) 64] },
  { rip := baseTrans + 34,  mem := [.read (Pin + 320) 64] },
  { rip := baseTrans + 41,  mem := [.read (Pin + 384) 64] },
  { rip := baseTrans + 48,  mem := [.read (Pin + 448) 64] },
  { rip := baseTrans + 55,  mem := [] },
  { rip := baseTrans + 61,  mem := [] },
  { rip := baseTrans + 67,  mem := [] },
  { rip := baseTrans + 73,  mem := [] },
  { rip := baseTrans + 79,  mem := [] },
  { rip := baseTrans + 85,  mem := [] },
  { rip := baseTrans + 91,  mem := [] },
  { rip := baseTrans + 97,  mem := [] },
  { rip := baseTrans + 103, mem := [] },
  { rip := baseTrans + 110, mem := [] },
  { rip := baseTrans + 117, mem := [] },
  { rip := baseTrans + 124, mem := [] },
  { rip := baseTrans + 131, mem := [] },
  { rip := baseTrans + 138, mem := [] },
  { rip := baseTrans + 145, mem := [] },
  { rip := baseTrans + 152, mem := [] },
  { rip := baseTrans + 159, mem := [] },
  { rip := baseTrans + 166, mem := [] },
  { rip := baseTrans + 173, mem := [] },
  { rip := baseTrans + 180, mem := [] },
  { rip := baseTrans + 187, mem := [] },
  { rip := baseTrans + 194, mem := [] },
  { rip := baseTrans + 201, mem := [] },
  { rip := baseTrans + 208, mem := [] },
  { rip := baseTrans + 215, mem := [.write (Pout + 0) 64] },
  { rip := baseTrans + 221, mem := [.write (Pout + 64) 64] },
  { rip := baseTrans + 228, mem := [.write (Pout + 128) 64] },
  { rip := baseTrans + 235, mem := [.write (Pout + 192) 64] },
  { rip := baseTrans + 242, mem := [.write (Pout + 256) 64] },
  { rip := baseTrans + 249, mem := [.write (Pout + 320) 64] },
  { rip := baseTrans + 256, mem := [.write (Pout + 384) 64] },
  { rip := baseTrans + 263, mem := [.write (Pout + 448) 64] },
  { rip := baseTrans + 270, mem := [] },
  { rip := baseTrans + 273, mem := [.read SP 8] }
]

private theorem eaNat_reg_disp (s : State) (next : W64) (r P disp : Nat)
    (hr : s.regs r = BitVec.ofNat 64 P) (hsum : P + disp < 2 ^ 64) :
    eaNat s next { base := some r, index := none, scale := 0, disp := disp, rip := false, fs := false } = P + disp := by
  simp only [eaNat, ea, eaOff, hr, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat,
    show (0 : BitVec 64).toNat = 0 from rfl]
  omega

private theorem accessible_chunk64 (m : Memory) (P len c : Nat) (w : Bool)
    (h : m.accessible P len w = true) (hc : 64 * c + 64 ≤ len) :
    m.accessible (P + 64 * c) 64 w = true := by
  unfold Janus.Arm64.Memory.accessible at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr, hsub⟩ := h.1
    exact ⟨r, hr, ⟨⟨⟨by omega, by omega⟩, hsub.1.2⟩, hsub.2⟩⟩
  · cases h.2 with
    | inl hnw => exact Or.inl hnw
    | inr hall =>
      refine Or.inr fun r hr => ?_
      rcases hall r hr with h1 | h2
      · rcases h1 with hw | hle
        · exact Or.inl (Or.inl hw)
        · exact Or.inl (Or.inr (by omega))
      · exact Or.inr (by omega)

/-- Pure 64-bit lane formulas for the 3-stage AVX-512F 8×8 transpose. -/
private def unpckl64F (a b : Nat → BitVec 64) (k : Nat) : BitVec 64 :=
  if k % 2 = 0 then a (2 * (k / 2)) else b (2 * (k / 2))

private def unpckh64F (a b : Nat → BitVec 64) (k : Nat) : BitVec 64 :=
  if k % 2 = 0 then a (2 * (k / 2) + 1) else b (2 * (k / 2) + 1)

private def shuf128_64F (imm : Nat) (a b : Nat → BitVec 64) (k : Nat) : BitVec 64 :=
  let c := k / 2
  let sel := imm / 2 ^ (2 * c) % 4
  if c < 2 then a (2 * sel + k % 2) else b (2 * sel + k % 2)

private theorem lane64_unpckl (old a b : Nat) (fa fb : Nat → BitVec 64)
    (ha : ∀ k < 8, elem a 64 k = (fa k).toNat)
    (hb : ∀ k < 8, elem b 64 k = (fb k).toNat) :
    ∀ k < 8, elem (ExecEVEX.evalOp (.pint (.unpckl 64)) 64 512 old a b % 2 ^ 512) 64 k =
      (unpckl64F fa fb k).toNat := by
  intro k hk
  rw [elem64_mod512 _ hk, elem64_unpckl64 _ _ _ hk]
  unfold unpckl64F
  split
  · exact ha (2 * (k / 2)) (by omega)
  · exact hb (2 * (k / 2)) (by omega)

private theorem lane64_unpckh (old a b : Nat) (fa fb : Nat → BitVec 64)
    (ha : ∀ k < 8, elem a 64 k = (fa k).toNat)
    (hb : ∀ k < 8, elem b 64 k = (fb k).toNat) :
    ∀ k < 8, elem (ExecEVEX.evalOp (.pint (.unpckh 64)) 64 512 old a b % 2 ^ 512) 64 k =
      (unpckh64F fa fb k).toNat := by
  intro k hk
  rw [elem64_mod512 _ hk, elem64_unpckh64 _ _ _ hk]
  unfold unpckh64F
  split
  · exact ha (2 * (k / 2) + 1) (by omega)
  · exact hb (2 * (k / 2) + 1) (by omega)

private theorem lane64_shuf128 (imm old a b : Nat) (fa fb : Nat → BitVec 64)
    (ha : ∀ k < 8, elem a 64 k = (fa k).toNat)
    (hb : ∀ k < 8, elem b 64 k = (fb k).toNat) :
    ∀ k < 8, elem (ExecEVEX.evalOp (.shuf128 imm) 64 512 old a b % 2 ^ 512) 64 k =
      (shuf128_64F imm fa fb k).toNat := by
  intro k hk
  rw [elem64_mod512 _ hk, elem64_shuf128 _ _ _ _ _ hk]
  unfold shuf128_64F
  dsimp only
  have hsel : imm / 2 ^ (2 * (k / 2)) % 4 < 4 := Nat.mod_lt _ (by decide)
  split
  · exact ha _ (by omega)
  · exact hb _ (by omega)

/-- Pure algebraic verification that the 3-stage AVX-512F 8×8 shuffle network computes exact transpose. -/
private theorem transpose8x8_algebra (rows : Nat → Nat → BitVec 64) :
    let t0 := unpckl64F (rows 0) (rows 1)
    let t1 := unpckh64F (rows 0) (rows 1)
    let t2 := unpckl64F (rows 2) (rows 3)
    let t3 := unpckh64F (rows 2) (rows 3)
    let t4 := unpckl64F (rows 4) (rows 5)
    let t5 := unpckh64F (rows 4) (rows 5)
    let t6 := unpckl64F (rows 6) (rows 7)
    let t7 := unpckh64F (rows 6) (rows 7)
    let u0 := shuf128_64F 0x44 t0 t2
    let u1 := shuf128_64F 0x44 t1 t3
    let u2 := shuf128_64F 0xEE t0 t2
    let u3 := shuf128_64F 0xEE t1 t3
    let u4 := shuf128_64F 0x44 t4 t6
    let u5 := shuf128_64F 0x44 t5 t7
    let u6 := shuf128_64F 0xEE t4 t6
    let u7 := shuf128_64F 0xEE t5 t7
    (∀ w < 8, shuf128_64F 0x88 u0 u4 w = rows w 0) ∧
    (∀ w < 8, shuf128_64F 0x88 u1 u5 w = rows w 1) ∧
    (∀ w < 8, shuf128_64F 0xDD u0 u4 w = rows w 2) ∧
    (∀ w < 8, shuf128_64F 0xDD u1 u5 w = rows w 3) ∧
    (∀ w < 8, shuf128_64F 0x88 u2 u6 w = rows w 4) ∧
    (∀ w < 8, shuf128_64F 0x88 u3 u7 w = rows w 5) ∧
    (∀ w < 8, shuf128_64F 0xDD u2 u6 w = rows w 6) ∧
    (∀ w < 8, shuf128_64F 0xDD u3 u7 w = rows w 7) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro w hw
    rcases (show w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [shuf128_64F, unpckl64F, unpckh64F]

/-- Unified coupled functional + CT-trace execution theorem for live `mldsa_transpose_8x8_avx512`. -/
theorem mldsa_transpose_8x8_avx512_exec
    (s0 : State) (Pin Pout SP : Nat) (rows : Nat → Nat → BitVec 64)
    (hrip : s0.rip = BitVec.ofNat 64 baseTrans)
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPin_hi : Pin + 512 ≤ 2 ^ 47)
    (hPout_hi : Pout + 512 ≤ 2 ^ 47)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPin_r : s0.mem.accessible Pin 512 false = true)
    (hPout_r : s0.mem.accessible Pout 512 false = true)
    (hPout_w : s0.mem.accessible Pout 512 true = true)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hSP_disj : SP + 8 ≤ Pout ∨ Pout + 512 ≤ SP)
    (hrows : ∀ w < 8, MemChunk64 s0.mem Pin w (rows w))
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ sF, ExecTo 42 s0 sF (transpose8x8ExpectedTrace Pin Pout SP) ∧
      sF.rip = BitVec.ofNat 64 0 ∧
      (∀ lane < 8, ∀ w < 8, BitVec.ofNat 64 (sF.mem.readLE (Pout + 64 * lane + 8 * w) 8) = transpose8x8Spec rows lane w) ∧
      sF.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ addr, (addr < Pout ∨ Pout + 512 ≤ addr) → sF.mem.bytes addr = s0.mem.bytes addr) ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), sF.regs r = s0.regs r) := by
  have hPin_acc : ∀ c < 8, s0.mem.accessible (Pin + 64 * c) 64 false = true :=
    fun c hc => accessible_chunk64 s0.mem Pin 512 c false hPin_r (by omega)
  have hPout_acc_r : ∀ c < 8, s0.mem.accessible (Pout + 64 * c) 64 false = true :=
    fun c hc => accessible_chunk64 s0.mem Pout 512 c false hPout_r (by omega)
  have hPout_acc_w : ∀ c < 8, s0.mem.accessible (Pout + 64 * c) 64 true = true :=
    fun c hc => accessible_chunk64 s0.mem Pout 512 c true hPout_w (by omega)
  -- Helper shorthand for stepping loads 0..7
  obtain ⟨s1, ht0, hrip1, hm1, hr1, _, hz1_0, hz1_ne⟩ := exec_evex_load64 (by decide) (by decide)
    (show s0.rip = BitVec.ofNat 64 (baseTrans + 0) from hrip) (fetch_windowTrans 0) decodeTrans_0
    (eaNat_reg_disp s0 _ 7 Pin 0 hrdi (by omega)) (by intro h; cases h) (by omega) (hPin_acc 0 (by decide))
  obtain ⟨s2, ht1, hrip2, hm2, hr2, _, hz2_1, hz2_ne⟩ := exec_evex_load64 (by decide) (by decide)
    (rip_norm hrip1) (fetch_windowTrans 6) decodeTrans_1
    (eaNat_reg_disp s1 _ 7 Pin 64 (by rw [hr1, hrdi]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm1]; exact hPin_acc 1 (by decide))
  obtain ⟨s3, ht2, hrip3, hm3, hr3, _, hz3_2, hz3_ne⟩ := exec_evex_load64 (by decide) (by decide)
    (rip_norm hrip2) (fetch_windowTrans 13) decodeTrans_2
    (eaNat_reg_disp s2 _ 7 Pin 128 (by rw [hr2, hr1, hrdi]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm2, hm1]; exact hPin_acc 2 (by decide))
  obtain ⟨s4, ht3, hrip4, hm4, hr4, _, hz4_3, hz4_ne⟩ := exec_evex_load64 (by decide) (by decide)
    (rip_norm hrip3) (fetch_windowTrans 20) decodeTrans_3
    (eaNat_reg_disp s3 _ 7 Pin 192 (by rw [hr3, hr2, hr1, hrdi]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm3, hm2, hm1]; exact hPin_acc 3 (by decide))
  obtain ⟨s5, ht4, hrip5, hm5, hr5, _, hz5_4, hz5_ne⟩ := exec_evex_load64 (by decide) (by decide)
    (rip_norm hrip4) (fetch_windowTrans 27) decodeTrans_4
    (eaNat_reg_disp s4 _ 7 Pin 256 (by rw [hr4, hr3, hr2, hr1, hrdi]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm4, hm3, hm2, hm1]; exact hPin_acc 4 (by decide))
  obtain ⟨s6, ht5, hrip6, hm6, hr6, _, hz6_5, hz6_ne⟩ := exec_evex_load64 (by decide) (by decide)
    (rip_norm hrip5) (fetch_windowTrans 34) decodeTrans_5
    (eaNat_reg_disp s5 _ 7 Pin 320 (by rw [hr5, hr4, hr3, hr2, hr1, hrdi]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm5, hm4, hm3, hm2, hm1]; exact hPin_acc 5 (by decide))
  obtain ⟨s7, ht6, hrip7, hm7, hr7, _, hz7_6, hz7_ne⟩ := exec_evex_load64 (by decide) (by decide)
    (rip_norm hrip6) (fetch_windowTrans 41) decodeTrans_6
    (eaNat_reg_disp s6 _ 7 Pin 384 (by rw [hr6, hr5, hr4, hr3, hr2, hr1, hrdi]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hPin_acc 6 (by decide))
  obtain ⟨s8, ht7, hrip8, hm8, hr8, _, hz8_7, hz8_ne⟩ := exec_evex_load64 (by decide) (by decide)
    (rip_norm hrip7) (fetch_windowTrans 48) decodeTrans_7
    (eaNat_reg_disp s7 _ 7 Pin 448 (by rw [hr7, hr6, hr5, hr4, hr3, hr2, hr1, hrdi]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hPin_acc 7 (by decide))
  -- Zmm64 invariants at s8
  have hL0 : Zmm64 s8 0 (rows 0) := by
    have : s8.zmm 0 = s0.mem.readLE (Pin + 64 * 0) 64 % 2 ^ 512 := by
      rw [hz8_ne 0 (by decide), hz7_ne 0 (by decide), hz6_ne 0 (by decide), hz5_ne 0 (by decide),
          hz4_ne 0 (by decide), hz3_ne 0 (by decide), hz2_ne 0 (by decide), hz1_0]
    intro k hk; rw [this]; exact zmm64_of_load64 (hrows 0 (by decide)) k hk
  have hL1 : Zmm64 s8 1 (rows 1) := by
    have : s8.zmm 1 = s0.mem.readLE (Pin + 64 * 1) 64 % 2 ^ 512 := by
      rw [hz8_ne 1 (by decide), hz7_ne 1 (by decide), hz6_ne 1 (by decide), hz5_ne 1 (by decide),
          hz4_ne 1 (by decide), hz3_ne 1 (by decide), hz2_1, hm1]
    intro k hk; rw [this]; exact zmm64_of_load64 (hrows 1 (by decide)) k hk
  have hL2 : Zmm64 s8 2 (rows 2) := by
    have : s8.zmm 2 = s0.mem.readLE (Pin + 64 * 2) 64 % 2 ^ 512 := by
      rw [hz8_ne 2 (by decide), hz7_ne 2 (by decide), hz6_ne 2 (by decide), hz5_ne 2 (by decide),
          hz4_ne 2 (by decide), hz3_2, hm2, hm1]
    intro k hk; rw [this]; exact zmm64_of_load64 (hrows 2 (by decide)) k hk
  have hL3 : Zmm64 s8 3 (rows 3) := by
    have : s8.zmm 3 = s0.mem.readLE (Pin + 64 * 3) 64 % 2 ^ 512 := by
      rw [hz8_ne 3 (by decide), hz7_ne 3 (by decide), hz6_ne 3 (by decide), hz5_ne 3 (by decide),
          hz4_3, hm3, hm2, hm1]
    intro k hk; rw [this]; exact zmm64_of_load64 (hrows 3 (by decide)) k hk
  have hL4 : Zmm64 s8 4 (rows 4) := by
    have : s8.zmm 4 = s0.mem.readLE (Pin + 64 * 4) 64 % 2 ^ 512 := by
      rw [hz8_ne 4 (by decide), hz7_ne 4 (by decide), hz6_ne 4 (by decide), hz5_4, hm4, hm3, hm2, hm1]
    intro k hk; rw [this]; exact zmm64_of_load64 (hrows 4 (by decide)) k hk
  have hL5 : Zmm64 s8 5 (rows 5) := by
    have : s8.zmm 5 = s0.mem.readLE (Pin + 64 * 5) 64 % 2 ^ 512 := by
      rw [hz8_ne 5 (by decide), hz7_ne 5 (by decide), hz6_5, hm5, hm4, hm3, hm2, hm1]
    intro k hk; rw [this]; exact zmm64_of_load64 (hrows 5 (by decide)) k hk
  have hL6 : Zmm64 s8 6 (rows 6) := by
    have : s8.zmm 6 = s0.mem.readLE (Pin + 64 * 6) 64 % 2 ^ 512 := by
      rw [hz8_ne 6 (by decide), hz7_6, hm6, hm5, hm4, hm3, hm2, hm1]
    intro k hk; rw [this]; exact zmm64_of_load64 (hrows 6 (by decide)) k hk
  have hL7 : Zmm64 s8 7 (rows 7) := by
    have : s8.zmm 7 = s0.mem.readLE (Pin + 64 * 7) 64 % 2 ^ 512 := by
      rw [hz8_7, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
    intro k hk; rw [this]; exact zmm64_of_load64 (hrows 7 (by decide)) k hk
  -- Stage 1: 8 unpacks (8..15)
  obtain ⟨s9, ht8, hrip9, hm9, hr9, _, hz9_8, hz9_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip8) (fetch_windowTrans 55) decodeTrans_8 rfl
  obtain ⟨s10, ht9, hrip10, hm10, hr10, _, hz10_0, hz10_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip9) (fetch_windowTrans 61) decodeTrans_9 rfl
  obtain ⟨s11, ht10, hrip11, hm11, hr11, _, hz11_1, hz11_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip10) (fetch_windowTrans 67) decodeTrans_10 rfl
  obtain ⟨s12, ht11, hrip12, hm12, hr12, _, hz12_2, hz12_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip11) (fetch_windowTrans 73) decodeTrans_11 rfl
  obtain ⟨s13, ht12, hrip13, hm13, hr13, _, hz13_3, hz13_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip12) (fetch_windowTrans 79) decodeTrans_12 rfl
  obtain ⟨s14, ht13, hrip14, hm14, hr14, _, hz14_4, hz14_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip13) (fetch_windowTrans 85) decodeTrans_13 rfl
  obtain ⟨s15, ht14, hrip15, hm15, hr15, _, hz15_5, hz15_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip14) (fetch_windowTrans 91) decodeTrans_14 rfl
  obtain ⟨s16, ht15, hrip16, hm16, hr16, _, hz16_6, hz16_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip15) (fetch_windowTrans 97) decodeTrans_15 rfl
  let t0 := unpckl64F (rows 0) (rows 1); let t1 := unpckh64F (rows 0) (rows 1)
  let t2 := unpckl64F (rows 2) (rows 3); let t3 := unpckh64F (rows 2) (rows 3)
  let t4 := unpckl64F (rows 4) (rows 5); let t5 := unpckh64F (rows 4) (rows 5)
  let t6 := unpckl64F (rows 6) (rows 7); let t7 := unpckh64F (rows 6) (rows 7)
  have hT0 : Zmm64 s16 8 t0 := by
    intro k hk
    rw [hz16_ne 8 (by decide), hz15_ne 8 (by decide), hz14_ne 8 (by decide), hz13_ne 8 (by decide),
        hz12_ne 8 (by decide), hz11_ne 8 (by decide), hz10_ne 8 (by decide), hz9_8]
    exact lane64_unpckl _ _ _ _ _ hL0 hL1 k hk
  have hT1 : Zmm64 s16 0 t1 := by
    intro k hk
    rw [hz16_ne 0 (by decide), hz15_ne 0 (by decide), hz14_ne 0 (by decide), hz13_ne 0 (by decide),
        hz12_ne 0 (by decide), hz11_ne 0 (by decide), hz10_0, hz9_ne 0 (by decide), hz9_ne 1 (by decide)]
    exact lane64_unpckh _ _ _ _ _ hL0 hL1 k hk
  have hT2 : Zmm64 s16 1 t2 := by
    intro k hk
    rw [hz16_ne 1 (by decide), hz15_ne 1 (by decide), hz14_ne 1 (by decide), hz13_ne 1 (by decide),
        hz12_ne 1 (by decide), hz11_1, hz10_ne 2 (by decide), hz9_ne 2 (by decide),
        hz10_ne 3 (by decide), hz9_ne 3 (by decide)]
    exact lane64_unpckl _ _ _ _ _ hL2 hL3 k hk
  have hT3 : Zmm64 s16 2 t3 := by
    intro k hk
    rw [hz16_ne 2 (by decide), hz15_ne 2 (by decide), hz14_ne 2 (by decide), hz13_ne 2 (by decide),
        hz12_2, hz11_ne 2 (by decide), hz10_ne 2 (by decide), hz9_ne 2 (by decide),
        hz11_ne 3 (by decide), hz10_ne 3 (by decide), hz9_ne 3 (by decide)]
    exact lane64_unpckh _ _ _ _ _ hL2 hL3 k hk
  have hT4 : Zmm64 s16 3 t4 := by
    intro k hk
    rw [hz16_ne 3 (by decide), hz15_ne 3 (by decide), hz14_ne 3 (by decide), hz13_3,
        hz12_ne 4 (by decide), hz11_ne 4 (by decide), hz10_ne 4 (by decide), hz9_ne 4 (by decide),
        hz12_ne 5 (by decide), hz11_ne 5 (by decide), hz10_ne 5 (by decide), hz9_ne 5 (by decide)]
    exact lane64_unpckl _ _ _ _ _ hL4 hL5 k hk
  have hT5 : Zmm64 s16 4 t5 := by
    intro k hk
    rw [hz16_ne 4 (by decide), hz15_ne 4 (by decide), hz14_4,
        hz13_ne 4 (by decide), hz12_ne 4 (by decide), hz11_ne 4 (by decide), hz10_ne 4 (by decide), hz9_ne 4 (by decide),
        hz13_ne 5 (by decide), hz12_ne 5 (by decide), hz11_ne 5 (by decide), hz10_ne 5 (by decide), hz9_ne 5 (by decide)]
    exact lane64_unpckh _ _ _ _ _ hL4 hL5 k hk
  have hT6 : Zmm64 s16 5 t6 := by
    intro k hk
    rw [hz16_ne 5 (by decide), hz15_5,
        hz14_ne 6 (by decide), hz13_ne 6 (by decide), hz12_ne 6 (by decide), hz11_ne 6 (by decide), hz10_ne 6 (by decide), hz9_ne 6 (by decide),
        hz14_ne 7 (by decide), hz13_ne 7 (by decide), hz12_ne 7 (by decide), hz11_ne 7 (by decide), hz10_ne 7 (by decide), hz9_ne 7 (by decide)]
    exact lane64_unpckl _ _ _ _ _ hL6 hL7 k hk
  have hT7 : Zmm64 s16 6 t7 := by
    intro k hk
    rw [hz16_6,
        hz15_ne 6 (by decide), hz14_ne 6 (by decide), hz13_ne 6 (by decide), hz12_ne 6 (by decide), hz11_ne 6 (by decide), hz10_ne 6 (by decide), hz9_ne 6 (by decide),
        hz15_ne 7 (by decide), hz14_ne 7 (by decide), hz13_ne 7 (by decide), hz12_ne 7 (by decide), hz11_ne 7 (by decide), hz10_ne 7 (by decide), hz9_ne 7 (by decide)]
    exact lane64_unpckh _ _ _ _ _ hL6 hL7 k hk
  -- Stage 2: 8 vshufi64x2 (16..23)
  obtain ⟨s17, ht16, hrip17, hm17, hr17, _, hz17_7, hz17_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip16) (fetch_windowTrans 103) decodeTrans_16 rfl
  obtain ⟨s18, ht17, hrip18, hm18, hr18, _, hz18_9, hz18_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip17) (fetch_windowTrans 110) decodeTrans_17 rfl
  obtain ⟨s19, ht18, hrip19, hm19, hr19, _, hz19_1, hz19_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip18) (fetch_windowTrans 117) decodeTrans_18 rfl
  obtain ⟨s20, ht19, hrip20, hm20, hr20, _, hz20_0, hz20_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip19) (fetch_windowTrans 124) decodeTrans_19 rfl
  obtain ⟨s21, ht20, hrip21, hm21, hr21, _, hz21_2, hz21_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip20) (fetch_windowTrans 131) decodeTrans_20 rfl
  obtain ⟨s22, ht21, hrip22, hm22, hr22, _, hz22_8, hz22_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip21) (fetch_windowTrans 138) decodeTrans_21 rfl
  obtain ⟨s23, ht22, hrip23, hm23, hr23, _, hz23_3, hz23_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip22) (fetch_windowTrans 145) decodeTrans_22 rfl
  obtain ⟨s24, ht23, hrip24, hm24, hr24, _, hz24_4, hz24_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip23) (fetch_windowTrans 152) decodeTrans_23 rfl
  let u0 := shuf128_64F 0x44 t0 t2; let u1 := shuf128_64F 0x44 t1 t3
  let u2 := shuf128_64F 0xEE t0 t2; let u3 := shuf128_64F 0xEE t1 t3
  let u4 := shuf128_64F 0x44 t4 t6; let u5 := shuf128_64F 0x44 t5 t7
  let u6 := shuf128_64F 0xEE t4 t6; let u7 := shuf128_64F 0xEE t5 t7
  have hU0 : Zmm64 s24 7 u0 := by
    intro k hk
    rw [hz24_ne 7 (by decide), hz23_ne 7 (by decide), hz22_ne 7 (by decide), hz21_ne 7 (by decide),
        hz20_ne 7 (by decide), hz19_ne 7 (by decide), hz18_ne 7 (by decide), hz17_7]
    exact lane64_shuf128 0x44 _ _ _ _ _ hT0 hT2 k hk
  have hU1 : Zmm64 s24 9 u1 := by
    intro k hk
    rw [hz24_ne 9 (by decide), hz23_ne 9 (by decide), hz22_ne 9 (by decide), hz21_ne 9 (by decide),
        hz20_ne 9 (by decide), hz19_ne 9 (by decide), hz18_9, hz17_ne 0 (by decide), hz17_ne 2 (by decide)]
    exact lane64_shuf128 0x44 _ _ _ _ _ hT1 hT3 k hk
  have hU2 : Zmm64 s24 1 u2 := by
    intro k hk
    rw [hz24_ne 1 (by decide), hz23_ne 1 (by decide), hz22_ne 1 (by decide), hz21_ne 1 (by decide),
        hz20_ne 1 (by decide), hz19_1, hz18_ne 8 (by decide), hz17_ne 8 (by decide),
        hz18_ne 1 (by decide), hz17_ne 1 (by decide)]
    exact lane64_shuf128 0xEE _ _ _ _ _ hT0 hT2 k hk
  have hU3 : Zmm64 s24 0 u3 := by
    intro k hk
    rw [hz24_ne 0 (by decide), hz23_ne 0 (by decide), hz22_ne 0 (by decide), hz21_ne 0 (by decide),
        hz20_0, hz19_ne 0 (by decide), hz18_ne 0 (by decide), hz17_ne 0 (by decide),
        hz19_ne 2 (by decide), hz18_ne 2 (by decide), hz17_ne 2 (by decide)]
    exact lane64_shuf128 0xEE _ _ _ _ _ hT1 hT3 k hk
  have hU4 : Zmm64 s24 2 u4 := by
    intro k hk
    rw [hz24_ne 2 (by decide), hz23_ne 2 (by decide), hz22_ne 2 (by decide), hz21_2,
        hz20_ne 3 (by decide), hz19_ne 3 (by decide), hz18_ne 3 (by decide), hz17_ne 3 (by decide),
        hz20_ne 5 (by decide), hz19_ne 5 (by decide), hz18_ne 5 (by decide), hz17_ne 5 (by decide)]
    exact lane64_shuf128 0x44 _ _ _ _ _ hT4 hT6 k hk
  have hU5 : Zmm64 s24 8 u5 := by
    intro k hk
    rw [hz24_ne 8 (by decide), hz23_ne 8 (by decide), hz22_8,
        hz21_ne 4 (by decide), hz20_ne 4 (by decide), hz19_ne 4 (by decide), hz18_ne 4 (by decide), hz17_ne 4 (by decide),
        hz21_ne 6 (by decide), hz20_ne 6 (by decide), hz19_ne 6 (by decide), hz18_ne 6 (by decide), hz17_ne 6 (by decide)]
    exact lane64_shuf128 0x44 _ _ _ _ _ hT5 hT7 k hk
  have hU6 : Zmm64 s24 3 u6 := by
    intro k hk
    rw [hz24_ne 3 (by decide), hz23_3,
        hz22_ne 3 (by decide), hz21_ne 3 (by decide), hz20_ne 3 (by decide), hz19_ne 3 (by decide), hz18_ne 3 (by decide), hz17_ne 3 (by decide),
        hz22_ne 5 (by decide), hz21_ne 5 (by decide), hz20_ne 5 (by decide), hz19_ne 5 (by decide), hz18_ne 5 (by decide), hz17_ne 5 (by decide)]
    exact lane64_shuf128 0xEE _ _ _ _ _ hT4 hT6 k hk
  have hU7 : Zmm64 s24 4 u7 := by
    intro k hk
    rw [hz24_4,
        hz23_ne 4 (by decide), hz22_ne 4 (by decide), hz21_ne 4 (by decide), hz20_ne 4 (by decide), hz19_ne 4 (by decide), hz18_ne 4 (by decide), hz17_ne 4 (by decide),
        hz23_ne 6 (by decide), hz22_ne 6 (by decide), hz21_ne 6 (by decide), hz20_ne 6 (by decide), hz19_ne 6 (by decide), hz18_ne 6 (by decide), hz17_ne 6 (by decide)]
    exact lane64_shuf128 0xEE _ _ _ _ _ hT5 hT7 k hk
  -- Stage 3: 8 vshufi64x2 (24..31)
  obtain ⟨s25, ht24, hrip25, hm25, hr25, _, hz25_5, hz25_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip24) (fetch_windowTrans 159) decodeTrans_24 rfl
  obtain ⟨s26, ht25, hrip26, hm26, hr26, _, hz26_6, hz26_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip25) (fetch_windowTrans 166) decodeTrans_25 rfl
  obtain ⟨s27, ht26, hrip27, hm27, hr27, _, hz27_2, hz27_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip26) (fetch_windowTrans 173) decodeTrans_26 rfl
  obtain ⟨s28, ht27, hrip28, hm28, hr28, _, hz28_7, hz28_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip27) (fetch_windowTrans 180) decodeTrans_27 rfl
  obtain ⟨s29, ht28, hrip29, hm29, hr29, _, hz29_8, hz29_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip28) (fetch_windowTrans 187) decodeTrans_28 rfl
  obtain ⟨s30, ht29, hrip30, hm30, hr30, _, hz30_9, hz30_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip29) (fetch_windowTrans 194) decodeTrans_29 rfl
  obtain ⟨s31, ht30, hrip31, hm31, hr31, _, hz31_1, hz31_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip30) (fetch_windowTrans 201) decodeTrans_30 rfl
  obtain ⟨s32, ht31, hrip32, hm32, hr32, _, hz32_0, hz32_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip31) (fetch_windowTrans 208) decodeTrans_31 rfl
  obtain ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩ := transpose8x8_algebra rows
  have hO0 : Zmm64 s32 5 (fun w => rows w 0) := by
    intro k hk
    rw [hz32_ne 5 (by decide), hz31_ne 5 (by decide), hz30_ne 5 (by decide), hz29_ne 5 (by decide),
        hz28_ne 5 (by decide), hz27_ne 5 (by decide), hz26_ne 5 (by decide), hz25_5,
        lane64_shuf128 0x88 _ _ _ _ _ hU0 hU4 k hk, ha0 k hk]
  have hO1 : Zmm64 s32 6 (fun w => rows w 1) := by
    intro k hk
    rw [hz32_ne 6 (by decide), hz31_ne 6 (by decide), hz30_ne 6 (by decide), hz29_ne 6 (by decide),
        hz28_ne 6 (by decide), hz27_ne 6 (by decide), hz26_6, hz25_ne 9 (by decide), hz25_ne 8 (by decide),
        lane64_shuf128 0x88 _ _ _ _ _ hU1 hU5 k hk, ha1 k hk]
  have hO2 : Zmm64 s32 2 (fun w => rows w 2) := by
    intro k hk
    rw [hz32_ne 2 (by decide), hz31_ne 2 (by decide), hz30_ne 2 (by decide), hz29_ne 2 (by decide),
        hz28_ne 2 (by decide), hz27_2, hz26_ne 7 (by decide), hz25_ne 7 (by decide),
        hz26_ne 2 (by decide), hz25_ne 2 (by decide),
        lane64_shuf128 0xDD _ _ _ _ _ hU0 hU4 k hk, ha2 k hk]
  have hO3 : Zmm64 s32 7 (fun w => rows w 3) := by
    intro k hk
    rw [hz32_ne 7 (by decide), hz31_ne 7 (by decide), hz30_ne 7 (by decide), hz29_ne 7 (by decide),
        hz28_7, hz27_ne 9 (by decide), hz26_ne 9 (by decide), hz25_ne 9 (by decide),
        hz27_ne 8 (by decide), hz26_ne 8 (by decide), hz25_ne 8 (by decide),
        lane64_shuf128 0xDD _ _ _ _ _ hU1 hU5 k hk, ha3 k hk]
  have hO4 : Zmm64 s32 8 (fun w => rows w 4) := by
    intro k hk
    rw [hz32_ne 8 (by decide), hz31_ne 8 (by decide), hz30_ne 8 (by decide), hz29_8,
        hz28_ne 1 (by decide), hz27_ne 1 (by decide), hz26_ne 1 (by decide), hz25_ne 1 (by decide),
        hz28_ne 3 (by decide), hz27_ne 3 (by decide), hz26_ne 3 (by decide), hz25_ne 3 (by decide),
        lane64_shuf128 0x88 _ _ _ _ _ hU2 hU6 k hk, ha4 k hk]
  have hO5 : Zmm64 s32 9 (fun w => rows w 5) := by
    intro k hk
    rw [hz32_ne 9 (by decide), hz31_ne 9 (by decide), hz30_9,
        hz29_ne 0 (by decide), hz28_ne 0 (by decide), hz27_ne 0 (by decide), hz26_ne 0 (by decide), hz25_ne 0 (by decide),
        hz29_ne 4 (by decide), hz28_ne 4 (by decide), hz27_ne 4 (by decide), hz26_ne 4 (by decide), hz25_ne 4 (by decide),
        lane64_shuf128 0x88 _ _ _ _ _ hU3 hU7 k hk, ha5 k hk]
  have hO6 : Zmm64 s32 1 (fun w => rows w 6) := by
    intro k hk
    rw [hz32_ne 1 (by decide), hz31_1,
        hz30_ne 1 (by decide), hz29_ne 1 (by decide), hz28_ne 1 (by decide), hz27_ne 1 (by decide), hz26_ne 1 (by decide), hz25_ne 1 (by decide),
        hz30_ne 3 (by decide), hz29_ne 3 (by decide), hz28_ne 3 (by decide), hz27_ne 3 (by decide), hz26_ne 3 (by decide), hz25_ne 3 (by decide),
        lane64_shuf128 0xDD _ _ _ _ _ hU2 hU6 k hk, ha6 k hk]
  have hO7 : Zmm64 s32 0 (fun w => rows w 7) := by
    intro k hk
    rw [hz32_0,
        hz31_ne 0 (by decide), hz30_ne 0 (by decide), hz29_ne 0 (by decide), hz28_ne 0 (by decide), hz27_ne 0 (by decide), hz26_ne 0 (by decide), hz25_ne 0 (by decide),
        hz31_ne 4 (by decide), hz30_ne 4 (by decide), hz29_ne 4 (by decide), hz28_ne 4 (by decide), hz27_ne 4 (by decide), hz26_ne 4 (by decide), hz25_ne 4 (by decide),
        lane64_shuf128 0xDD _ _ _ _ _ hU3 hU7 k hk, ha7 k hk]
  have hs32_mem : s32.mem = s0.mem := by
    rw [hm32, hm31, hm30, hm29, hm28, hm27, hm26, hm25, hm24, hm23, hm22, hm21, hm20, hm19, hm18, hm17,
        hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  have hs32_regs : s32.regs = s0.regs := by
    rw [hr32, hr31, hr30, hr29, hr28, hr27, hr26, hr25, hr24, hr23, hr22, hr21, hr20, hr19, hr18, hr17,
        hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]
  -- Stage 4: 8 stores (32..39)
  obtain ⟨s33, ht32, hrip33, hm33, hr33, _, hz33⟩ := exec_evex_store64 (by decide) (by decide)
    (rip_norm hrip32) (fetch_windowTrans 215) decodeTrans_32
    (eaNat_reg_disp s32 _ 6 Pout 0 (by rw [hs32_regs, hrsi]) (by omega)) (by intro h; cases h) (by omega)
    (by rw [hs32_mem]; exact hPout_acc_r 0 (by decide)) (by rw [hs32_mem]; exact hPout_acc_w 0 (by decide))
  obtain ⟨s34, ht33, hrip34, hm34, hr34, _, hz34⟩ := exec_evex_store64 (by decide) (by decide)
    (rip_norm hrip33) (fetch_windowTrans 221) decodeTrans_33
    (eaNat_reg_disp s33 _ 6 Pout 64 (by rw [hr33, hs32_regs, hrsi]) (by omega)) (by intro h; cases h) (by omega)
    (by rw [hm33, accessible_writeLE, hs32_mem]; exact hPout_acc_r 1 (by decide))
    (by rw [hm33, accessible_writeLE, hs32_mem]; exact hPout_acc_w 1 (by decide))
  obtain ⟨s35, ht34, hrip35, hm35, hr35, _, hz35⟩ := exec_evex_store64 (by decide) (by decide)
    (rip_norm hrip34) (fetch_windowTrans 228) decodeTrans_34
    (eaNat_reg_disp s34 _ 6 Pout 128 (by rw [hr34, hr33, hs32_regs, hrsi]) (by omega)) (by intro h; cases h) (by omega)
    (by rw [hm34, accessible_writeLE, hm33, accessible_writeLE, hs32_mem]; exact hPout_acc_r 2 (by decide))
    (by rw [hm34, accessible_writeLE, hm33, accessible_writeLE, hs32_mem]; exact hPout_acc_w 2 (by decide))
  obtain ⟨s36, ht35, hrip36, hm36, hr36, _, hz36⟩ := exec_evex_store64 (by decide) (by decide)
    (rip_norm hrip35) (fetch_windowTrans 235) decodeTrans_35
    (eaNat_reg_disp s35 _ 6 Pout 192 (by rw [hr35, hr34, hr33, hs32_regs, hrsi]) (by omega)) (by intro h; cases h) (by omega)
    (by rw [hm35, accessible_writeLE, hm34, accessible_writeLE, hm33, accessible_writeLE, hs32_mem]; exact hPout_acc_r 3 (by decide))
    (by rw [hm35, accessible_writeLE, hm34, accessible_writeLE, hm33, accessible_writeLE, hs32_mem]; exact hPout_acc_w 3 (by decide))
  obtain ⟨s37, ht36, hrip37, hm37, hr37, _, hz37⟩ := exec_evex_store64 (by decide) (by decide)
    (rip_norm hrip36) (fetch_windowTrans 242) decodeTrans_36
    (eaNat_reg_disp s36 _ 6 Pout 256 (by rw [hr36, hr35, hr34, hr33, hs32_regs, hrsi]) (by omega)) (by intro h; cases h) (by omega)
    (by rw [hm36, accessible_writeLE, hm35, accessible_writeLE, hm34, accessible_writeLE, hm33, accessible_writeLE, hs32_mem]; exact hPout_acc_r 4 (by decide))
    (by rw [hm36, accessible_writeLE, hm35, accessible_writeLE, hm34, accessible_writeLE, hm33, accessible_writeLE, hs32_mem]; exact hPout_acc_w 4 (by decide))
  obtain ⟨s38, ht37, hrip38, hm38, hr38, _, hz38⟩ := exec_evex_store64 (by decide) (by decide)
    (rip_norm hrip37) (fetch_windowTrans 249) decodeTrans_37
    (eaNat_reg_disp s37 _ 6 Pout 320 (by rw [hr37, hr36, hr35, hr34, hr33, hs32_regs, hrsi]) (by omega)) (by intro h; cases h) (by omega)
    (by rw [hm37, accessible_writeLE, hm36, accessible_writeLE, hm35, accessible_writeLE, hm34, accessible_writeLE, hm33, accessible_writeLE, hs32_mem]; exact hPout_acc_r 5 (by decide))
    (by rw [hm37, accessible_writeLE, hm36, accessible_writeLE, hm35, accessible_writeLE, hm34, accessible_writeLE, hm33, accessible_writeLE, hs32_mem]; exact hPout_acc_w 5 (by decide))
  obtain ⟨s39, ht38, hrip39, hm39, hr39, _, hz39⟩ := exec_evex_store64 (by decide) (by decide)
    (rip_norm hrip38) (fetch_windowTrans 256) decodeTrans_38
    (eaNat_reg_disp s38 _ 6 Pout 384 (by rw [hr38, hr37, hr36, hr35, hr34, hr33, hs32_regs, hrsi]) (by omega)) (by intro h; cases h) (by omega)
    (by rw [hm38, accessible_writeLE, hm37, accessible_writeLE, hm36, accessible_writeLE, hm35, accessible_writeLE, hm34, accessible_writeLE, hm33, accessible_writeLE, hs32_mem]; exact hPout_acc_r 6 (by decide))
    (by rw [hm38, accessible_writeLE, hm37, accessible_writeLE, hm36, accessible_writeLE, hm35, accessible_writeLE, hm34, accessible_writeLE, hm33, accessible_writeLE, hs32_mem]; exact hPout_acc_w 6 (by decide))
  obtain ⟨s40, ht39, hrip40, hm40, hr40, _, hz40⟩ := exec_evex_store64 (by decide) (by decide)
    (rip_norm hrip39) (fetch_windowTrans 263) decodeTrans_39
    (eaNat_reg_disp s39 _ 6 Pout 448 (by rw [hr39, hr38, hr37, hr36, hr35, hr34, hr33, hs32_regs, hrsi]) (by omega)) (by intro h; cases h) (by omega)
    (by rw [hm39, accessible_writeLE, hm38, accessible_writeLE, hm37, accessible_writeLE, hm36, accessible_writeLE, hm35, accessible_writeLE, hm34, accessible_writeLE, hm33, accessible_writeLE, hs32_mem]; exact hPout_acc_r 7 (by decide))
    (by rw [hm39, accessible_writeLE, hm38, accessible_writeLE, hm37, accessible_writeLE, hm36, accessible_writeLE, hm35, accessible_writeLE, hm34, accessible_writeLE, hm33, accessible_writeLE, hs32_mem]; exact hPout_acc_w 7 (by decide))
  -- Stage 5: vzeroupper + ret
  obtain ⟨s41, ht40, hrip41, hm41, hr41⟩ := exec_vzeroupper (by decide) (by decide) (rip_norm hrip40) (fetch_windowTrans 270) decodeTrans_40
  have hs41_regs : s41.regs = s0.regs := by
    rw [hr41, hr40, hr39, hr38, hr37, hr36, hr35, hr34, hr33, hs32_regs]
  have hs41_sp_r : s41.mem.accessible SP 8 false = true := by
    rw [hm41, hm40, hm39, hm38, hm37, hm36, hm35, hm34, hm33,
        accessible_writeLE, accessible_writeLE, accessible_writeLE, accessible_writeLE,
        accessible_writeLE, accessible_writeLE, accessible_writeLE, accessible_writeLE, hs32_mem]
    exact hSP_r
  have hs41_ra : s41.mem.readLE SP 8 = 0 := by
    rw [hm41, hm40, hm39, hm38, hm37, hm36, hm35, hm34, hm33,
        readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega),
        readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega),
        readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega),
        readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega),
        hs32_mem]
    exact hra
  have ht41 := exec_ret0 (by decide) (by decide) (rip_norm hrip41) (fetch_windowTrans 273) decodeTrans_41
    (by rw [hs41_regs, hrsp]) hSP_hi hs41_sp_r hs41_ra
  let sF := (s41.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0)
  have hAll : ExecTo 42 s0 sF (transpose8x8ExpectedTrace Pin Pout SP) := by
    have h := ht0.trans ht1 |>.trans ht2 |>.trans ht3 |>.trans ht4 |>.trans ht5 |>.trans ht6 |>.trans ht7
      |>.trans ht8 |>.trans ht9 |>.trans ht10 |>.trans ht11 |>.trans ht12 |>.trans ht13 |>.trans ht14 |>.trans ht15
      |>.trans ht16 |>.trans ht17 |>.trans ht18 |>.trans ht19 |>.trans ht20 |>.trans ht21 |>.trans ht22 |>.trans ht23
      |>.trans ht24 |>.trans ht25 |>.trans ht26 |>.trans ht27 |>.trans ht28 |>.trans ht29 |>.trans ht30 |>.trans ht31
      |>.trans ht32 |>.trans ht33 |>.trans ht34 |>.trans ht35 |>.trans ht36 |>.trans ht37 |>.trans ht38 |>.trans ht39
      |>.trans ht40 |>.trans ht41
    simpa only [transpose8x8ExpectedTrace, List.cons_append, List.nil_append] using h
  -- Postconditions
  have hMem : ∀ lane < 8, MemChunk64 s40.mem Pout lane (fun w => rows w lane) := by
    have hc0 : MemChunk64 s33.mem Pout 0 (fun w => rows w 0) := by
      rw [hm33, show Pout + 0 = Pout + 64 * 0 by omega]
      exact memChunk64_of_write64 (zmm_lt s32 5) hO0
    have hc1 : MemChunk64 s34.mem Pout 1 (fun w => rows w 1) := by
      rw [hm34, hz33, show Pout + 64 = Pout + 64 * 1 by omega]
      exact memChunk64_of_write64 (zmm_lt s32 6) hO1
    have hc2 : MemChunk64 s35.mem Pout 2 (fun w => rows w 2) := by
      rw [hm35, hz34, hz33, show Pout + 128 = Pout + 64 * 2 by omega]
      exact memChunk64_of_write64 (zmm_lt s32 2) hO2
    have hc3 : MemChunk64 s36.mem Pout 3 (fun w => rows w 3) := by
      rw [hm36, hz35, hz34, hz33, show Pout + 192 = Pout + 64 * 3 by omega]
      exact memChunk64_of_write64 (zmm_lt s32 7) hO3
    have hc4 : MemChunk64 s37.mem Pout 4 (fun w => rows w 4) := by
      rw [hm37, hz36, hz35, hz34, hz33, show Pout + 256 = Pout + 64 * 4 by omega]
      exact memChunk64_of_write64 (zmm_lt s32 8) hO4
    have hc5 : MemChunk64 s38.mem Pout 5 (fun w => rows w 5) := by
      rw [hm38, hz37, hz36, hz35, hz34, hz33, show Pout + 320 = Pout + 64 * 5 by omega]
      exact memChunk64_of_write64 (zmm_lt s32 9) hO5
    have hc6 : MemChunk64 s39.mem Pout 6 (fun w => rows w 6) := by
      rw [hm39, hz38, hz37, hz36, hz35, hz34, hz33, show Pout + 384 = Pout + 64 * 6 by omega]
      exact memChunk64_of_write64 (zmm_lt s32 1) hO6
    have hc7 : MemChunk64 s40.mem Pout 7 (fun w => rows w 7) := by
      rw [hm40, hz39, hz38, hz37, hz36, hz35, hz34, hz33, show Pout + 448 = Pout + 64 * 7 by omega]
      exact memChunk64_of_write64 (zmm_lt s32 0) hO7
    intro lane hlane
    rcases (show lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3 ∨ lane = 4 ∨ lane = 5 ∨ lane = 6 ∨ lane = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hm40, hm39, hm38, hm37, hm36, hm35, hm34]
      exact memChunk64_of_write_disjoint (by omega) <| memChunk64_of_write_disjoint (by omega) <|
        memChunk64_of_write_disjoint (by omega) <| memChunk64_of_write_disjoint (by omega) <|
        memChunk64_of_write_disjoint (by omega) <| memChunk64_of_write_disjoint (by omega) <|
        memChunk64_of_write_disjoint (by omega) hc0
    · rw [hm40, hm39, hm38, hm37, hm36, hm35]
      exact memChunk64_of_write_disjoint (by omega) <| memChunk64_of_write_disjoint (by omega) <|
        memChunk64_of_write_disjoint (by omega) <| memChunk64_of_write_disjoint (by omega) <|
        memChunk64_of_write_disjoint (by omega) <| memChunk64_of_write_disjoint (by omega) hc1
    · rw [hm40, hm39, hm38, hm37, hm36]
      exact memChunk64_of_write_disjoint (by omega) <| memChunk64_of_write_disjoint (by omega) <|
        memChunk64_of_write_disjoint (by omega) <| memChunk64_of_write_disjoint (by omega) <|
        memChunk64_of_write_disjoint (by omega) hc2
    · rw [hm40, hm39, hm38, hm37]
      exact memChunk64_of_write_disjoint (by omega) <| memChunk64_of_write_disjoint (by omega) <|
        memChunk64_of_write_disjoint (by omega) <| memChunk64_of_write_disjoint (by omega) hc3
    · rw [hm40, hm39, hm38]
      exact memChunk64_of_write_disjoint (by omega) <| memChunk64_of_write_disjoint (by omega) <|
        memChunk64_of_write_disjoint (by omega) hc4
    · rw [hm40, hm39]
      exact memChunk64_of_write_disjoint (by omega) <| memChunk64_of_write_disjoint (by omega) hc5
    · rw [hm40]
      exact memChunk64_of_write_disjoint (by omega) hc6
    · exact hc7
  refine ⟨sF, hAll, rfl, ?_, ?_, ?_, ?_⟩
  · intro lane hlane w hw
    have hmF : sF.mem = s40.mem := hm41
    rw [hmF, hMem lane hlane w hw]
    exact bv64_ofNat_toNat' _
  · simp [sF, State.setRip, State.setReg]
  · intro addr hout
    have hmF : sF.mem = s40.mem := hm41
    rw [hmF, hm40, hm39, hm38, hm37, hm36, hm35, hm34, hm33,
        bytes_writeLE_outside _ (by omega), bytes_writeLE_outside _ (by omega),
        bytes_writeLE_outside _ (by omega), bytes_writeLE_outside _ (by omega),
        bytes_writeLE_outside _ (by omega), bytes_writeLE_outside _ (by omega),
        bytes_writeLE_outside _ (by omega), bytes_writeLE_outside _ (by omega), hs32_mem]
  · intro r hr
    change (if r = 4 then BitVec.ofNat 64 (SP + 8) else s41.regs r) = s0.regs r
    rw [hs41_regs]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **Headline binary correctness theorem for live-linked `mldsa_transpose_8x8_avx512`
    (274 bytes at `0x204ef0`, 42 instructions):**
    for any 8×8 matrix of `u64` words at `Pin`, running `program.run 43 s0` writes the exact
    transposed 8×8 matrix `transpose8x8Spec rows lane w = rows w lane` to `Pout`. -/
theorem mldsa_transpose_8x8_avx512_correct
    (s0 : State) (Pin Pout SP : Nat) (rows : Nat → Nat → BitVec 64)
    (hrip : s0.rip = BitVec.ofNat 64 baseTrans)
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPin_hi : Pin + 512 ≤ 2 ^ 47)
    (hPout_hi : Pout + 512 ≤ 2 ^ 47)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPin_r : s0.mem.accessible Pin 512 false = true)
    (hPout_r : s0.mem.accessible Pout 512 false = true)
    (hPout_w : s0.mem.accessible Pout 512 true = true)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hSP_disj : SP + 8 ≤ Pout ∨ Pout + 512 ≤ SP)
    (hrows : ∀ w < 8, MemChunk64 s0.mem Pin w (rows w))
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ sF, program.run 43 s0 = .ok (.returned sF) ∧
      (∀ lane < 8, ∀ w < 8, BitVec.ofNat 64 (sF.mem.readLE (Pout + 64 * lane + 8 * w) 8) = transpose8x8Spec rows lane w) ∧
      sF.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ addr, (addr < Pout ∨ Pout + 512 ≤ addr) → sF.mem.bytes addr = s0.mem.bytes addr) ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), sF.regs r = s0.regs r) := by
  obtain ⟨sF, hex, hripF, hrest⟩ := mldsa_transpose_8x8_avx512_exec s0 Pin Pout SP rows
    hrip hrdi hrsi hrsp hPin_hi hPout_hi hSP_hi hPin_r hPout_r hPout_w hSP_r hSP_disj hrows hra
  exact ⟨sF, hex.finish_run hripF, hrest⟩

/-- **Headline constant-time trace theorem for live-linked `mldsa_transpose_8x8_avx512`:**
    coupled directly with live `Janus.Amd64.exec` and `eaNat`, the full 42-step PC + memory
    observation trace equals `transpose8x8ExpectedTrace Pin Pout SP`, independent of all 64
    input `u64` words. -/
theorem mldsa_transpose_8x8_avx512_ct_trace
    (s0 : State) (Pin Pout SP : Nat) (rows : Nat → Nat → BitVec 64)
    (hrip : s0.rip = BitVec.ofNat 64 baseTrans)
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPin_hi : Pin + 512 ≤ 2 ^ 47)
    (hPout_hi : Pout + 512 ≤ 2 ^ 47)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPin_r : s0.mem.accessible Pin 512 false = true)
    (hPout_r : s0.mem.accessible Pout 512 false = true)
    (hPout_w : s0.mem.accessible Pout 512 true = true)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hSP_disj : SP + 8 ≤ Pout ∨ Pout + 512 ≤ SP)
    (hrows : ∀ w < 8, MemChunk64 s0.mem Pin w (rows w))
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ sF, execTrace 42 s0 = some (sF, transpose8x8ExpectedTrace Pin Pout SP) := by
  obtain ⟨sF, hex, _⟩ := mldsa_transpose_8x8_avx512_exec s0 Pin Pout SP rows
    hrip hrdi hrsi hrsp hPin_hi hPout_hi hSP_hi hPin_r hPout_r hPout_w hSP_r hSP_disj hrows hra
  exact ⟨sF, hex.finish_trace⟩

end MldsaAvx512X86
