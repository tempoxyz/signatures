/-
Binary-level correctness proofs of the three sibling live-linked RustCrypto `ml-dsa`
AVX-512 ELF kernels under Janus Amd64 EVEX semantics:
  1. `mldsa_reduce_avx512_correct`             (`0x204e40`, 49B, 8 instructions)
  2. `mldsa_canonical_centered_avx512_correct` (`0x203f00`, 36B, 7 instructions, masked store)
  3. `mldsa_inv_butterfly_avx512_correct`      (`0x203f30`, 111B, 18 instructions)
-/
import MldsaAvx512X86.Code
import MldsaAvx512X86.Decodes
import MldsaAvx512X86.Spec
import MldsaAvx512X86.Lanes
import Janus.Amd64.Run
import Janus.Arm64.MemoryLemmas

namespace MldsaAvx512X86
open Janus.Amd64
open Janus.Arm64 (elem ofElems sint truncInt)
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1024

/-! ## Shared fetch / RIP / EA / lane helpers -/

private theorem stub_none (a : Nat) : program.stubAt a = none := rfl

private theorem step_of_decode {w : List Nat} {i : Instr} {n : Nat} {s : State}
    (h : decode w = some (i, n)) :
    Janus.Amd64.step w s = exec i n s := by
  simp [Janus.Amd64.step, h]

private theorem eaNat_reg0 (s : State) (next : W64) (r : Nat) (P : Nat)
    (hr : s.regs r = BitVec.ofNat 64 P) (hP : P < 2 ^ 64) :
    eaNat s next { base := some r, index := none, scale := 0, disp := 0, rip := false, fs := false } = P := by
  simp only [eaNat, ea, eaOff, hr, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat,
    show (0 : BitVec 64).toNat = 0 from rfl]
  omega

private theorem bv32_ofNat_toNat (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

private theorem sint32_eq_toInt (x : Nat) (hx : x < 2 ^ 32) :
    sint 32 x = (BitVec.ofNat 32 x).toInt := by
  unfold sint
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  split <;> split <;> omega

private theorem truncInt64_mul_eq (b zbar : BitVec 32) :
    truncInt 64 (sint 32 b.toNat * sint 32 zbar.toNat) =
      (BitVec.signExtend 64 b * BitVec.signExtend 64 zbar).toNat := by
  rw [sint32_eq_toInt b.toNat b.isLt, sint32_eq_toInt zbar.toNat zbar.isLt,
      bv32_ofNat_toNat b, bv32_ofNat_toNat zbar]
  have hsext_b : (BitVec.signExtend 64 b).toInt = b.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have hsext_z : (BitVec.signExtend 64 zbar).toInt = zbar.toInt := BitVec.toInt_signExtend_of_le (by omega)
  have hprod_lo : -(2 ^ 63 : Int) ≤ b.toInt * zbar.toInt := by
    have hx : b.toInt.natAbs ≤ 2 ^ 31 := by have := b.le_toInt; have := b.toInt_lt; omega
    have hy : zbar.toInt.natAbs ≤ 2 ^ 31 := by have := zbar.le_toInt; have := zbar.toInt_lt; omega
    have hmul : (b.toInt * zbar.toInt).natAbs ≤ 2 ^ 31 * 2 ^ 31 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx hy
    omega
  have hprod_hi : b.toInt * zbar.toInt < 2 ^ 63 := by
    have hx : b.toInt.natAbs ≤ 2 ^ 31 := by have := b.le_toInt; have := b.toInt_lt; omega
    have hy : zbar.toInt.natAbs ≤ 2 ^ 31 := by have := zbar.le_toInt; have := zbar.toInt_lt; omega
    have hmul : (b.toInt * zbar.toInt).natAbs ≤ 2 ^ 31 * 2 ^ 31 := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul hx hy
    omega
  have hmul_toInt : (BitVec.signExtend 64 b * BitVec.signExtend 64 zbar).toInt = b.toInt * zbar.toInt := by
    rw [BitVec.toInt_mul, hsext_b, hsext_z]
    unfold Int.bmod; dsimp only; split <;> omega
  have hmul_toNat : ((BitVec.signExtend 64 b * BitVec.signExtend 64 zbar).toNat : Int) =
      (b.toInt * zbar.toInt) % (2 ^ 64 : Int) := by
    have hlt := (BitVec.signExtend 64 b * BitVec.signExtend 64 zbar).isLt
    have h1 := BitVec.toInt_eq_toNat_cond (BitVec.signExtend 64 b * BitVec.signExtend 64 zbar)
    rw [hmul_toInt] at h1
    split at h1 <;> omega
  unfold truncInt; omega

private theorem pow256_4 : (256 : Nat) ^ 4 = 2 ^ 32 := by decide
private theorem pow256_64 : (256 : Nat) ^ 64 = 2 ^ 512 := by
  have h8 : (256 : Nat) = 2 ^ 8 := by decide
  rw [h8, ← Nat.pow_mul]

private theorem elem32_repl512 (x : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.repl 32 512 x) 32 j = x % 2 ^ 32 :=
  elem_ofElems (by decide) hj (fun _ => x)

private theorem lane_add32_raw (old x y : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.evalOp (.pint (.add 32)) 32 512 old (x % 2 ^ 512) y) 32 j =
      (elem x 32 j + elem y 32 j) % 2 ^ 32 := by
  dsimp only [ExecEVEX.evalOp, ExecAVX.pintV, ExecAVX.countOp]
  simp only [Bool.false_eq_true, ↓reduceIte, ExecSSE.pintOp]
  rw [elem32_perLane512_lanes32 _ _ _ hj,
      elem32_elem128 _ _ _ (by omega), elem32_elem128 _ _ _ (by omega),
      elem32_mod512 _ (by omega), show 4 * (j / 4) + j % 4 = j by omega]

private theorem lane_add32 (old x y : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.evalOp (.pint (.add 32)) 32 512 old (x % 2 ^ 512) (y % 2 ^ 512)) 32 j =
      (elem x 32 j + elem y 32 j) % 2 ^ 32 := by
  rw [lane_add32_raw _ _ _ hj, elem32_mod512 _ hj]

private theorem lane_sub32 (old x y : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.evalOp (.pint (.sub 32)) 32 512 old (x % 2 ^ 512) (y % 2 ^ 512)) 32 j =
      (elem x 32 j + 2 ^ 32 - elem y 32 j) % 2 ^ 32 := by
  dsimp only [ExecEVEX.evalOp, ExecAVX.pintV, ExecAVX.countOp]
  simp only [Bool.false_eq_true, ↓reduceIte, ExecSSE.pintOp]
  rw [elem32_perLane512_lanes32 _ _ _ hj,
      elem32_elem128 _ _ _ (by omega), elem32_elem128 _ _ _ (by omega),
      elem32_mod512 _ (by omega), elem32_mod512 _ (by omega),
      show 4 * (j / 4) + j % 4 = j by omega]

private theorem lane_mull32 (old x y : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.evalOp (.pint (.mull 32)) 32 512 old (x % 2 ^ 512) y) 32 j =
      (elem x 32 j * elem y 32 j) % 2 ^ 32 := by
  dsimp only [ExecEVEX.evalOp, ExecAVX.pintV, ExecAVX.countOp]
  simp only [Bool.false_eq_true, ↓reduceIte, ExecSSE.pintOp]
  rw [elem32_perLane512_lanes32 _ _ _ hj,
      elem32_elem128 _ _ _ (by omega), elem32_elem128 _ _ _ (by omega),
      elem32_mod512 _ (by omega), show 4 * (j / 4) + j % 4 = j by omega]

private theorem lane_sra32_23 (v : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.evalUop (.shift .sra) 32 512 (v % 2 ^ 512) 23) 32 j =
      (BitVec.sshiftRight (BitVec.ofNat 32 (elem v 32 j)) 23).toNat := by
  dsimp only [ExecEVEX.evalUop, ExecAVX.pshiftV, ExecSSE.pshiftOp]
  rw [elem32_perLane512_lanes32 _ _ _ hj]
  unfold ExecSSE.sel
  rw [elem32_elem128 _ _ _ (by omega), elem32_mod512 _ (by omega),
      show 4 * (j / 4) + j % 4 = j by omega, show min 23 (32 - 1) = 23 by decide]
  have hlt : elem v 32 j < 2 ^ 32 := Nat.mod_lt _ (Nat.two_pow_pos 32)
  rw [sint32_eq_toInt _ hlt]
  have hfdiv : (BitVec.ofNat 32 (elem v 32 j)).toInt.fdiv (2 ^ 23 : Int) =
      (BitVec.ofNat 32 (elem v 32 j)).toInt / (2 ^ 23 : Int) := by
    rw [Int.fdiv_eq_ediv]; simp
  rw [hfdiv]
  have hbv : (BitVec.sshiftRight (BitVec.ofNat 32 (elem v 32 j)) 23).toInt =
      (BitVec.ofNat 32 (elem v 32 j)).toInt / (2 ^ 23 : Int) := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
  have h1 := BitVec.toInt_eq_toNat_cond (BitVec.sshiftRight (BitVec.ofNat 32 (elem v 32 j)) 23)
  have h2 := (BitVec.sshiftRight (BitVec.ofNat 32 (elem v 32 j)) 23).isLt
  have h3 := (BitVec.ofNat 32 (elem v 32 j)).le_toInt
  have h4 := (BitVec.ofNat 32 (elem v 32 j)).toInt_lt
  rw [hbv] at h1
  unfold truncInt
  have hdiv_ge : -(2 ^ 31 : Int) ≤ (BitVec.ofNat 32 (elem v 32 j)).toInt / (2 ^ 23 : Int) := by omega
  have hdiv_lt : (BitVec.ofNat 32 (elem v 32 j)).toInt / (2 ^ 23 : Int) < (2 ^ 31 : Int) := by omega
  split at h1 <;> omega

private theorem lane_srl64_32 (v : Nat) {k : Nat} (hk : k < 8) :
    elem (ExecEVEX.evalUop (.shift .srl) 64 512 (v % 2 ^ 512) 32) 64 k =
      elem v 64 k / 2 ^ 32 := by
  dsimp only [ExecEVEX.evalUop, ExecAVX.pshiftV, ExecSSE.pshiftOp]
  rw [elem64_perLane512_lanes64 _ _ _ hk]
  have hlt32 : ¬(32 ≥ 64) := by decide
  simp only [hlt32, ↓reduceIte]
  rw [elem64_elem128 _ _ _ (by omega), elem64_mod512 _ (by omega),
      show 2 * (k / 2) + k % 2 = k by omega]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt (v / 2 ^ (64 * k)) (Nat.two_pow_pos 64); unfold elem; omega)

private theorem lane_muldq_ev (v1 zbar_v old : Nat) (b : Nat → BitVec 32) (zbar : BitVec 32)
    (hb : ∀ j < 16, elem v1 32 j = (b j).toNat)
    (hz : ∀ j < 16, elem zbar_v 32 j = zbar.toNat)
    {k : Nat} (hk : k < 8) :
    elem (ExecEVEX.evalOp (.pint (.muldq true)) 64 512 old (v1 % 2 ^ 512) (zbar_v % 2 ^ 512)) 64 k =
      (BitVec.signExtend 64 (b (2 * k)) * BitVec.signExtend 64 zbar).toNat := by
  dsimp only [ExecEVEX.evalOp, ExecAVX.pintV, ExecAVX.countOp]
  simp only [Bool.false_eq_true, ↓reduceIte, ExecSSE.pintOp]
  rw [elem64_perLane512_lanes64 _ _ _ hk]
  unfold ExecSSE.sel
  rw [elem32_elem128 _ _ _ (by omega), elem32_elem128 _ _ _ (by omega),
      elem32_mod512 _ (by omega), elem32_mod512 _ (by omega),
      show 4 * (k / 2) + 2 * (k % 2) = 2 * k by omega,
      hb (2 * k) (by omega), hz (2 * k) (by omega),
      truncInt64_mul_eq, Nat.mod_eq_of_lt (BitVec.isLt _)]

/-! ## 1. `mldsa_reduce_avx512` (0x204e40, 49B, 8 instructions) -/

private theorem fetch_windowRed {off : Nat} (hoff : off < codeRedLen) :
    program.fetch (baseRed + off) = some (windowRed off) := by
  simp only [program, Program.fetch, Program.fetchIn, baseCan, baseInv, baseNtt, baseInvNtt, baseRed, codeRedLen, windowRed] at hoff ⊢
  have hlenCan : codeCan.length = 36 := by decide
  have hlenInv : codeInv.length = 111 := by decide
  have hlenNtt : codeNtt.length = 5 := by decide
  have hlenInvNtt : codeInvNtt.length = 3718 := codeInvNtt_length
  have hlenRed : codeRed.length = 49 := by decide
  have h1 : ¬ (0x203f00 ≤ 0x204e40 + off ∧ 0x204e40 + off < 0x203f00 + codeCan.length) := by omega
  have h2 : ¬ (0x203f30 ≤ 0x204e40 + off ∧ 0x204e40 + off < 0x203f30 + codeInv.length) := by omega
  have h3 : ¬ (0x203fa0 ≤ 0x204e40 + off ∧ 0x204e40 + off < 0x203fa0 + codeNtt.length) := by omega
  have h4 : ¬ (0x203fb0 ≤ 0x204e40 + off ∧ 0x204e40 + off < 0x203fb0 + codeInvNtt.length) := by omega
  have hle : 0x204e40 ≤ 0x204e40 + off := Nat.le_add_right _ _
  have hlt : 0x204e40 + off < 0x204e40 + codeRed.length := by omega
  simp [h1, h2, h3, h4, hle, hlt]

private theorem ripRed_toNat {off : Nat} (hoff : off ≤ codeRedLen) :
    (BitVec.ofNat 64 (baseRed + off)).toNat = baseRed + off := by
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by dsimp only [baseRed, codeRedLen] at *; omega)

private theorem ripRed_ne_exit {off : Nat} (hoff : off ≤ codeRedLen) :
    (BitVec.ofNat 64 (baseRed + off)).toNat ≠ program.exitAddr := by
  rw [ripRed_toNat hoff]; simp only [baseRed, program]; omega

private theorem next_ripRed_eq (off len : Nat) (hoff : off + len ≤ codeRedLen) :
    BitVec.ofNat 64 (((BitVec.ofNat 64 (baseRed + off)).toNat + len) % 2 ^ 64) =
      BitVec.ofNat 64 (baseRed + (off + len)) := by
  rw [ripRed_toNat (by omega)]
  have hlt : baseRed + off + len < 2 ^ 64 := by dsimp only [baseRed, codeRedLen] at *; omega
  rw [Nat.mod_eq_of_lt hlt, Nat.add_assoc]

private theorem eaNat_red_half23 (s : State) :
    eaNat s (BitVec.ofNat 64 (baseRed + 16))
      { base := none, index := none, scale := 0, disp := 18446744073709531960, rip := true, fs := false } = 0x200188 := by
  simp only [eaNat, ea, eaOff, baseRed, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero]

private theorem eaNat_red_negQ (s : State) :
    eaNat s (BitVec.ofNat 64 (baseRed + 33))
      { base := none, index := none, scale := 0, disp := 18446744073709531995, rip := true, fs := false } = 0x2001bc := by
  simp only [eaNat, ea, eaOff, baseRed, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero]

private theorem run_stepRed_zmm {n off len d : Nat} {s : State} {v : Nat}
    (hoff : off < codeRedLen) (hnext : off + len ≤ codeRedLen)
    (hrip : s.rip = BitVec.ofNat 64 (baseRed + off))
    (hstep : Janus.Amd64.step (windowRed off) s =
      .ok { ExecEVEX.setZ s 512 d v with rip := BitVec.ofNat 64 (baseRed + (off + len)) }) :
    ∃ s', program.run (n + 1) s = program.run n s' ∧
      s'.rip = BitVec.ofNat 64 (baseRed + (off + len)) ∧
      s'.mem = s.mem ∧ s'.regs = s.regs ∧
      s'.zmm d = v % 2 ^ 512 ∧ (∀ m, m ≠ d → s'.zmm m = s.zmm m) := by
  refine ⟨{ ExecEVEX.setZ s 512 d v with rip := BitVec.ofNat 64 (baseRed + (off + len)) }, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · exact Program.run_succ_step
      (by rw [hrip]; exact ripRed_ne_exit (by omega))
      (stub_none _)
      (by rw [hrip, ripRed_toNat (by omega)]; exact fetch_windowRed hoff)
      hstep
  · simpa [State.zmm, State.ymm] using zmm_setZ_self s d v
  · intro m hm; simpa [State.zmm, State.ymm] using zmm_setZ_ne s hm v

/-- **Binary correctness of live-linked `mldsa_reduce_avx512` (49 bytes at `0x204e40`).** -/
theorem mldsa_reduce_avx512_correct
    (s0 : State) (Pa SP : Nat) (a : Nat → BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 baseRed)
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pa)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPa_hi : Pa + 64 ≤ 2 ^ 47)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPa_r : s0.mem.accessible Pa 64 false = true)
    (hPa_w : s0.mem.accessible Pa 64 true = true)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hSP_disj : SP + 8 ≤ Pa ∨ Pa + 64 ≤ SP)
    (hRoHalf_r : s0.mem.accessible 0x200188 4 false = true)
    (hRoNegQ_r : s0.mem.accessible 0x2001bc 4 false = true)
    (hRoHalf_val : s0.mem.readLE 0x200188 4 = 0x00400000)
    (hRoNegQ_val : s0.mem.readLE 0x2001bc 4 = 0xff801fff)
    (ha : ∀ j < 16, s0.mem.readLE (Pa + 4 * j) 4 = (a j).toNat)
    (hret : s0.mem.readLE SP 8 = 0) :
    ∃ sF, program.run 9 s0 = .ok (.returned sF) ∧
      (∀ j < 16, BitVec.ofNat 32 (sF.mem.readLE (Pa + 4 * j) 4) = reduceLane (a j)) ∧
      sF.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ addr, (addr < Pa ∨ Pa + 64 ≤ addr) → sF.mem.bytes addr = s0.mem.bytes addr) ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), sF.regs r = s0.regs r) := by
  have hPa_64 : Pa < 2 ^ 64 := by omega
  have hSP_64 : SP < 2 ^ 64 := by omega
  have hrip0 : s0.rip = BitVec.ofNat 64 (baseRed + 0) := by simpa using hrip
  -- Step 0: vmovdqu64 (%rdi), %zmm0
  let v0 := s0.mem.readLE Pa 64
  have hs0_step : Janus.Amd64.step (windowRed 0) s0 =
      .ok { ExecEVEX.setZ s0 512 0 v0 with rip := BitVec.ofNat 64 (baseRed + 6) } := by
    rw [step_of_decode decodeRed_0]
    simp only [exec, hrip0, next_ripRed_eq 0 6 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
      eaNat_reg0 s0 _ 7 Pa hrdi hPa_64, load, show ¬(Pa + 64 > 2 ^ 47) by omega, hPa_r,
      Bool.false_eq_true, false_and, ↓reduceIte, ExecEVEX.done, ExecEVEX.merge,
      show 512 / 8 = 64 from rfl, v0]
    rfl
  obtain ⟨s1, hrun1, hs1_rip, hs1_mem, hs1_regs, hs1_z0, _⟩ :=
    run_stepRed_zmm (n := 8) (off := 0) (len := 6) (by decide) (by decide) hrip0 hs0_step
  -- Step 1: vpaddd 0x200188(%rip){1to16}, %zmm0, %zmm1
  let v1 := ExecEVEX.evalOp (.pint (.add 32)) 32 512 (s1.zmm 1) (v0 % 2 ^ 512) (ExecEVEX.repl 32 512 0x00400000)
  have hs1_step : Janus.Amd64.step (windowRed 6) s1 =
      .ok { ExecEVEX.setZ s1 512 1 v1 with rip := BitVec.ofNat 64 (baseRed + 16) } := by
    rw [step_of_decode decodeRed_1]
    simp only [exec, hs1_rip, next_ripRed_eq 6 10 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
      ExecEVEX.EOp.count, ExecAVX.countOp, eaNat_red_half23, load,
      show ¬(0x200188 + 4 > 2 ^ 47) by decide, hs1_mem, hRoHalf_r, hRoHalf_val,
      Bool.false_eq_true, ↓reduceIte, ExecEVEX.getZ, hs1_z0, ExecEVEX.done, ExecEVEX.merge, v1]
    rfl
  obtain ⟨s2, hrun2, hs2_rip, hs2_mem, hs2_regs, hs2_z1, hs2_other⟩ :=
    run_stepRed_zmm (n := 7) (off := 6) (len := 10) (by decide) (by decide) hs1_rip hs1_step
  -- Step 2: vpsrad $0x17, %zmm1, %zmm1
  let v2 := ExecEVEX.evalUop (.shift .sra) 32 512 (v1 % 2 ^ 512) 23
  have hs2_step : Janus.Amd64.step (windowRed 16) s2 =
      .ok { ExecEVEX.setZ s2 512 1 v2 with rip := BitVec.ofNat 64 (baseRed + 23) } := by
    rw [step_of_decode decodeRed_2]
    simp only [exec, hs2_rip, next_ripRed_eq 16 7 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
      ExecEVEX.getZ, hs2_z1, ↓reduceIte, ExecEVEX.done, ExecEVEX.merge, v2]
  obtain ⟨s3, hrun3, hs3_rip, hs3_mem, hs3_regs, hs3_z1, hs3_other⟩ :=
    run_stepRed_zmm (n := 6) (off := 16) (len := 7) (by decide) (by decide) hs2_rip hs2_step
  -- Step 3: vpmulld 0x2001bc(%rip){1to16}, %zmm1, %zmm1
  let v3 := ExecEVEX.evalOp (.pint (.mull 32)) 32 512 (v2 % 2 ^ 512) (v2 % 2 ^ 512) (ExecEVEX.repl 32 512 0xff801fff)
  have hs3_step : Janus.Amd64.step (windowRed 23) s3 =
      .ok { ExecEVEX.setZ s3 512 1 v3 with rip := BitVec.ofNat 64 (baseRed + 33) } := by
    rw [step_of_decode decodeRed_3]
    simp only [exec, hs3_rip, next_ripRed_eq 23 10 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
      ExecEVEX.EOp.count, ExecAVX.countOp, eaNat_red_negQ, load,
      show ¬(0x2001bc + 4 > 2 ^ 47) by decide, hs3_mem, hs2_mem, hs1_mem,
      hRoNegQ_r, hRoNegQ_val, Bool.false_eq_true, ↓reduceIte, ExecEVEX.getZ, hs3_z1,
      ExecEVEX.done, ExecEVEX.merge, v3]
    rfl
  obtain ⟨s4, hrun4, hs4_rip, hs4_mem, hs4_regs, hs4_z1, hs4_other⟩ :=
    run_stepRed_zmm (n := 5) (off := 23) (len := 10) (by decide) (by decide) hs3_rip hs3_step
  -- Step 4: vpaddd %zmm0, %zmm1, %zmm0
  have hs4_z0 : s4.zmm 0 = v0 % 2 ^ 512 := by
    rw [hs4_other 0 (by decide), hs3_other 0 (by decide), hs2_other 0 (by decide), hs1_z0]
  let v4 := ExecEVEX.evalOp (.pint (.add 32)) 32 512 (v0 % 2 ^ 512) (v3 % 2 ^ 512) (v0 % 2 ^ 512)
  have hs4_step : Janus.Amd64.step (windowRed 33) s4 =
      .ok { ExecEVEX.setZ s4 512 0 v4 with rip := BitVec.ofNat 64 (baseRed + 39) } := by
    rw [step_of_decode decodeRed_4]
    simp only [exec, hs4_rip, next_ripRed_eq 33 6 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
      ExecEVEX.EOp.count, ExecAVX.countOp, ExecEVEX.getZ, hs4_z1, hs4_z0,
      Bool.false_eq_true, ↓reduceIte, ExecEVEX.done, ExecEVEX.merge, v4]
  obtain ⟨s5, hrun5, hs5_rip, hs5_mem, hs5_regs, hs5_z0, _⟩ :=
    run_stepRed_zmm (n := 4) (off := 33) (len := 6) (by decide) (by decide) hs4_rip hs4_step
  -- Step 5: vmovdqu64 %zmm0, (%rdi)
  have hs5_mem_eq : s5.mem = s0.mem := by rw [hs5_mem, hs4_mem, hs3_mem, hs2_mem, hs1_mem]
  have hs5_regs_eq : s5.regs = s0.regs := by rw [hs5_regs, hs4_regs, hs3_regs, hs2_regs, hs1_regs]
  let mem1 : Memory := s0.mem.writeLE Pa 64 (v4 % 2 ^ 512)
  let s6 : State := { s5 with mem := mem1, rip := BitVec.ofNat 64 (baseRed + 45) }
  have hrun6 : program.run 4 s5 = program.run 3 s6 := by
    refine Program.run_succ_step (by rw [hs5_rip]; exact ripRed_ne_exit (by decide)) (stub_none _)
      (by rw [hs5_rip, ripRed_toNat (by decide)]; exact fetch_windowRed (by decide)) ?_
    rw [step_of_decode decodeRed_5]
    simp only [exec, ExecEVEX.exec, ExecEVEX.stMasked, ExecEVEX.getZ, store,
      hs5_rip, next_ripRed_eq 39 6 (by decide),
      eaNat_reg0 s5 _ 7 Pa (by rw [hs5_regs_eq]; exact hrdi) hPa_64,
      hs5_mem_eq, hs5_z0, hPa_r, hPa_w, show ¬(Pa + 64 > 2 ^ 47) by omega,
      Bool.false_eq_true, false_and, ↓reduceIte, show 512 / 8 = 64 from rfl]
    rfl
  -- Step 6: vzeroupper
  let s7 : State :=
    { s6 with
      ymmHi := fun i => if i < 16 then 0 else s6.ymmHi i
      zmmHi := fun i => if i < 16 then 0 else s6.zmmHi i
      rip := BitVec.ofNat 64 (baseRed + 48) }
  have hrun7 : program.run 3 s6 = program.run 2 s7 := by
    refine Program.run_succ_step (ripRed_ne_exit (by decide)) (stub_none _)
      (by rw [ripRed_toNat (by decide)]; exact fetch_windowRed (by decide)) ?_
    rw [step_of_decode decodeRed_6]
    simp only [exec, show s6.rip = BitVec.ofNat 64 (baseRed + 45) from rfl,
      next_ripRed_eq 45 3 (by decide), State.setRip]
    rfl
  -- Step 7: ret 0
  have hSP_r1 : mem1.accessible SP 8 false = true := by simpa [mem1, accessible_writeLE] using hSP_r
  have hSP_read : mem1.readLE SP 8 = 0 := by
    rw [readLE_writeLE_of_disjoint (m := s0.mem) (v4 % 2 ^ 512) hSP_disj]; exact hret
  let s8 : State := (s7.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0)
  have hrun8 : program.run 2 s7 = program.run 1 s8 := by
    refine Program.run_succ_step (ripRed_ne_exit (by decide)) (stub_none _)
      (by rw [ripRed_toNat (by decide)]; exact fetch_windowRed (by decide)) ?_
    rw [step_of_decode decodeRed_7]
    have hsp7 : s7.regs 4 = BitVec.ofNat 64 SP := by change s5.regs 4 = _; rw [hs5_regs_eq]; exact hrsp
    have hsp_add : BitVec.ofNat 64 SP + BitVec.ofNat 64 (8 + 0) = BitVec.ofNat 64 (SP + 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSP_64]
    simp only [exec, load, branchTo, hsp7, show s7.mem = mem1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hSP_64, show ¬(SP + 8 > 2 ^ 47) by omega, hSP_r1, hSP_read, hsp_add,
      show ¬(0 > 2 ^ 47) by decide, ↓reduceIte, s8]
    rfl
  have hrun9 : program.run 1 s8 = .ok (.returned s8) := by
    simp only [Program.run, program, s8, State.setRip, BitVec.toNat_ofNat, Nat.zero_mod, ↓reduceIte]
  -- Lane algebra
  have hv0_lane : ∀ j < 16, elem v0 32 j = (a j).toNat := by
    intro j hj; dsimp only [v0]; rw [elem32_readLE64 s0.mem Pa hj]; exact ha j hj
  have hv4_lane : ∀ j < 16, elem v4 32 j = (reduceLane (a j)).toNat := by
    intro j hj
    have hv1j : elem v1 32 j = (a j + half23).toNat := by
      dsimp only [v1]
      rw [lane_add32_raw _ _ _ hj, hv0_lane j hj, elem32_repl512 _ hj, BitVec.toNat_add]
      rfl
    have hv2j : elem v2 32 j = (BitVec.sshiftRight (a j + half23) 23).toNat := by
      dsimp only [v2]; rw [lane_sra32_23 _ hj, hv1j, bv32_ofNat_toNat]
    have hv3j : elem v3 32 j = (BitVec.sshiftRight (a j + half23) 23 * negQ32).toNat := by
      dsimp only [v3]
      rw [lane_mull32 _ _ _ hj, hv2j, elem32_repl512 _ hj, BitVec.toNat_mul]
      rfl
    dsimp only [v4, reduceLane]
    rw [lane_add32 _ _ _ hj, hv3j, hv0_lane j hj, BitVec.toNat_add, Nat.add_comm]
  refine ⟨s8, by rw [hrun1, hrun2, hrun3, hrun4, hrun5, hrun6, hrun7, hrun8, hrun9], ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hread : mem1.readLE Pa 64 = v4 % 2 ^ 512 := by
      have h1' := readLE_writeLE_self s0.mem Pa 64 (v4 % 2 ^ 512)
      rw [pow256_64] at h1'
      simpa [mem1, Nat.mod_mod] using h1'
    have hlane : s8.mem.readLE (Pa + 4 * j) 4 = (reduceLane (a j)).toNat := by
      change mem1.readLE (Pa + 4 * j) 4 = _
      rw [← elem32_readLE64 mem1 Pa hj, hread, elem32_mod512 _ hj, hv4_lane j hj]
    rw [hlane]; exact bv32_ofNat_toNat _
  · simp [s8, State.setRip, State.setReg]
  · intro addr hna
    change mem1.bytes addr = s0.mem.bytes addr
    exact bytes_writeLE_outside (m := s0.mem) hna
  · intro r hr
    change (if r = 4 then BitVec.ofNat 64 (SP + 8) else s5.regs r) = s0.regs r
    rw [hs5_regs_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## 2. `mldsa_canonical_centered_avx512` (0x203f00, 36B, 7 instructions) -/

private theorem fetch_windowCan {off : Nat} (hoff : off < codeCanLen) :
    program.fetch (baseCan + off) = some (windowCan off) := by
  simp only [program, Program.fetch, Program.fetchIn, baseCan, codeCanLen, windowCan] at hoff ⊢
  have hlenCan : codeCan.length = 36 := by decide
  have hle : 0x203f00 ≤ 0x203f00 + off := Nat.le_add_right _ _
  have hlt : 0x203f00 + off < 0x203f00 + codeCan.length := by omega
  simp [hle, hlt]

private theorem ripCan_toNat {off : Nat} (hoff : off ≤ codeCanLen) :
    (BitVec.ofNat 64 (baseCan + off)).toNat = baseCan + off := by
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by dsimp only [baseCan, codeCanLen] at *; omega)

private theorem ripCan_ne_exit {off : Nat} (hoff : off ≤ codeCanLen) :
    (BitVec.ofNat 64 (baseCan + off)).toNat ≠ program.exitAddr := by
  rw [ripCan_toNat hoff]; simp only [baseCan, program]; omega

private theorem next_ripCan_eq (off len : Nat) (hoff : off + len ≤ codeCanLen) :
    BitVec.ofNat 64 (((BitVec.ofNat 64 (baseCan + off)).toNat + len) % 2 ^ 64) =
      BitVec.ofNat 64 (baseCan + (off + len)) := by
  rw [ripCan_toNat (by omega)]
  have hlt : baseCan + off + len < 2 ^ 64 := by dsimp only [baseCan, codeCanLen] at *; omega
  rw [Nat.mod_eq_of_lt hlt, Nat.add_assoc]

private theorem eaNat_can_posQ (s : State) :
    eaNat s (BitVec.ofNat 64 (baseCan + 26))
      { base := none, index := none, scale := 0, disp := 18446744073709535926, rip := true, fs := false } = 0x2001d0 := by
  simp only [eaNat, ea, eaOff, baseCan, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero]

private theorem bit_maskN (n : Nat) (p : Nat → Bool) {j : Nat} (hj : j < n) :
    ExecSSE.maskN n p / 2 ^ j % 2 = if p j then 1 else 0 := by
  unfold ExecSSE.maskN
  have h := elem_ofElems (e := 1) (n := n) (j := j) (by decide) hj (fun i => (p i).toNat)
  unfold elem at h
  simp only [Nat.one_mul, Nat.pow_one] at h
  rw [h]
  cases p j <;> decide

private theorem maskN_lt (n : Nat) (p : Nat → Bool) : ExecSSE.maskN n p < 2 ^ n := by
  unfold ExecSSE.maskN
  simpa using ofElems_lt' 1 n (fun i => (p i).toNat)

private theorem writeMasked_accessible (m : Memory) (Pa : Nat) (p : Nat → Bool) (v : Nat) :
    ∀ n addr sz w, (ExecAVX.writeMasked m Pa 4 p v n).accessible addr sz w = m.accessible addr sz w := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro addr sz w
    unfold ExecAVX.writeMasked
    split
    · rw [accessible_writeLE]; exact ih addr sz w
    · exact ih addr sz w

private theorem writeMasked_bytes_outside (m : Memory) (Pa : Nat) (p : Nat → Bool) (v : Nat) :
    ∀ n addr, (addr < Pa ∨ Pa + 4 * n ≤ addr) →
      (ExecAVX.writeMasked m Pa 4 p v n).bytes addr = m.bytes addr := by
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro addr hout
    unfold ExecAVX.writeMasked
    split
    · rw [bytes_writeLE_outside (m := ExecAVX.writeMasked m Pa 4 p v k) (by omega : addr < Pa + k * 4 ∨ Pa + k * 4 + 4 ≤ addr)]
      exact ih addr (by omega)
    · exact ih addr (by omega)

private theorem writeMasked_readLE_disjoint (m : Memory) (Pa : Nat) (p : Nat → Bool) (v : Nat) :
    ∀ n SP sz, (SP + sz ≤ Pa ∨ Pa + 4 * n ≤ SP) →
      (ExecAVX.writeMasked m Pa 4 p v n).readLE SP sz = m.readLE SP sz := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro SP sz hdisj
    unfold ExecAVX.writeMasked
    split
    · rw [readLE_writeLE_of_disjoint (m := ExecAVX.writeMasked m Pa 4 p v k) _ (by omega)]
      exact ih SP sz (by omega)
    · exact ih SP sz (by omega)

private theorem writeMasked_readLE_lane (m : Memory) (Pa : Nat) (p : Nat → Bool) (v : Nat) :
    ∀ n j, (ExecAVX.writeMasked m Pa 4 p v n).readLE (Pa + 4 * j) 4 =
      if j < n ∧ p j = true then elem v 32 j else m.readLE (Pa + 4 * j) 4 := by
  intro n
  induction n with
  | zero => intro j; simp [ExecAVX.writeMasked]
  | succ k ih =>
    intro j
    unfold ExecAVX.writeMasked
    by_cases hjk : j = k
    · subst hjk
      cases hpj : p j <;> simp [hpj]
      · rw [ih j]; simp
      · have haddr : Pa + j * 4 = Pa + 4 * j := by omega
        rw [haddr, readLE_writeLE_self, pow256_4]
        exact Nat.mod_eq_of_lt (Nat.mod_lt _ (Nat.two_pow_pos 32))
    · have hdisj : Pa + 4 * j + 4 ≤ Pa + k * 4 ∨ Pa + k * 4 + 4 ≤ Pa + 4 * j := by omega
      cases hpk : p k <;> simp [hpk]
      · rw [ih j]; by_cases hlt : j < k <;> simp [hlt, show j < k + 1 ↔ j < k by omega]
      · rw [readLE_writeLE_of_disjoint (m := ExecAVX.writeMasked m Pa 4 p v k) _ hdisj, ih j]
        by_cases hlt : j < k <;> simp [hlt, show j < k + 1 ↔ j < k by omega]

private theorem allN_true_of (n : Nat) (f : Nat → Bool) (hf : ∀ i < n, f i = true) :
    ExecSSE.allN n f = true := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold ExecSSE.allN
    rw [ih (fun i hi => hf i (by omega)), hf k (by omega)]
    rfl

private theorem accessible_sub (m : Memory) (Pa : Nat) (w : Bool) (h : m.accessible Pa 64 w = true)
    {i : Nat} (hi : i < 16) : m.accessible (Pa + i * 4) 4 w = true := by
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

/-- **Binary correctness of live-linked `mldsa_canonical_centered_avx512` (36 bytes at `0x203f00`).** -/
theorem mldsa_canonical_centered_avx512_correct
    (s0 : State) (Pa SP : Nat) (a : Nat → BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 baseCan)
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pa)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPa_hi : Pa + 64 ≤ 2 ^ 47)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPa_r : s0.mem.accessible Pa 64 false = true)
    (hPa_w : s0.mem.accessible Pa 64 true = true)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hSP_disj : SP + 8 ≤ Pa ∨ Pa + 64 ≤ SP)
    (hRoPosQ_r : s0.mem.accessible 0x2001d0 4 false = true)
    (hRoPosQ_val : s0.mem.readLE 0x2001d0 4 = 0x007fe001)
    (ha : ∀ j < 16, s0.mem.readLE (Pa + 4 * j) 4 = (a j).toNat)
    (hret : s0.mem.readLE SP 8 = 0) :
    ∃ sF, program.run 8 s0 = .ok (.returned sF) ∧
      (∀ j < 16, BitVec.ofNat 32 (sF.mem.readLE (Pa + 4 * j) 4) = canonicalCenteredLane (a j)) ∧
      sF.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ addr, (addr < Pa ∨ Pa + 64 ≤ addr) → sF.mem.bytes addr = s0.mem.bytes addr) ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), sF.regs r = s0.regs r) := by
  have hPa_64 : Pa < 2 ^ 64 := by omega
  have hSP_64 : SP < 2 ^ 64 := by omega
  have hrip0 : s0.rip = BitVec.ofNat 64 (baseCan + 0) := by simpa using hrip
  -- Step 0: vmovdqu64 (%rdi), %zmm0
  let v0 := s0.mem.readLE Pa 64
  let s1 : State := { ExecEVEX.setZ s0 512 0 v0 with rip := BitVec.ofNat 64 (baseCan + 6) }
  have hrun1 : program.run 8 s0 = program.run 7 s1 := by
    refine Program.run_succ_step (by rw [hrip0]; exact ripCan_ne_exit (by decide)) (stub_none _)
      (by rw [hrip0, ripCan_toNat (by decide)]; exact fetch_windowCan (by decide)) ?_
    rw [step_of_decode decodeCan_0]
    simp only [exec, hrip0, next_ripCan_eq 0 6 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
      eaNat_reg0 s0 _ 7 Pa hrdi hPa_64, load, show ¬(Pa + 64 > 2 ^ 47) by omega, hPa_r,
      Bool.false_eq_true, false_and, ↓reduceIte, ExecEVEX.done, ExecEVEX.merge,
      show 512 / 8 = 64 from rfl, s1, v0]
    rfl
  have hs1_z0 : s1.zmm 0 = v0 % 2 ^ 512 := by simpa [s1, State.zmm, State.ymm] using zmm_setZ_self s0 0 v0
  -- Step 1: vpxor %xmm1, %xmm1, %xmm1 (sets zmm1 := 0)
  let s2 : State := (s1.setV 128 1 0).setRip (BitVec.ofNat 64 (baseCan + 10))
  have hrun2 : program.run 7 s1 = program.run 6 s2 := by
    refine Program.run_succ_step (ripCan_ne_exit (by decide)) (stub_none _)
      (by rw [ripCan_toNat (by decide)]; exact fetch_windowCan (by decide)) ?_
    rw [step_of_decode decodeCan_1]
    simp only [exec, show s1.rip = BitVec.ofNat 64 (baseCan + 6) from rfl,
      next_ripCan_eq 6 4 (by decide), readV, vecBin, Nat.xor_self, s2]
  have hs2_rip : s2.rip = BitVec.ofNat 64 (baseCan + 10) := rfl
  have hs2_z0 : s2.zmm 0 = v0 % 2 ^ 512 := by
    have : s2.zmm 0 = s1.zmm 0 := by
      simp [s2, State.zmm, State.ymm, State.setV, State.setXmm, State.setYmmHi, State.setZmmHi, State.setRip]
    rw [this, hs1_z0]
  have hs2_z1 : s2.zmm 1 = 0 := by
    simp [s2, State.zmm, State.ymm, State.setV, State.setXmm, State.setYmmHi, State.setZmmHi, State.setRip, ymmJoin]
  -- Step 2: vpcmpgtd %zmm0, %zmm1, %k1 (k1[j] = (0 >_s a[j]) = (a[j] < 0))
  let pNeg : Nat → Bool := fun i => ExecEVEX.icmp true 6 32 (elem 0 32 i) (elem (v0 % 2 ^ 512) 32 i)
  let kVal : Nat := ExecSSE.maskN 16 pNeg
  let s3 : State := { ExecEVEX.setK s2 1 kVal with rip := BitVec.ofNat 64 (baseCan + 16) }
  have hrun3 : program.run 6 s2 = program.run 5 s3 := by
    refine Program.run_succ_step (by rw [hs2_rip]; exact ripCan_ne_exit (by decide)) (stub_none _)
      (by rw [hs2_rip, ripCan_toNat (by decide)]; exact fetch_windowCan (by decide)) ?_
    rw [step_of_decode decodeCan_2]
    simp only [exec, show s2.rip = BitVec.ofNat 64 (baseCan + 10) from rfl,
      next_ripCan_eq 10 6 (by decide), ExecEVEX.exec, ExecEVEX.rdV, ExecEVEX.getZ,
      hs2_z0, hs2_z1, ExecEVEX.selected, beq_self_eq_true, Bool.true_or, Bool.true_and,
      ↓reduceIte, s3, kVal, pNeg]
  -- Step 3: vpaddd 0x200160(%rip){1to16}, %zmm0, %zmm0
  let v3 := ExecEVEX.evalOp (.pint (.add 32)) 32 512 (v0 % 2 ^ 512) (v0 % 2 ^ 512) (ExecEVEX.repl 32 512 0x007fe001)
  let s4 : State := { ExecEVEX.setZ s3 512 0 v3 with rip := BitVec.ofNat 64 (baseCan + 26) }
  have hrun4 : program.run 5 s3 = program.run 4 s4 := by
    refine Program.run_succ_step (ripCan_ne_exit (by decide)) (stub_none _)
      (by rw [ripCan_toNat (by decide)]; exact fetch_windowCan (by decide)) ?_
    rw [step_of_decode decodeCan_3]
    simp only [exec, show s3.rip = BitVec.ofNat 64 (baseCan + 16) from rfl,
      next_ripCan_eq 16 10 (by decide), ExecEVEX.exec, ExecEVEX.rdV, ExecEVEX.EOp.count,
      ExecAVX.countOp, eaNat_can_posQ, load, show ¬(0x2001d0 + 4 > 2 ^ 47) by decide,
      show s3.mem = s0.mem from rfl, hRoPosQ_r, hRoPosQ_val, Bool.false_eq_true, ↓reduceIte,
      ExecEVEX.getZ, show s3.zmm 0 = v0 % 2 ^ 512 from hs2_z0, ExecEVEX.done, ExecEVEX.merge, s4, v3]
    rfl
  have hs4_z0 : s4.zmm 0 = v3 % 2 ^ 512 := by simpa [s4, State.zmm, State.ymm] using zmm_setZ_self s3 0 v3
  have hs4_kb : ∀ i < 16, ExecEVEX.kb s4 1 i = pNeg i := by
    intro i hi
    unfold ExecEVEX.kb
    have hk1 : (s4.kreg 1).toNat = kVal := by
      change (BitVec.ofNat 64 kVal).toNat = kVal
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (maskN_lt 16 pNeg) (by decide))
    rw [hk1, bit_maskN 16 pNeg hi]
    cases pNeg i <;> decide
  -- Step 4: vmovdqu32 %zmm0, (%rdi){%k1}
  let mem1 : Memory := ExecAVX.writeMasked s0.mem Pa 4 (fun i => ExecEVEX.kb s4 1 i) (v3 % 2 ^ 512) 16
  let s5 : State := { s4 with mem := mem1, rip := BitVec.ofNat 64 (baseCan + 32) }
  have hrun5 : program.run 4 s4 = program.run 3 s5 := by
    refine Program.run_succ_step (ripCan_ne_exit (by decide)) (stub_none _)
      (by rw [ripCan_toNat (by decide)]; exact fetch_windowCan (by decide)) ?_
    rw [step_of_decode decodeCan_4]
    have hall_r : ExecSSE.allN 16 (fun i => !ExecEVEX.kb s4 1 i || s0.mem.accessible (Pa + i * 4) 4 false) = true :=
      allN_true_of 16 _ fun i hi => by rw [accessible_sub s0.mem Pa false hPa_r hi, Bool.or_true]
    have hall_w : ExecSSE.allN 16 (fun i => !ExecEVEX.kb s4 1 i || s0.mem.accessible (Pa + i * 4) 4 true) = true :=
      allN_true_of 16 _ fun i hi => by rw [accessible_sub s0.mem Pa true hPa_w hi, Bool.or_true]
    simp only [exec, show s4.rip = BitVec.ofNat 64 (baseCan + 26) from rfl,
      next_ripCan_eq 26 6 (by decide), ExecEVEX.exec, ExecEVEX.stMasked,
      eaNat_reg0 s4 _ 7 Pa hrdi hPa_64, show ¬(Pa + 64 > 2 ^ 47) by omega,
      show s4.mem = s0.mem from rfl, hall_r, hall_w, Bool.false_eq_true, false_and, ↓reduceIte,
      ExecEVEX.getZ, hs4_z0, show 512 / 8 = 64 from rfl, show 32 / 8 = 4 from rfl,
      show 512 / 32 = 16 from rfl, s5, mem1]
    rfl
  -- Step 5: vzeroupper
  let s6 : State :=
    { s5 with
      ymmHi := fun i => if i < 16 then 0 else s5.ymmHi i
      zmmHi := fun i => if i < 16 then 0 else s5.zmmHi i
      rip := BitVec.ofNat 64 (baseCan + 35) }
  have hrun6 : program.run 3 s5 = program.run 2 s6 := by
    refine Program.run_succ_step (ripCan_ne_exit (by decide)) (stub_none _)
      (by rw [ripCan_toNat (by decide)]; exact fetch_windowCan (by decide)) ?_
    rw [step_of_decode decodeCan_5]
    simp only [exec, show s5.rip = BitVec.ofNat 64 (baseCan + 32) from rfl,
      next_ripCan_eq 32 3 (by decide), State.setRip]
    rfl
  -- Step 6: ret 0
  have hSP_r1 : mem1.accessible SP 8 false = true := by
    dsimp only [mem1]; rw [writeMasked_accessible]; exact hSP_r
  have hSP_read : mem1.readLE SP 8 = 0 := by
    dsimp only [mem1]; rw [writeMasked_readLE_disjoint s0.mem Pa _ _ 16 SP 8 (by omega)]; exact hret
  let s7 : State := (s6.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0)
  have hrun7 : program.run 2 s6 = program.run 1 s7 := by
    refine Program.run_succ_step (ripCan_ne_exit (by decide)) (stub_none _)
      (by rw [ripCan_toNat (by decide)]; exact fetch_windowCan (by decide)) ?_
    rw [step_of_decode decodeCan_6]
    have hsp6 : s6.regs 4 = BitVec.ofNat 64 SP := hrsp
    have hsp_add : BitVec.ofNat 64 SP + BitVec.ofNat 64 (8 + 0) = BitVec.ofNat 64 (SP + 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSP_64]
    simp only [exec, load, branchTo, hsp6, show s6.mem = mem1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hSP_64, show ¬(SP + 8 > 2 ^ 47) by omega, hSP_r1, hSP_read, hsp_add,
      show ¬(0 > 2 ^ 47) by decide, ↓reduceIte, s7]
    rfl
  have hrun8 : program.run 1 s7 = .ok (.returned s7) := by
    simp only [Program.run, program, s7, State.setRip, BitVec.toNat_ofNat, Nat.zero_mod, ↓reduceIte]
  -- Lane algebra
  have hv0_lane : ∀ j < 16, elem v0 32 j = (a j).toNat := by
    intro j hj; dsimp only [v0]; rw [elem32_readLE64 s0.mem Pa hj]; exact ha j hj
  have hpNeg_eq : ∀ j < 16, pNeg j = decide ((a j).toInt < 0) := by
    intro j hj
    dsimp only [pNeg, ExecEVEX.icmp]
    rw [elem32_mod512 _ hj, hv0_lane j hj]
    have h0 : sint 32 (elem 0 32 j) = 0 := by unfold elem sint; simp
    rw [h0, sint32_eq_toInt _ (a j).isLt, bv32_ofNat_toNat]
    by_cases h : (a j).toInt < 0 <;> simp [h] <;> omega
  refine ⟨s7, by rw [hrun1, hrun2, hrun3, hrun4, hrun5, hrun6, hrun7, hrun8], ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hlane : s7.mem.readLE (Pa + 4 * j) 4 = (canonicalCenteredLane (a j)).toNat := by
      change mem1.readLE (Pa + 4 * j) 4 = _
      dsimp only [mem1]
      rw [writeMasked_readLE_lane, hs4_kb j hj, hpNeg_eq j hj]
      unfold canonicalCenteredLane
      by_cases hneg : (a j).toInt < 0
      · simp only [hj, hneg, decide_true, and_self, ↓reduceIte]
        rw [elem32_mod512 _ hj]
        dsimp only [v3]
        rw [lane_add32_raw _ _ _ hj, hv0_lane j hj, elem32_repl512 _ hj, BitVec.toNat_add]
        rfl
      · simp only [hj, hneg, decide_false, and_false, ↓reduceIte]
        exact ha j hj
    rw [hlane]; exact bv32_ofNat_toNat _
  · simp [s7, State.setRip, State.setReg]
  · intro addr hna
    change mem1.bytes addr = s0.mem.bytes addr
    exact writeMasked_bytes_outside s0.mem Pa _ _ 16 addr (by omega)
  · intro r hr
    change (if r = 4 then BitVec.ofNat 64 (SP + 8) else s0.regs r) = s0.regs r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end MldsaAvx512X86
