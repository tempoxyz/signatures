/-
Binary-level correctness proof of live-linked `mldsa_inv_butterfly_avx512`
(16-lane AVX-512 Shoup Gentleman-Sande inverse butterfly from RustCrypto `ml-dsa`,
111 bytes at `0x201290`) under Janus Amd64 EVEX semantics.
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

private theorem fetch_windowInv {off : Nat} (hoff : off < codeInvLen) :
    program.fetch (baseInv + off) = some (windowInv off) := by
  simp only [program, Program.fetch, Program.fetchIn, baseCan, baseInv, codeInvLen, windowInv] at hoff ⊢
  have hlenCan : codeCan.length = 36 := by decide
  have hlenInv : codeInv.length = 111 := by decide
  have h1 : ¬ (0x203e50 ≤ 0x203e80 + off ∧ 0x203e80 + off < 0x203e50 + codeCan.length) := by omega
  have hle : 0x203e80 ≤ 0x203e80 + off := Nat.le_add_right _ _
  have hlt : 0x203e80 + off < 0x203e80 + codeInv.length := by omega
  simp [h1, hle, hlt]

private theorem stub_none (a : Nat) : program.stubAt a = none := rfl

private theorem ripInv_toNat {off : Nat} (hoff : off ≤ codeInvLen) :
    (BitVec.ofNat 64 (baseInv + off)).toNat = baseInv + off := by
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by dsimp only [baseInv, codeInvLen] at *; omega)

private theorem ripInv_ne_exit {off : Nat} (hoff : off ≤ codeInvLen) :
    (BitVec.ofNat 64 (baseInv + off)).toNat ≠ program.exitAddr := by
  rw [ripInv_toNat hoff]; simp only [baseInv, program]; omega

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

private theorem eaNat_inv_hi32mask (s : State) :
    eaNat s (BitVec.ofNat 64 (baseInv + 73))
      { base := none, index := none, scale := 0, disp := 18446744073709536679, rip := true, fs := false } = 0x200470 := by
  simp only [eaNat, ea, eaOff, baseInv, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero]

private theorem eaNat_inv_negQ (s : State) :
    eaNat s (BitVec.ofNat 64 (baseInv + 83))
      { base := none, index := none, scale := 0, disp := 18446744073709535977, rip := true, fs := false } = 0x2001bc := by
  simp only [eaNat, ea, eaOff, baseInv, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero]

private theorem next_ripInv_eq (off len : Nat) (hoff : off + len ≤ codeInvLen) :
    BitVec.ofNat 64 (((BitVec.ofNat 64 (baseInv + off)).toNat + len) % 2 ^ 64) =
      BitVec.ofNat 64 (baseInv + (off + len)) := by
  rw [ripInv_toNat (by omega)]
  have hlt : baseInv + off + len < 2 ^ 64 := by dsimp only [baseInv, codeInvLen] at *; omega
  rw [Nat.mod_eq_of_lt hlt, Nat.add_assoc]

private theorem sint32_eq_toInt (x : Nat) (hx : x < 2 ^ 32) :
    sint 32 x = (BitVec.ofNat 32 x).toInt := by
  unfold sint
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
  split <;> split <;> omega

private theorem bv32_ofNat_toNat (x : BitVec 32) : BitVec.ofNat 32 x.toNat = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]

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

private theorem pow256_64 : (256 : Nat) ^ 64 = 2 ^ 512 := by
  have h8 : (256 : Nat) = 2 ^ 8 := by decide
  rw [h8, ← Nat.pow_mul]

private theorem elem32_repl512 (x : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.repl 32 512 x) 32 j = x % 2 ^ 32 :=
  elem_ofElems (by decide) hj (fun _ => x)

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

private theorem lane_srl64_32 (v : Nat) {k : Nat} (hk : k < 8) :
    elem (ExecEVEX.evalUop (.shift .srl) 64 512 (v % 2 ^ 512) 32) 64 k =
      elem v 64 k / 2 ^ 32 := by
  dsimp only [ExecEVEX.evalUop, ExecAVX.pshiftV, ExecSSE.pshiftOp]
  rw [elem64_perLane512_lanes64 _ _ _ hk]
  simp only [show ¬(32 ≥ 64) by decide, ↓reduceIte]
  rw [elem64_elem128 _ _ _ (by omega), elem64_mod512 _ (by omega),
      show 2 * (k / 2) + k % 2 = k by omega]
  exact Nat.mod_eq_of_lt (by have := Nat.mod_lt (v / 2 ^ (64 * k)) (Nat.two_pow_pos 64); unfold elem; omega)

private theorem lane_mull32 (old x y : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.evalOp (.pint (.mull 32)) 32 512 old (x % 2 ^ 512) y) 32 j =
      (elem x 32 j * elem y 32 j) % 2 ^ 32 := by
  dsimp only [ExecEVEX.evalOp, ExecAVX.pintV, ExecAVX.countOp]
  simp only [Bool.false_eq_true, ↓reduceIte, ExecSSE.pintOp]
  rw [elem32_perLane512_lanes32 _ _ _ hj,
      elem32_elem128 _ _ _ (by omega), elem32_elem128 _ _ _ (by omega),
      elem32_mod512 _ (by omega), show 4 * (j / 4) + j % 4 = j by omega]

private theorem lane_add32 (old x y : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.evalOp (.pint (.add 32)) 32 512 old (x % 2 ^ 512) (y % 2 ^ 512)) 32 j =
      (elem x 32 j + elem y 32 j) % 2 ^ 32 := by
  dsimp only [ExecEVEX.evalOp, ExecAVX.pintV, ExecAVX.countOp]
  simp only [Bool.false_eq_true, ↓reduceIte, ExecSSE.pintOp]
  rw [elem32_perLane512_lanes32 _ _ _ hj,
      elem32_elem128 _ _ _ (by omega), elem32_elem128 _ _ _ (by omega),
      elem32_mod512 _ (by omega), elem32_mod512 _ (by omega),
      show 4 * (j / 4) + j % 4 = j by omega]

private theorem lane_sub32 (old x y : Nat) {j : Nat} (hj : j < 16) :
    elem (ExecEVEX.evalOp (.pint (.sub 32)) 32 512 old (x % 2 ^ 512) (y % 2 ^ 512)) 32 j =
      (elem x 32 j + 2 ^ 32 - elem y 32 j) % 2 ^ 32 := by
  dsimp only [ExecEVEX.evalOp, ExecAVX.pintV, ExecAVX.countOp]
  simp only [Bool.false_eq_true, ↓reduceIte, ExecSSE.pintOp]
  rw [elem32_perLane512_lanes32 _ _ _ hj,
      elem32_elem128 _ _ _ (by omega), elem32_elem128 _ _ _ (by omega),
      elem32_mod512 _ (by omega), elem32_mod512 _ (by omega),
      show 4 * (j / 4) + j % 4 = j by omega]

private theorem run_stepInv_zmm {n off len d : Nat} {s : State} {v : Nat}
    (hoff : off < codeInvLen) (hnext : off + len ≤ codeInvLen)
    (hrip : s.rip = BitVec.ofNat 64 (baseInv + off))
    (hstep : Janus.Amd64.step (windowInv off) s =
      .ok { ExecEVEX.setZ s 512 d v with rip := BitVec.ofNat 64 (baseInv + (off + len)) }) :
    ∃ s', program.run (n + 1) s = program.run n s' ∧
      s'.rip = BitVec.ofNat 64 (baseInv + (off + len)) ∧
      s'.mem = s.mem ∧ s'.regs = s.regs ∧
      s'.zmm d = v % 2 ^ 512 ∧ (∀ m, m ≠ d → s'.zmm m = s.zmm m) := by
  refine ⟨{ ExecEVEX.setZ s 512 d v with rip := BitVec.ofNat 64 (baseInv + (off + len)) }, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · exact Program.run_succ_step
      (by rw [hrip]; exact ripInv_ne_exit (by omega))
      (stub_none _)
      (by rw [hrip, ripInv_toNat (by omega)]; exact fetch_windowInv hoff)
      hstep
  · simpa [State.zmm, State.ymm] using zmm_setZ_self s d v
  · intro m hm; simpa [State.zmm, State.ymm] using zmm_setZ_ne s hm v

/-- **Binary correctness of live-linked `mldsa_inv_butterfly_avx512` (111 bytes at `0x201290`).** -/
theorem mldsa_inv_butterfly_avx512_correct
    (s0 : State) (Pa Pb SP : Nat)
    (a b : Nat → BitVec 32) (z zbar : BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 baseInv)
    (hPa : s0.regs 7 = BitVec.ofNat 64 Pa)
    (hPb : s0.regs 6 = BitVec.ofNat 64 Pb)
    (hz : (s0.regs 2).truncate 32 = z)
    (hzbar : (s0.regs 1).truncate 32 = zbar)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPa_hi : Pa + 64 ≤ 2 ^ 47)
    (hPb_hi : Pb + 64 ≤ 2 ^ 47)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPa_r : s0.mem.accessible Pa 64 false = true)
    (hPa_w : s0.mem.accessible Pa 64 true = true)
    (hPb_r : s0.mem.accessible Pb 64 false = true)
    (hPb_w : s0.mem.accessible Pb 64 true = true)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hdisj_ab : Pa + 64 ≤ Pb ∨ Pb + 64 ≤ Pa)
    (hdisj_a_sp : Pa + 64 ≤ SP ∨ SP + 8 ≤ Pa)
    (hdisj_b_sp : Pb + 64 ≤ SP ∨ SP + 8 ≤ Pb)
    (hRoMask_r : s0.mem.accessible 0x200470 8 false = true)
    (hRoNegQ_r : s0.mem.accessible 0x2001bc 4 false = true)
    (hRoMask_val : s0.mem.readLE 0x200470 8 = 0xFFFFFFFF00000000)
    (hRoNegQ_val : s0.mem.readLE 0x2001bc 4 = 0xff801fff)
    (ha : ∀ j < 16, s0.mem.readLE (Pa + 4 * j) 4 = (a j).toNat)
    (hb : ∀ j < 16, s0.mem.readLE (Pb + 4 * j) 4 = (b j).toNat)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ sF, program.run 19 s0 = .ok (.returned sF) ∧
      (∀ j < 16, BitVec.ofNat 32 (sF.mem.readLE (Pa + 4 * j) 4) = (invShoupButterfly (a j) (b j) z zbar).1) ∧
      (∀ j < 16, BitVec.ofNat 32 (sF.mem.readLE (Pb + 4 * j) 4) = (invShoupButterfly (a j) (b j) z zbar).2) ∧
      sF.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ addr, (addr < Pa ∨ Pa + 64 ≤ addr) → (addr < Pb ∨ Pb + 64 ≤ addr) → sF.mem.bytes addr = s0.mem.bytes addr) ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), sF.regs r = s0.regs r) := by
  have hPa_lt : Pa < 2 ^ 64 := by omega
  have hPb_lt : Pb < 2 ^ 64 := by omega
  have hSP_lt : SP < 2 ^ 64 := by omega
  have hrip0 : s0.rip = BitVec.ofNat 64 (baseInv + 0) := by simpa using hrip
  -- Step 0: vmovdqu64 (%rdi), %zmm0
  let v0 := s0.mem.readLE Pa 64
  obtain ⟨s1, h0, hrip1, hmem1, hregs1, hz1_0, _⟩ :=
    run_stepInv_zmm (n := 18) (off := 0) (len := 6) (d := 0) (v := v0) (by decide) (by decide) hrip0 (by
      rw [step_of_decode decodeInv_0]
      simp only [exec, hrip0, next_ripInv_eq 0 6 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
        eaNat_reg0 s0 _ 7 Pa hPa hPa_lt, load, show ¬(Pa + 64 > 2 ^ 47) by omega, hPa_r,
        Bool.false_eq_true, false_and, ↓reduceIte, ExecEVEX.done, ExecEVEX.merge,
        show 512 / 8 = 64 from rfl, v0]; rfl)
  -- Step 1: vmovdqu64 (%rsi), %zmm1
  let v1 := s0.mem.readLE Pb 64
  obtain ⟨s2, h1, hrip2, hmem2, hregs2, hz2_1, hz2_ne⟩ :=
    run_stepInv_zmm (n := 17) (off := 6) (len := 6) (d := 1) (v := v1) (by decide) (by decide) hrip1 (by
      rw [step_of_decode decodeInv_1]
      simp only [exec, hrip1, next_ripInv_eq 6 6 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
        eaNat_reg0 s1 _ 6 Pb (by rw [hregs1]; exact hPb) hPb_lt, load, show ¬(Pb + 64 > 2 ^ 47) by omega,
        hmem1, hPb_r, Bool.false_eq_true, false_and, ↓reduceIte, ExecEVEX.done, ExecEVEX.merge,
        show 512 / 8 = 64 from rfl, v1]; rfl)
  have hs2_z0 : s2.zmm 0 = v0 % 2 ^ 512 := by rw [hz2_ne 0 (by decide), hz1_0]
  -- Step 2: vpaddd %zmm0, %zmm1, %zmm2 (a + b)
  let v2 := ExecEVEX.evalOp (.pint (.add 32)) 32 512 (s2.zmm 2) (v1 % 2 ^ 512) (v0 % 2 ^ 512)
  obtain ⟨s3, h2, hrip3, hmem3, hregs3, hz3_2, hz3_ne⟩ :=
    run_stepInv_zmm (n := 16) (off := 12) (len := 6) (d := 2) (v := v2) (by decide) (by decide) hrip2 (by
      rw [step_of_decode decodeInv_2]
      simp only [exec, hrip2, next_ripInv_eq 12 6 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
        ExecEVEX.EOp.count, ExecAVX.countOp, ExecEVEX.getZ, hs2_z0, hz2_1,
        Bool.false_eq_true, ↓reduceIte, ExecEVEX.done, ExecEVEX.merge, v2])
  have hs3_z0 : s3.zmm 0 = v0 % 2 ^ 512 := by rw [hz3_ne 0 (by decide), hs2_z0]
  have hs3_z1 : s3.zmm 1 = v1 % 2 ^ 512 := by rw [hz3_ne 1 (by decide), hz2_1]
  -- Step 3: vpsubd %zmm1, %zmm0, %zmm0 (d = a - b)
  let v3 := ExecEVEX.evalOp (.pint (.sub 32)) 32 512 (v0 % 2 ^ 512) (v0 % 2 ^ 512) (v1 % 2 ^ 512)
  obtain ⟨s4, h3, hrip4, hmem4, hregs4, hz4_0, hz4_ne⟩ :=
    run_stepInv_zmm (n := 15) (off := 18) (len := 6) (d := 0) (v := v3) (by decide) (by decide) hrip3 (by
      rw [step_of_decode decodeInv_3]
      simp only [exec, hrip3, next_ripInv_eq 18 6 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
        ExecEVEX.EOp.count, ExecAVX.countOp, ExecEVEX.getZ, hs3_z0, hs3_z1,
        Bool.false_eq_true, ↓reduceIte, ExecEVEX.done, ExecEVEX.merge, v3])
  -- Step 4: vpbroadcastd %edx, %zmm1
  let v4 := ExecEVEX.repl 32 512 ((s0.regs 2).toNat % 2 ^ 32)
  obtain ⟨s5, h4, hrip5, hmem5, hregs5, hz5_1, hz5_ne⟩ :=
    run_stepInv_zmm (n := 14) (off := 24) (len := 6) (d := 1) (v := v4) (by decide) (by decide) hrip4 (by
      rw [step_of_decode decodeInv_4]
      simp only [exec, hrip4, next_ripInv_eq 24 6 (by decide), ExecEVEX.exec, ExecEVEX.done,
        ExecEVEX.merge, hregs4, hregs3, hregs2, hregs1, ↓reduceIte, v4])
  -- Step 5: vpbroadcastd %ecx, %zmm3
  let v5 := ExecEVEX.repl 32 512 ((s0.regs 1).toNat % 2 ^ 32)
  obtain ⟨s6, h5, hrip6, hmem6, hregs6, hz6_3, hz6_ne⟩ :=
    run_stepInv_zmm (n := 13) (off := 30) (len := 6) (d := 3) (v := v5) (by decide) (by decide) hrip5 (by
      rw [step_of_decode decodeInv_5]
      simp only [exec, hrip5, next_ripInv_eq 30 6 (by decide), ExecEVEX.exec, ExecEVEX.done,
        ExecEVEX.merge, hregs5, hregs4, hregs3, hregs2, hregs1, ↓reduceIte, v5])
  have hs6_z0 : s6.zmm 0 = v3 % 2 ^ 512 := by rw [hz6_ne 0 (by decide), hz5_ne 0 (by decide), hz4_0]
  -- Step 6: vpmuldq %zmm3, %zmm0, %zmm4
  let v6 := ExecEVEX.evalOp (.pint (.muldq true)) 64 512 (s6.zmm 4) (v3 % 2 ^ 512) (v5 % 2 ^ 512)
  obtain ⟨s7, h6, hrip7, hmem7, hregs7, hz7_4, hz7_ne⟩ :=
    run_stepInv_zmm (n := 12) (off := 36) (len := 6) (d := 4) (v := v6) (by decide) (by decide) hrip6 (by
      rw [step_of_decode decodeInv_6]
      simp only [exec, hrip6, next_ripInv_eq 36 6 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
        ExecEVEX.EOp.count, ExecAVX.countOp, ExecEVEX.getZ, hs6_z0, hz6_3,
        Bool.false_eq_true, ↓reduceIte, ExecEVEX.done, ExecEVEX.merge, v6])
  have hs7_z0 : s7.zmm 0 = v3 % 2 ^ 512 := by rw [hz7_ne 0 (by decide), hs6_z0]
  -- Step 7: vpsrlq $0x20, %zmm0, %zmm5
  let v7 := ExecEVEX.evalUop (.shift .srl) 64 512 (v3 % 2 ^ 512) 32
  obtain ⟨s8, h7, hrip8, hmem8, hregs8, hz8_5, hz8_ne⟩ :=
    run_stepInv_zmm (n := 11) (off := 42) (len := 7) (d := 5) (v := v7) (by decide) (by decide) hrip7 (by
      rw [step_of_decode decodeInv_7]
      simp only [exec, hrip7, next_ripInv_eq 42 7 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
        ExecEVEX.getZ, hs7_z0, ↓reduceIte, ExecEVEX.done, ExecEVEX.merge, v7])
  have hs8_z3 : s8.zmm 3 = v5 % 2 ^ 512 := by rw [hz8_ne 3 (by decide), hz7_ne 3 (by decide), hz6_3]
  -- Step 8: vpmuldq %zmm3, %zmm5, %zmm3
  let v8 := ExecEVEX.evalOp (.pint (.muldq true)) 64 512 (v5 % 2 ^ 512) (v7 % 2 ^ 512) (v5 % 2 ^ 512)
  obtain ⟨s9, h8, hrip9, hmem9, hregs9, hz9_3, hz9_ne⟩ :=
    run_stepInv_zmm (n := 10) (off := 49) (len := 6) (d := 3) (v := v8) (by decide) (by decide) hrip8 (by
      rw [step_of_decode decodeInv_8]
      simp only [exec, hrip8, next_ripInv_eq 49 6 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
        ExecEVEX.EOp.count, ExecAVX.countOp, ExecEVEX.getZ, hz8_5, hs8_z3,
        Bool.false_eq_true, ↓reduceIte, ExecEVEX.done, ExecEVEX.merge, v8])
  have hs9_z4 : s9.zmm 4 = v6 % 2 ^ 512 := by rw [hz9_ne 4 (by decide), hz8_ne 4 (by decide), hz7_4]
  -- Step 9: vpsrlq $0x20, %zmm4, %zmm4
  let v9 := ExecEVEX.evalUop (.shift .srl) 64 512 (v6 % 2 ^ 512) 32
  obtain ⟨s10, h9, hrip10, hmem10, hregs10, hz10_4, hz10_ne⟩ :=
    run_stepInv_zmm (n := 9) (off := 55) (len := 7) (d := 4) (v := v9) (by decide) (by decide) hrip9 (by
      rw [step_of_decode decodeInv_9]
      simp only [exec, hrip9, next_ripInv_eq 55 7 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
        ExecEVEX.getZ, hs9_z4, ↓reduceIte, ExecEVEX.done, ExecEVEX.merge, v9])
  have hs10_mem : s10.mem = s0.mem := by
    rw [hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  have hs10_z3 : s10.zmm 3 = v8 % 2 ^ 512 := by rw [hz10_ne 3 (by decide), hz9_3]
  -- Step 10: vpternlogq $0xf8, 0x200168(%rip){1to8}, %zmm3, %zmm4
  let v10 := ExecEVEX.evalOp (.ternlog 248) 64 512 (v9 % 2 ^ 512) (v8 % 2 ^ 512) (ExecEVEX.repl 64 512 0xFFFFFFFF00000000)
  obtain ⟨s11, h10, hrip11, hmem11, hregs11, hz11_4, hz11_ne⟩ :=
    run_stepInv_zmm (n := 8) (off := 62) (len := 11) (d := 4) (v := v10) (by decide) (by decide) hrip10 (by
      rw [step_of_decode decodeInv_10]
      simp only [exec, hrip10, next_ripInv_eq 62 11 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
        ExecEVEX.EOp.count, eaNat_inv_hi32mask, load, show ¬(0x200470 + 8 > 2 ^ 47) by decide,
        hs10_mem, hRoMask_r, hRoMask_val, Bool.false_eq_true, ↓reduceIte, ExecEVEX.getZ,
        hz10_4, hs10_z3, ExecEVEX.done, ExecEVEX.merge, v10]; rfl)
  -- Step 11: vpmulld 0x2001bc(%rip){1to16}, %zmm4, %zmm3
  let v11 := ExecEVEX.evalOp (.pint (.mull 32)) 32 512 (s11.zmm 3) (v10 % 2 ^ 512) (ExecEVEX.repl 32 512 0xff801fff)
  obtain ⟨s12, h11, hrip12, hmem12, hregs12, hz12_3, hz12_ne⟩ :=
    run_stepInv_zmm (n := 7) (off := 73) (len := 10) (d := 3) (v := v11) (by decide) (by decide) hrip11 (by
      rw [step_of_decode decodeInv_11]
      simp only [exec, hrip11, next_ripInv_eq 73 10 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
        ExecEVEX.EOp.count, ExecAVX.countOp, eaNat_inv_negQ, load, show ¬(0x2001bc + 4 > 2 ^ 47) by decide,
        hmem11, hs10_mem, hRoNegQ_r, hRoNegQ_val, Bool.false_eq_true, ↓reduceIte, ExecEVEX.getZ,
        hz11_4, ExecEVEX.done, ExecEVEX.merge, v11]; rfl)
  have hs12_z0 : s12.zmm 0 = v3 % 2 ^ 512 := by
    rw [hz12_ne 0 (by decide), hz11_ne 0 (by decide), hz10_ne 0 (by decide), hz9_ne 0 (by decide),
        hz8_ne 0 (by decide), hs7_z0]
  have hs12_z1 : s12.zmm 1 = v4 % 2 ^ 512 := by
    rw [hz12_ne 1 (by decide), hz11_ne 1 (by decide), hz10_ne 1 (by decide), hz9_ne 1 (by decide),
        hz8_ne 1 (by decide), hz7_ne 1 (by decide), hz6_ne 1 (by decide), hz5_1]
  -- Step 12: vpmulld %zmm1, %zmm0, %zmm0
  let v12 := ExecEVEX.evalOp (.pint (.mull 32)) 32 512 (v3 % 2 ^ 512) (v3 % 2 ^ 512) (v4 % 2 ^ 512)
  obtain ⟨s13, h12, hrip13, hmem13, hregs13, hz13_0, hz13_ne⟩ :=
    run_stepInv_zmm (n := 6) (off := 83) (len := 6) (d := 0) (v := v12) (by decide) (by decide) hrip12 (by
      rw [step_of_decode decodeInv_12]
      simp only [exec, hrip12, next_ripInv_eq 83 6 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
        ExecEVEX.EOp.count, ExecAVX.countOp, ExecEVEX.getZ, hs12_z0, hs12_z1,
        Bool.false_eq_true, ↓reduceIte, ExecEVEX.done, ExecEVEX.merge, v12])
  have hs13_z3 : s13.zmm 3 = v11 % 2 ^ 512 := by rw [hz13_ne 3 (by decide), hz12_3]
  -- Step 13: vpaddd %zmm0, %zmm3, %zmm0
  let v13 := ExecEVEX.evalOp (.pint (.add 32)) 32 512 (v12 % 2 ^ 512) (v11 % 2 ^ 512) (v12 % 2 ^ 512)
  obtain ⟨s14, h13, hrip14, hmem14, hregs14, hz14_0, hz14_ne⟩ :=
    run_stepInv_zmm (n := 5) (off := 89) (len := 6) (d := 0) (v := v13) (by decide) (by decide) hrip13 (by
      rw [step_of_decode decodeInv_13]
      simp only [exec, hrip13, next_ripInv_eq 89 6 (by decide), ExecEVEX.exec, ExecEVEX.rdV,
        ExecEVEX.EOp.count, ExecAVX.countOp, ExecEVEX.getZ, hs13_z3, hz13_0,
        Bool.false_eq_true, ↓reduceIte, ExecEVEX.done, ExecEVEX.merge, v13])
  have hs14_mem : s14.mem = s0.mem := by rw [hmem14, hmem13, hmem12, hmem11, hs10_mem]
  have hs14_regs : s14.regs = s0.regs := by
    rw [hregs14, hregs13, hregs12, hregs11, hregs10, hregs9, hregs8, hregs7, hregs6, hregs5,
        hregs4, hregs3, hregs2, hregs1]
  have hs14_z2 : s14.zmm 2 = v2 % 2 ^ 512 := by
    rw [hz14_ne 2 (by decide), hz13_ne 2 (by decide), hz12_ne 2 (by decide), hz11_ne 2 (by decide),
        hz10_ne 2 (by decide), hz9_ne 2 (by decide), hz8_ne 2 (by decide), hz7_ne 2 (by decide),
        hz6_ne 2 (by decide), hz5_ne 2 (by decide), hz4_ne 2 (by decide), hz3_2]
  -- Step 14: vmovdqu64 %zmm2, (%rdi)
  let mem1 : Memory := s0.mem.writeLE Pa 64 (v2 % 2 ^ 512)
  let s15 : State := { s14 with mem := mem1, rip := BitVec.ofNat 64 (baseInv + 101) }
  have h14 : program.run 5 s14 = program.run 4 s15 := by
    refine Program.run_succ_step (by rw [hrip14]; exact ripInv_ne_exit (by decide)) (stub_none _)
      (by rw [hrip14, ripInv_toNat (by decide)]; exact fetch_windowInv (by decide)) ?_
    rw [step_of_decode decodeInv_14]
    simp only [exec, ExecEVEX.exec, ExecEVEX.stMasked, ExecEVEX.getZ, store,
      hrip14, next_ripInv_eq 95 6 (by decide),
      eaNat_reg0 s14 _ 7 Pa (by rw [hs14_regs, hPa]) hPa_lt,
      hs14_mem, hs14_z2, hPa_r, hPa_w, show ¬(Pa + 64 > 2 ^ 47) by omega,
      Bool.false_eq_true, false_and, ↓reduceIte, show 512 / 8 = 64 from rfl]
    rfl
  -- Step 15: vmovdqu64 %zmm0, (%rsi)
  let mem2 : Memory := mem1.writeLE Pb 64 (v13 % 2 ^ 512)
  let s16 : State := { s15 with mem := mem2, rip := BitVec.ofNat 64 (baseInv + 107) }
  have hPb_r1 : mem1.accessible Pb 64 false = true := by simpa [mem1, accessible_writeLE] using hPb_r
  have hPb_w1 : mem1.accessible Pb 64 true = true := by simpa [mem1, accessible_writeLE] using hPb_w
  have h15 : program.run 4 s15 = program.run 3 s16 := by
    refine Program.run_succ_step (ripInv_ne_exit (by decide)) (stub_none _)
      (by rw [ripInv_toNat (by decide)]; exact fetch_windowInv (by decide)) ?_
    rw [step_of_decode decodeInv_15]
    have hs15_z0 : s15.zmm 0 = v13 % 2 ^ 512 := hz14_0
    simp only [exec, ExecEVEX.exec, ExecEVEX.stMasked, ExecEVEX.getZ, store,
      show s15.rip = BitVec.ofNat 64 (baseInv + 101) from rfl, next_ripInv_eq 101 6 (by decide),
      eaNat_reg0 s15 _ 6 Pb (by change s14.regs 6 = _; rw [hs14_regs, hPb]) hPb_lt,
      show s15.mem = mem1 from rfl, hs15_z0, hPb_r1, hPb_w1, show ¬(Pb + 64 > 2 ^ 47) by omega,
      Bool.false_eq_true, false_and, ↓reduceIte, show 512 / 8 = 64 from rfl]
    rfl
  -- Step 16: vzeroupper
  let s17 : State :=
    { s16 with
      ymmHi := fun i => if i < 16 then 0 else s16.ymmHi i
      zmmHi := fun i => if i < 16 then 0 else s16.zmmHi i
      rip := BitVec.ofNat 64 (baseInv + 110) }
  have h16 : program.run 3 s16 = program.run 2 s17 := by
    refine Program.run_succ_step (ripInv_ne_exit (by decide)) (stub_none _)
      (by rw [ripInv_toNat (by decide)]; exact fetch_windowInv (by decide)) ?_
    rw [step_of_decode decodeInv_16]
    simp only [exec, show s16.rip = BitVec.ofNat 64 (baseInv + 107) from rfl,
      next_ripInv_eq 107 3 (by decide), State.setRip]
    rfl
  -- Step 17: ret 0
  let s18 : State := (s17.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0)
  have hSP_r2 : mem2.accessible SP 8 false = true := by
    simpa [mem2, mem1, accessible_writeLE] using hSP_r
  have hra2 : mem2.readLE SP 8 = 0 := by
    have h1' : mem1.readLE SP 8 = s0.mem.readLE SP 8 :=
      readLE_writeLE_of_disjoint (m := s0.mem) (v2 % 2 ^ 512) (Or.symm hdisj_a_sp)
    have h2' : mem2.readLE SP 8 = mem1.readLE SP 8 :=
      readLE_writeLE_of_disjoint (m := mem1) (v13 % 2 ^ 512) (Or.symm hdisj_b_sp)
    rw [h2', h1', hra]
  have h17 : program.run 2 s17 = program.run 1 s18 := by
    refine Program.run_succ_step (ripInv_ne_exit (by decide)) (stub_none _)
      (by rw [ripInv_toNat (by decide)]; exact fetch_windowInv (by decide)) ?_
    rw [step_of_decode decodeInv_17]
    have hsp17 : s17.regs 4 = BitVec.ofNat 64 SP := by change s14.regs 4 = _; rw [hs14_regs, hSP]
    have hsp_add : BitVec.ofNat 64 SP + BitVec.ofNat 64 (8 + 0) = BitVec.ofNat 64 (SP + 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSP_lt]
    simp only [exec, load, branchTo, hsp17, show s17.mem = mem2 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hSP_lt, show ¬(SP + 8 > 2 ^ 47) by omega, hSP_r2, hra2, hsp_add,
      show ¬(0 > 2 ^ 47) by decide, ↓reduceIte, s18]
    rfl
  have h18 : program.run 1 s18 = .ok (.returned s18) := by
    simp only [Program.run, program, s18, State.setRip, BitVec.toNat_ofNat, Nat.zero_mod, ↓reduceIte]
  -- Lane algebra
  let d : Nat → BitVec 32 := fun j => a j - b j
  have hv0_lane : ∀ j < 16, elem v0 32 j = (a j).toNat := by
    intro j hj; dsimp only [v0]; rw [elem32_readLE64 s0.mem Pa hj]; exact ha j hj
  have hv1_lane : ∀ j < 16, elem v1 32 j = (b j).toNat := by
    intro j hj; dsimp only [v1]; rw [elem32_readLE64 s0.mem Pb hj]; exact hb j hj
  have hv2_lane : ∀ j < 16, elem v2 32 j = (a j + b j).toNat := by
    intro j hj; dsimp only [v2]; rw [lane_add32 _ _ _ hj, hv1_lane j hj, hv0_lane j hj, BitVec.toNat_add, Nat.add_comm]
  have hv3_lane : ∀ j < 16, elem v3 32 j = (d j).toNat := by
    intro j hj; dsimp only [v3, d]; rw [lane_sub32 _ _ _ hj, hv0_lane j hj, hv1_lane j hj, BitVec.toNat_sub]
    have hlt := (b j).isLt; omega
  have hv4_lane : ∀ j < 16, elem v4 32 j = z.toNat := by
    intro j hj; dsimp only [v4]; rw [elem32_repl512 _ hj, ← hz]
    simp [BitVec.truncate, BitVec.toNat_setWidth]
  have hv5_lane : ∀ j < 16, elem v5 32 j = zbar.toNat := by
    intro j hj; dsimp only [v5]; rw [elem32_repl512 _ hj, ← hzbar]
    simp [BitVec.truncate, BitVec.toNat_setWidth]
  have hv6_lane : ∀ k < 8, elem v6 64 k = (BitVec.signExtend 64 (d (2 * k)) * BitVec.signExtend 64 zbar).toNat := by
    intro k hk; dsimp only [v6]; exact lane_muldq_ev v3 v5 (s6.zmm 4) d zbar hv3_lane hv5_lane hk
  have hv7_lane : ∀ k < 8, elem v7 64 k = (d (2 * k + 1)).toNat := by
    intro k hk; dsimp only [v7]; rw [lane_srl64_32 v3 hk]
    have hdiv : elem v3 64 k / 2 ^ 32 = elem v3 32 (2 * k + 1) := by
      have h := elem32_elem64 v3 k 1 (by decide)
      unfold elem at h ⊢
      rw [Nat.mod_eq_of_lt (by have := Nat.mod_lt (v3 / 2 ^ (64 * k)) (Nat.two_pow_pos 64); omega)] at h
      simpa using h
    rw [hdiv, hv3_lane (2 * k + 1) (by omega)]
  have hv7_ev : ∀ j < 16, elem v7 32 j = (if j % 2 = 0 then (d (j + 1)).toNat else 0) := by
    intro j hj
    have hk : j / 2 < 8 := by omega
    by_cases hev : j % 2 = 0
    · have hj_eq : j = 2 * (j / 2) + 0 := by omega
      rw [hj_eq, ← elem32_elem64 v7 (j / 2) 0 (by decide), hv7_lane (j / 2) hk]
      simp only [show (2 * (j / 2) + 0) % 2 = 0 by omega, ↓reduceIte, show 2 * (j / 2) + 0 + 1 = 2 * (j / 2) + 1 by omega]
      unfold elem; rw [show 32 * 0 = 0 from rfl, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (BitVec.isLt _)]
    · have hj_eq : j = 2 * (j / 2) + 1 := by omega
      rw [hj_eq, ← elem32_elem64 v7 (j / 2) 1 (by decide), hv7_lane (j / 2) hk]
      simp only [show ¬((2 * (j / 2) + 1) % 2 = 0) by omega, ↓reduceIte]
      unfold elem; rw [show 32 * 1 = 32 from rfl, Nat.div_eq_of_lt (BitVec.isLt _)]
  have hv8_lane : ∀ k < 8, elem v8 64 k = (BitVec.signExtend 64 (d (2 * k + 1)) * BitVec.signExtend 64 zbar).toNat := by
    intro k hk; dsimp only [v8]
    have h := lane_muldq_ev v7 v5 (v5 % 2 ^ 512) (fun j => if j % 2 = 0 then d (j + 1) else 0#32) zbar
      (by intro j hj; rw [hv7_ev j hj]; split <;> simp) hv5_lane hk
    simpa [show (2 * k) % 2 = 0 by omega] using h
  have hv9_lane : ∀ k < 8, elem v9 64 k = ((BitVec.signExtend 64 (d (2 * k)) * BitVec.signExtend 64 zbar) >>> 32).toNat := by
    intro k hk; dsimp only [v9]; rw [lane_srl64_32 v6 hk, hv6_lane k hk]
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hv10_lane : ∀ j < 16, elem v10 32 j =
      (((BitVec.signExtend 64 (d j) * BitVec.signExtend 64 zbar) >>> 32).truncate 32).toNat := by
    intro j hj; dsimp only [v10, ExecEVEX.evalOp]
    rw [elem32_ternlog_248_hi32mask _ _ (Nat.mod_lt _ (Nat.two_pow_pos 512)) (Nat.mod_lt _ (Nat.two_pow_pos 512)) hj,
        elem32_mod512 _ hj, elem32_mod512 _ hj]
    by_cases hev : j % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hk : j / 2 < 8 := by omega
      have hj_eq : 2 * (j / 2) = j := by omega
      have h1' : elem v9 32 j = elem (elem v9 64 (j / 2)) 32 0 := by
        rw [elem32_elem64 _ _ _ (by decide), show 2 * (j / 2) + 0 = j by omega]
      rw [h1', hv9_lane (j / 2) hk, hj_eq]
      unfold elem; simp [BitVec.truncate, BitVec.toNat_setWidth]
    · simp only [hev, ↓reduceIte]
      have hk : j / 2 < 8 := by omega
      have hj_eq : 2 * (j / 2) + 1 = j := by omega
      have h9_zero : elem v9 32 j = 0 := by
        have h1' : elem v9 32 j = elem (elem v9 64 (j / 2)) 32 1 := by
          rw [elem32_elem64 _ _ _ (by decide), hj_eq]
        rw [h1', hv9_lane (j / 2) hk]
        unfold elem; simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hlt := (BitVec.signExtend 64 (d (2 * (j / 2))) * BitVec.signExtend 64 zbar).isLt
        have hdiv : (BitVec.signExtend 64 (d (2 * (j / 2))) * BitVec.signExtend 64 zbar).toNat / 2 ^ 32 < 2 ^ 32 := by omega
        rw [Nat.div_eq_of_lt hdiv]
      have h8_hi : elem v8 32 j = (((BitVec.signExtend 64 (d j) * BitVec.signExtend 64 zbar) >>> 32).truncate 32).toNat := by
        have h1' : elem v8 32 j = elem (elem v8 64 (j / 2)) 32 1 := by
          rw [elem32_elem64 _ _ _ (by decide), hj_eq]
        rw [h1', hv8_lane (j / 2) hk, hj_eq]
        unfold elem; simp [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      rw [h9_zero, h8_hi, Nat.zero_or]
  have hv11_lane : ∀ j < 16, elem v11 32 j =
      ((((BitVec.signExtend 64 (d j) * BitVec.signExtend 64 zbar) >>> 32).truncate 32) * negQ32).toNat := by
    intro j hj; dsimp only [v11]; rw [lane_mull32 _ _ _ hj, hv10_lane j hj, elem32_repl512 _ hj]
    rw [BitVec.toNat_mul]; unfold negQ32; rw [BitVec.toNat_ofNat]
  have hv12_lane : ∀ j < 16, elem v12 32 j = (d j * z).toNat := by
    intro j hj; dsimp only [v12]; rw [lane_mull32 _ _ _ hj, elem32_mod512 _ hj, hv3_lane j hj, hv4_lane j hj, BitVec.toNat_mul]
  have hv13_lane : ∀ j < 16, elem v13 32 j = (shoupMul (d j) z zbar).toNat := by
    intro j hj; dsimp only [v13]; rw [lane_add32 _ _ _ hj, hv11_lane j hj, hv12_lane j hj]
    unfold shoupMul; rw [BitVec.toNat_add, Nat.add_comm]
  refine ⟨s18, by rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18], ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hread_a : mem2.readLE Pa 64 = v2 % 2 ^ 512 := by
      rw [readLE_writeLE_of_disjoint (m := mem1) (v13 % 2 ^ 512) hdisj_ab]
      have h1' := readLE_writeLE_self s0.mem Pa 64 (v2 % 2 ^ 512)
      rw [pow256_64] at h1'
      simpa [mem1, Nat.mod_mod] using h1'
    have hlane : s18.mem.readLE (Pa + 4 * j) 4 = (invShoupButterfly (a j) (b j) z zbar).1.toNat := by
      change mem2.readLE (Pa + 4 * j) 4 = _
      rw [← elem32_readLE64 mem2 Pa hj, hread_a, elem32_mod512 _ hj, hv2_lane j hj]; rfl
    rw [hlane]; exact bv32_ofNat_toNat _
  · intro j hj
    have hread_b : mem2.readLE Pb 64 = v13 % 2 ^ 512 := by
      have h1' := readLE_writeLE_self mem1 Pb 64 (v13 % 2 ^ 512)
      rw [pow256_64] at h1'
      simpa [mem2, Nat.mod_mod] using h1'
    have hlane : s18.mem.readLE (Pb + 4 * j) 4 = (invShoupButterfly (a j) (b j) z zbar).2.toNat := by
      change mem2.readLE (Pb + 4 * j) 4 = _
      rw [← elem32_readLE64 mem2 Pb hj, hread_b, elem32_mod512 _ hj, hv13_lane j hj]; rfl
    rw [hlane]; exact bv32_ofNat_toNat _
  · simp [s18, State.setRip, State.setReg]
  · intro addr hna hnb
    change mem2.bytes addr = s0.mem.bytes addr
    rw [bytes_writeLE_outside (m := mem1) (by omega : addr < Pb ∨ Pb + 64 ≤ addr),
        bytes_writeLE_outside (m := s0.mem) (by omega : addr < Pa ∨ Pa + 64 ≤ addr)]
  · intro r hr
    change (if r = 4 then BitVec.ofNat 64 (SP + 8) else s14.regs r) = s0.regs r
    rw [hs14_regs]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end MldsaAvx512X86
