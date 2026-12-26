/-
Binary-level Janus x86-64 proofs of AWS-LC ML-DSA ELF kernels:
  1. awslc_mldsa_high_bits_44   (11 insns, 35 bytes) -> MldsaX86.highBits44Spec
  2. awslc_mldsa_high_bits_6587 ( 8 insns, 25 bytes) -> MldsaX86.highBits6587Spec
  3. awslc_mldsa_butterfly      (17 insns, 61 bytes) -> MldsaX86.butterflySpec
-/
import AwslcMldsaX86.Helpers

namespace AwslcMldsaX86
open Janus.Amd64
open Janus.Arm64.Memory
open MldsaX86 (putReg_32 putReg_64 setWidth_32_setWidth_64 setWidth_32_add_64
  mul_1025_eq_add_shl10)

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Binary correctness theorem for `awslc_mldsa_high_bits_44` compiled from AWS-LC `rounding.h`. -/
theorem awslc_high_bits_44_correct (s0 : State) (x : BitVec 32) (SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 base_highBits44)
    (hx : (s0.regs 7).truncate 32 = x)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ s1, program.run 12 s0 = .ok (.returned s1) ∧
      (s1.regs 0).truncate 32 = MldsaX86.highBits44Spec x ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      s1.mem = s0.mem ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), s1.regs r = s0.regs r) := by
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hrip0 : s0.rip = BitVec.ofNat 64 (base_highBits44 + 0) := by simpa using hrip
  let v0 : BitVec 32 := x + BitVec.ofNat 32 127
  let a1 : BitVec 32 := v0 >>> 7
  let p1 : BitVec 32 := a1 * BitVec.ofNat 32 11275
  let c  : BitVec 32 := p1 + BitVec.ofNat 32 0x800000
  let r1 : BitVec 32 := c >>> 24
  let d0 : BitVec 32 := BitVec.ofNat 32 43 - r1
  let d1 : BitVec 32 := BitVec.sshiftRight d0 31
  let d2 : BitVec 32 := ~~~d1
  let res : BitVec 32 := r1 &&& d2
  -- 0: lea 0x7f(%rdi), %eax
  obtain ⟨s1, hr0, hrip1, hmem1, _, hreg1⟩ := run_step_reg_noflags (n := 11)
    (b := base_highBits44) (off := 0) (len := 3) (dst := 0) (val := v0.setWidth 64)
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip0 (by
      rw [step_of_decode dec_hb44_0]
      simp only [exec, ea, eaOff, Bool.false_eq_true, ite_false, State.getReg, putReg_32, hrip0,
        rip_toNat_gen (show base_highBits44 + 0 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (0 + 3) < 2 ^ 64 by decide),
        BitVec.add_zero, setWidth_32_add_64, BitVec.truncate_eq_setWidth] at hx ⊢
      rw [hx]; simp [v0])
  -- 1: mov $0x2b, %edx
  obtain ⟨s2, hr1, hrip2, hmem2, _, hreg2⟩ := run_step_reg_noflags (n := 10)
    (b := base_highBits44) (off := 3) (len := 5) (dst := 2) (val := (BitVec.ofNat 32 43).setWidth 64)
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip1 (by
      rw [step_of_decode dec_hb44_1]
      simp only [exec, readSrc, writeLoc, putReg_32, hrip1,
        rip_toNat_gen (show base_highBits44 + 3 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (3 + 5) < 2 ^ 64 by decide)])
  -- 2: shr $7, %eax
  obtain ⟨s3, hr2, hrip3, hmem3, _, hreg3⟩ := run_step_reg_flags (n := 9)
    (b := base_highBits44) (off := 8) (len := 3) (dst := 0) (val := a1.setWidth 64)
    (f := { cf := some (v0.getLsbD 6), pf := some (parity a1.toNat), af := none,
            zf := some (decide (a1 = 0)), sf := some a1.msb, ovf := none })
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip2 (by
      rw [step_of_decode dec_hb44_2]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip2, hreg2, hreg1,
        rip_toNat_gen (show base_highBits44 + 8 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (8 + 3) < 2 ^ 64 by decide),
        show (0 : Nat) ≠ 2 by decide, ite_false, ite_true, setWidth_32_setWidth_64, BitVec.toNat_ofNat]
      rfl)
  -- 3: imul $0x2c0b, %eax, %eax
  obtain ⟨s4, hr3, hrip4, hmem4, _, hreg4⟩ := run_step_reg_flags (n := 8)
    (b := base_highBits44) (off := 11) (len := 6) (dst := 0) (val := p1.setWidth 64)
    (f := { cf := some (decide (p1.toInt ≠ a1.toInt * (BitVec.ofNat 32 11275).toInt)),
            ovf := some (decide (p1.toInt ≠ a1.toInt * (BitVec.ofNat 32 11275).toInt)),
            sf := none, zf := none, af := none, pf := none })
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip3 (by
      rw [step_of_decode dec_hb44_3]
      simp only [exec, execImul, readLoc, readSrc, State.getReg, putReg_32, hrip3, hreg3,
        rip_toNat_gen (show base_highBits44 + 11 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (11 + 6) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64]
      rfl)
  -- 4: add $0x800000, %eax
  obtain ⟨s5, hr4, hrip5, hmem5, _, hreg5⟩ := run_step_reg_flags (n := 7)
    (b := base_highBits44) (off := 17) (len := 5) (dst := 0) (val := c.setWidth 64)
    (f := (addFlags p1 (BitVec.ofNat 32 0x800000) false).2)
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip4 (by
      rw [step_of_decode dec_hb44_4]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip4, hreg4,
        rip_toNat_gen (show base_highBits44 + 17 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (17 + 5) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, addFlags_false_fst]
      rfl)
  -- 5: shr $0x18, %eax
  obtain ⟨s6, hr5, hrip6, hmem6, _, hreg6⟩ := run_step_reg_flags (n := 6)
    (b := base_highBits44) (off := 22) (len := 3) (dst := 0) (val := r1.setWidth 64)
    (f := { cf := some (c.getLsbD 23), pf := some (parity r1.toNat), af := none,
            zf := some (decide (r1 = 0)), sf := some r1.msb, ovf := none })
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip5 (by
      rw [step_of_decode dec_hb44_5]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip5, hreg5,
        rip_toNat_gen (show base_highBits44 + 22 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (22 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, BitVec.toNat_ofNat]
      rfl)
  -- 6: sub %eax, %edx
  obtain ⟨s7, hr6, hrip7, hmem7, _, hreg7⟩ := run_step_reg_flags (n := 5)
    (b := base_highBits44) (off := 25) (len := 2) (dst := 2) (val := d0.setWidth 64)
    (f := (subFlags (BitVec.ofNat 32 43) r1 false).2)
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip6 (by
      rw [step_of_decode dec_hb44_6]
      have hrdx6 : s6.regs 2 = (BitVec.ofNat 32 43).setWidth 64 := by
        simp only [hreg6, hreg5, hreg4, hreg3, hreg2, show (2 : Nat) ≠ 0 by decide, ite_false, ite_true]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32,
        hrip6, hreg6, hrdx6,
        rip_toNat_gen (show base_highBits44 + 25 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (25 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, subFlags_false_fst]
      rfl)
  -- 7: sar $0x1f, %edx
  obtain ⟨s8, hr7, hrip8, hmem8, _, hreg8⟩ := run_step_reg_flags (n := 4)
    (b := base_highBits44) (off := 27) (len := 3) (dst := 2) (val := d1.setWidth 64)
    (f := { cf := some (d0.getLsbD 30), pf := some (parity d1.toNat), af := none,
            zf := some (decide (d1 = 0)), sf := some d1.msb, ovf := none })
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip7 (by
      rw [step_of_decode dec_hb44_7]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip7, hreg7,
        rip_toNat_gen (show base_highBits44 + 27 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (27 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, BitVec.toNat_ofNat]
      rfl)
  -- 8: not %edx
  obtain ⟨s9, hr8, hrip9, hmem9, _, hreg9⟩ := run_step_reg_noflags (n := 3)
    (b := base_highBits44) (off := 30) (len := 2) (dst := 2) (val := d2.setWidth 64)
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip8 (by
      rw [step_of_decode dec_hb44_8]
      simp only [exec, execUnary, readLocRW, writeLoc, State.getReg, putReg_32, hrip8, hreg8,
        rip_toNat_gen (show base_highBits44 + 30 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (30 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64]
      rfl)
  -- 9: and %edx, %eax
  obtain ⟨s10, hr9, hrip10, hmem10, _, hreg10⟩ := run_step_reg_flags (n := 2)
    (b := base_highBits44) (off := 32) (len := 2) (dst := 0) (val := res.setWidth 64)
    (f := logicFlags res)
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip9 (by
      rw [step_of_decode dec_hb44_9]
      have hrax9 : s9.regs 0 = r1.setWidth 64 := by
        simp only [hreg9, hreg8, hreg7, hreg6, show (0 : Nat) ≠ 2 by decide, ite_false, ite_true]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32,
        hrip9, hreg9, hrax9,
        rip_toNat_gen (show base_highBits44 + 32 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits44 + (32 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64]
      rfl)
  -- 10: ret
  have hmem_all : s10.mem = s0.mem := by
    rw [hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  have hrsp10 : s10.regs 4 = BitVec.ofNat 64 SP := by
    simp only [hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1,
      show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 2 by decide, ite_false, hSP]
  have hret := run_ret_exit (b := base_highBits44) (off := 34) (SP := SP)
    (by decide) (by decide) (fetch_highBits44 (by decide)) hrip10 dec_hb44_10
    hrsp10 hSPbound (by rw [hmem_all]; exact hSPacc) (by rw [hmem_all]; exact hra)
  refine ⟨(s10.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hret]
  · simp only [State.setRip, State.setReg, show (0 : Nat) ≠ 4 by decide, ite_false, hreg10, ite_true,
      BitVec.truncate_eq_setWidth, setWidth_32_setWidth_64]
    exact awslc_highBits44_eq_spec x
  · simp [State.setRip, State.setReg]
  · exact hmem_all
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [State.setRip, State.setReg, hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1]

/-- Binary correctness theorem for `awslc_mldsa_high_bits_6587` compiled from AWS-LC `rounding.h`. -/
theorem awslc_high_bits_6587_correct (s0 : State) (x : BitVec 32) (SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 base_highBits6587)
    (hx : (s0.regs 7).truncate 32 = x)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ s1, program.run 9 s0 = .ok (.returned s1) ∧
      (s1.regs 0).truncate 32 = MldsaX86.highBits6587Spec x ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      s1.mem = s0.mem ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), s1.regs r = s0.regs r) := by
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hrip0 : s0.rip = BitVec.ofNat 64 (base_highBits6587 + 0) := by simpa using hrip
  let v0 : BitVec 32 := x + BitVec.ofNat 32 127
  let a1 : BitVec 32 := v0 >>> 7
  let s10 : BitVec 32 := a1 <<< 10
  let sum : BitVec 32 := a1 + s10 + BitVec.ofNat 32 0x200000
  let q22 : BitVec 32 := sum >>> 22
  let res : BitVec 32 := q22 &&& BitVec.ofNat 32 15
  -- 0: add $0x7f, %edi
  obtain ⟨s1, hr0, hrip1, hmem1, _, hreg1⟩ := run_step_reg_flags (n := 8)
    (b := base_highBits6587) (off := 0) (len := 3) (dst := 7) (val := v0.setWidth 64)
    (f := (addFlags x (BitVec.ofNat 32 127) false).2)
    (by decide) (by decide) (fetch_highBits6587 (by decide)) hrip0 (by
      rw [step_of_decode dec_hb6587_0]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip0,
        rip_toNat_gen (show base_highBits6587 + 0 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits6587 + (0 + 3) < 2 ^ 64 by decide),
        BitVec.truncate_eq_setWidth] at hx ⊢
      rw [hx, addFlags_false_fst])
  -- 1: shr $7, %edi
  obtain ⟨s2, hr1, hrip2, hmem2, _, hreg2⟩ := run_step_reg_flags (n := 7)
    (b := base_highBits6587) (off := 3) (len := 3) (dst := 7) (val := a1.setWidth 64)
    (f := { cf := some (v0.getLsbD 6), pf := some (parity a1.toNat), af := none,
            zf := some (decide (a1 = 0)), sf := some a1.msb, ovf := none })
    (by decide) (by decide) (fetch_highBits6587 (by decide)) hrip1 (by
      rw [step_of_decode dec_hb6587_1]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip1, hreg1,
        rip_toNat_gen (show base_highBits6587 + 3 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits6587 + (3 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, BitVec.toNat_ofNat]
      rfl)
  -- 2: mov %edi, %eax
  obtain ⟨s3, hr2, hrip3, hmem3, _, hreg3⟩ := run_step_reg_noflags (n := 6)
    (b := base_highBits6587) (off := 6) (len := 2) (dst := 0) (val := a1.setWidth 64)
    (by decide) (by decide) (fetch_highBits6587 (by decide)) hrip2 (by
      rw [step_of_decode dec_hb6587_2]
      simp only [exec, readSrc, readLoc, writeLoc, State.getReg, putReg_32, hrip2, hreg2,
        rip_toNat_gen (show base_highBits6587 + 6 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits6587 + (6 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64])
  -- 3: shl $0xa, %eax
  obtain ⟨s4, hr3, hrip4, hmem4, _, hreg4⟩ := run_step_reg_flags (n := 5)
    (b := base_highBits6587) (off := 8) (len := 3) (dst := 0) (val := s10.setWidth 64)
    (f := { cf := some (a1.getLsbD 22), pf := some (parity s10.toNat), af := none,
            zf := some (decide (s10 = 0)), sf := some s10.msb, ovf := none })
    (by decide) (by decide) (fetch_highBits6587 (by decide)) hrip3 (by
      rw [step_of_decode dec_hb6587_3]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip3, hreg3,
        rip_toNat_gen (show base_highBits6587 + 8 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits6587 + (8 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, BitVec.toNat_ofNat]
      rfl)
  -- 4: lea 0x200000(%rdi,%rax,1), %eax
  obtain ⟨s5, hr4, hrip5, hmem5, _, hreg5⟩ := run_step_reg_noflags (n := 4)
    (b := base_highBits6587) (off := 11) (len := 7) (dst := 0) (val := sum.setWidth 64)
    (by decide) (by decide) (fetch_highBits6587 (by decide)) hrip4 (by
      rw [step_of_decode dec_hb6587_4]
      have hrdi4 : s4.regs 7 = a1.setWidth 64 := by
        simp only [hreg4, hreg3, hreg2, show (7 : Nat) ≠ 0 by decide, ite_false, ite_true]
      have hrax4 : s4.regs 0 = s10.setWidth 64 := by simp [hreg4]
      simp only [exec, ea, eaOff, Bool.false_eq_true, ite_false, State.getReg, putReg_32, hrip4,
        hrdi4, hrax4,
        rip_toNat_gen (show base_highBits6587 + 11 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits6587 + (11 + 7) < 2 ^ 64 by decide),
        BitVec.shiftLeft_zero, setWidth_32_add_64, setWidth_32_setWidth_64]
      rfl)
  -- 5: shr $0x16, %eax
  obtain ⟨s6, hr5, hrip6, hmem6, _, hreg6⟩ := run_step_reg_flags (n := 3)
    (b := base_highBits6587) (off := 18) (len := 3) (dst := 0) (val := q22.setWidth 64)
    (f := { cf := some (sum.getLsbD 21), pf := some (parity q22.toNat), af := none,
            zf := some (decide (q22 = 0)), sf := some q22.msb, ovf := none })
    (by decide) (by decide) (fetch_highBits6587 (by decide)) hrip5 (by
      rw [step_of_decode dec_hb6587_5]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip5, hreg5,
        rip_toNat_gen (show base_highBits6587 + 18 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits6587 + (18 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, BitVec.toNat_ofNat]
      rfl)
  -- 6: and $0xf, %eax
  obtain ⟨s7, hr6, hrip7, hmem7, _, hreg7⟩ := run_step_reg_flags (n := 2)
    (b := base_highBits6587) (off := 21) (len := 3) (dst := 0) (val := res.setWidth 64)
    (f := logicFlags res)
    (by decide) (by decide) (fetch_highBits6587 (by decide)) hrip6 (by
      rw [step_of_decode dec_hb6587_6]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip6, hreg6,
        rip_toNat_gen (show base_highBits6587 + 21 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_highBits6587 + (21 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64]
      rfl)
  -- 7: ret
  have hmem_all : s7.mem = s0.mem := by
    rw [hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  have hrsp7 : s7.regs 4 = BitVec.ofNat 64 SP := by
    simp only [hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1,
      show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 7 by decide, ite_false, hSP]
  have hret := run_ret_exit (b := base_highBits6587) (off := 24) (SP := SP)
    (by decide) (by decide) (fetch_highBits6587 (by decide)) hrip7 dec_hb6587_7
    hrsp7 hSPbound (by rw [hmem_all]; exact hSPacc) (by rw [hmem_all]; exact hra)
  refine ⟨(s7.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hret]
  · simp only [State.setRip, State.setReg, show (0 : Nat) ≠ 4 by decide, ite_false, hreg7, ite_true,
      BitVec.truncate_eq_setWidth, setWidth_32_setWidth_64, MldsaX86.highBits6587Spec]
    show (((a1 + (a1 <<< 10) + BitVec.ofNat 32 0x200000) >>> 22) &&& BitVec.ofNat 32 15) = _
    rw [mul_1025_eq_add_shl10]
  · simp [State.setRip, State.setReg]
  · exact hmem_all
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [State.setRip, State.setReg, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1]

/-- Binary correctness theorem for `awslc_mldsa_butterfly` compiled from AWS-LC `reduce.h`. -/
theorem awslc_butterfly_correct (s0 : State) (u v zeta : BitVec 32) (P SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 base_butterfly)
    (hu : (s0.regs 7).truncate 32 = u)
    (hv : (s0.regs 6).truncate 32 = v)
    (hz : (s0.regs 2).truncate 32 = zeta)
    (hP : s0.regs 1 = BitVec.ofNat 64 P)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPacc : s0.mem.accessible P 8 true = true)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hdisj : P + 8 ≤ SP ∨ SP + 8 ≤ P)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ s1, program.run 18 s0 = .ok (.returned s1) ∧
      (s1.regs 0).truncate 32 = (MldsaX86.butterflySpec u v zeta).2.2 ∧
      BitVec.ofNat 32 (s1.mem.readLE P 4) = (MldsaX86.butterflySpec u v zeta).1 ∧
      BitVec.ofNat 32 (s1.mem.readLE (P + 4) 4) = (MldsaX86.butterflySpec u v zeta).2.1 ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ a, ¬(P ≤ a ∧ a < P + 8) → s1.mem.bytes a = s0.mem.bytes a) ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), s1.regs r = s0.regs r) := by
  have hPbound : P + 8 ≤ 2 ^ 48 := accessible_bound _ hPacc
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hP0acc : s0.mem.accessible P 4 true = true := accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)
  have hP0acc_r : s0.mem.accessible P 4 false = true := accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega)
  have hP4acc : s0.mem.accessible (P + 4) 4 true = true := accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)
  have hP4acc_r : s0.mem.accessible (P + 4) 4 false = true := accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega)
  have hrip0 : s0.rip = BitVec.ofNat 64 (base_butterfly + 0) := by simpa using hrip
  let v64 : BitVec 64 := v.signExtend 64
  let z64 : BitVec 64 := zeta.signExtend 64
  let prod : BitVec 64 := z64 * v64
  let t32 : BitVec 32 := prod.setWidth 32 * BitVec.ofNat 32 58728449
  let t64 : BitVec 64 := t32.signExtend 64
  let tq  : BitVec 64 := t64 * MldsaX86.negQ64
  let sum : BitVec 64 := tq + prod
  let sh  : BitVec 64 := BitVec.sshiftRight sum 32
  let t   : BitVec 32 := sh.truncate 32
  let hi  : BitVec 32 := u + t
  let lo  : BitVec 32 := u - t
  let h4  : BitVec 32 := hi + BitVec.ofNat 32 0x400000
  let rq  : BitVec 32 := BitVec.sshiftRight h4 23
  let rqm : BitVec 32 := rq * MldsaX86.negQ32
  let red : BitVec 32 := hi + rqm
  -- 0: movslq %esi, %rax
  obtain ⟨s1, hr0, hrip1, hmem1, _, hreg1⟩ := run_step_reg_noflags (n := 17)
    (b := base_butterfly) (off := 0) (len := 3) (dst := 0) (val := v64)
    (by decide) (by decide) (fetch_butterfly (by decide)) hrip0 (by
      rw [step_of_decode dec_bf_0]
      simp only [exec, readLoc, State.getReg, putReg_64, hrip0,
        rip_toNat_gen (show base_butterfly + 0 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_butterfly + (0 + 3) < 2 ^ 64 by decide),
        BitVec.truncate_eq_setWidth] at hv ⊢
      rw [hv]; rfl)
  -- 1: movslq %edx, %rsi
  obtain ⟨s2, hr1, hrip2, hmem2, _, hreg2⟩ := run_step_reg_noflags (n := 16)
    (b := base_butterfly) (off := 3) (len := 3) (dst := 6) (val := z64)
    (by decide) (by decide) (fetch_butterfly (by decide)) hrip1 (by
      rw [step_of_decode dec_bf_1]
      simp only [exec, readLoc, State.getReg, putReg_64, hrip1, hreg1,
        rip_toNat_gen (show base_butterfly + 3 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_butterfly + (3 + 3) < 2 ^ 64 by decide),
        show (2 : Nat) ≠ 0 by decide, ite_false, BitVec.truncate_eq_setWidth] at hz ⊢
      rw [hz]; rfl)
  -- 2: imul %rax, %rsi
  obtain ⟨s3, hr2, hrip3, hmem3, _, hreg3⟩ := run_step_reg_flags (n := 15)
    (b := base_butterfly) (off := 6) (len := 4) (dst := 6) (val := prod)
    (f := { cf := some (decide (prod.toInt ≠ z64.toInt * v64.toInt)),
            ovf := some (decide (prod.toInt ≠ z64.toInt * v64.toInt)),
            sf := none, zf := none, af := none, pf := none })
    (by decide) (by decide) (fetch_butterfly (by decide)) hrip2 (by
      rw [step_of_decode dec_bf_2]
      have hrax2 : s2.regs 0 = v64 := by simp [hreg2, hreg1]
      simp only [exec, execImul, readLoc, readSrc, State.getReg, putReg_64, hrip2, hreg2, hrax2,
        rip_toNat_gen (show base_butterfly + 6 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_butterfly + (6 + 4) < 2 ^ 64 by decide),
        ite_true, BitVec.setWidth_eq]
      rfl)
  -- 3: imul $0x3802001, %esi, %edx
  obtain ⟨s4, hr3, hrip4, hmem4, _, hreg4⟩ := run_step_reg_flags (n := 14)
    (b := base_butterfly) (off := 10) (len := 6) (dst := 2) (val := t32.setWidth 64)
    (f := { cf := some (decide (t32.toInt ≠ (prod.setWidth 32).toInt * (BitVec.ofNat 32 58728449).toInt)),
            ovf := some (decide (t32.toInt ≠ (prod.setWidth 32).toInt * (BitVec.ofNat 32 58728449).toInt)),
            sf := none, zf := none, af := none, pf := none })
    (by decide) (by decide) (fetch_butterfly (by decide)) hrip3 (by
      rw [step_of_decode dec_bf_3]
      simp only [exec, execImul, readLoc, readSrc, State.getReg, putReg_32, hrip3, hreg3,
        rip_toNat_gen (show base_butterfly + 10 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_butterfly + (10 + 6) < 2 ^ 64 by decide),
        ite_true]
      rfl)
  -- 4: movslq %edx, %rdx
  obtain ⟨s5, hr4, hrip5, hmem5, _, hreg5⟩ := run_step_reg_noflags (n := 13)
    (b := base_butterfly) (off := 16) (len := 3) (dst := 2) (val := t64)
    (by decide) (by decide) (fetch_butterfly (by decide)) hrip4 (by
      rw [step_of_decode dec_bf_4]
      simp only [exec, readLoc, State.getReg, putReg_64, hrip4, hreg4,
        rip_toNat_gen (show base_butterfly + 16 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_butterfly + (16 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64]
      rfl)
  -- 5: imul $-q, %rdx, %rdx
  obtain ⟨s6, hr5, hrip6, hmem6, _, hreg6⟩ := run_step_reg_flags (n := 12)
    (b := base_butterfly) (off := 19) (len := 7) (dst := 2) (val := tq)
    (f := { cf := some (decide (tq.toInt ≠ t64.toInt * MldsaX86.negQ64.toInt)),
            ovf := some (decide (tq.toInt ≠ t64.toInt * MldsaX86.negQ64.toInt)),
            sf := none, zf := none, af := none, pf := none })
    (by decide) (by decide) (fetch_butterfly (by decide)) hrip5 (by
      rw [step_of_decode dec_bf_5]
      simp only [exec, execImul, readLoc, readSrc, State.getReg, putReg_64, hrip5, hreg5,
        rip_toNat_gen (show base_butterfly + 19 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_butterfly + (19 + 7) < 2 ^ 64 by decide),
        ite_true, BitVec.setWidth_eq]
      rfl)
  -- 6: add %rsi, %rdx
  obtain ⟨s7, hr6, hrip7, hmem7, _, hreg7⟩ := run_step_reg_flags (n := 11)
    (b := base_butterfly) (off := 26) (len := 3) (dst := 2) (val := sum)
    (f := (addFlags tq prod false).2)
    (by decide) (by decide) (fetch_butterfly (by decide)) hrip6 (by
      rw [step_of_decode dec_bf_6]
      have hrsi6 : s6.regs 6 = prod := by
        simp only [hreg6, hreg5, hreg4, hreg3, show (6 : Nat) ≠ 2 by decide, ite_false, ite_true]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_64,
        hrip6, hreg6, hrsi6,
        rip_toNat_gen (show base_butterfly + 26 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_butterfly + (26 + 3) < 2 ^ 64 by decide),
        ite_true, BitVec.setWidth_eq, addFlags_false_fst]
      rfl)
  -- 7: sar $0x20, %rdx
  obtain ⟨s8, hr7, hrip8, hmem8, _, hreg8⟩ := run_step_reg_flags (n := 10)
    (b := base_butterfly) (off := 29) (len := 4) (dst := 2) (val := sh)
    (f := { cf := some (sum.getLsbD 31), pf := some (parity sh.toNat), af := none,
            zf := some (decide (sh = 0)), sf := some sh.msb, ovf := none })
    (by decide) (by decide) (fetch_butterfly (by decide)) hrip7 (by
      rw [step_of_decode dec_bf_7]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_64, hrip7, hreg7,
        rip_toNat_gen (show base_butterfly + 29 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_butterfly + (29 + 4) < 2 ^ 64 by decide),
        ite_true, BitVec.setWidth_eq, BitVec.toNat_ofNat]
      rfl)
  -- 8: lea (%rdi,%rdx,1), %eax
  obtain ⟨s9, hr8, hrip9, hmem9, _, hreg9⟩ := run_step_reg_noflags (n := 9)
    (b := base_butterfly) (off := 33) (len := 3) (dst := 0) (val := hi.setWidth 64)
    (by decide) (by decide) (fetch_butterfly (by decide)) hrip8 (by
      rw [step_of_decode dec_bf_8]
      have hrdi8 : (s8.regs 7).setWidth 32 = u := by
        simp only [hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1,
          show (7 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 6 by decide, show (7 : Nat) ≠ 0 by decide,
          ite_false]
        simpa [BitVec.truncate_eq_setWidth] using hu
      have hrdx8 : s8.regs 2 = sh := by simp [hreg8]
      simp only [exec, ea, eaOff, Bool.false_eq_true, ite_false, State.getReg, putReg_32, hrip8,
        hrdx8,
        rip_toNat_gen (show base_butterfly + 33 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_butterfly + (33 + 3) < 2 ^ 64 by decide),
        BitVec.shiftLeft_zero, BitVec.add_zero, setWidth_32_add_64, hrdi8]
      rfl)
  -- 9: sub %edx, %edi
  obtain ⟨s10, hr9, hrip10, hmem10, _, hreg10⟩ := run_step_reg_flags (n := 8)
    (b := base_butterfly) (off := 36) (len := 2) (dst := 7) (val := lo.setWidth 64)
    (f := (subFlags u t false).2)
    (by decide) (by decide) (fetch_butterfly (by decide)) hrip9 (by
      rw [step_of_decode dec_bf_9]
      have hrdi9 : (s9.regs 7).setWidth 32 = u := by
        simp only [hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1,
          show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 6 by decide,
          ite_false]
        simpa [BitVec.truncate_eq_setWidth] using hu
      have hrdx9 : s9.regs 2 = sh := by
        simp only [hreg9, hreg8, show (2 : Nat) ≠ 0 by decide, ite_false, ite_true]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32,
        hrip9, hrdi9, hrdx9,
        rip_toNat_gen (show base_butterfly + 36 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_butterfly + (36 + 2) < 2 ^ 64 by decide),
        subFlags_false_fst]
      rfl)
  -- 10: lea 0x400000(%rax), %edx
  obtain ⟨s11, hr10, hrip11, hmem11, _, hreg11⟩ := run_step_reg_noflags (n := 7)
    (b := base_butterfly) (off := 38) (len := 6) (dst := 2) (val := h4.setWidth 64)
    (by decide) (by decide) (fetch_butterfly (by decide)) hrip10 (by
      rw [step_of_decode dec_bf_10]
      have hrax10 : s10.regs 0 = hi.setWidth 64 := by
        simp only [hreg10, hreg9, show (0 : Nat) ≠ 7 by decide, ite_false, ite_true]
      simp only [exec, ea, eaOff, Bool.false_eq_true, ite_false, State.getReg, putReg_32, hrip10, hrax10,
        rip_toNat_gen (show base_butterfly + 38 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_butterfly + (38 + 6) < 2 ^ 64 by decide),
        setWidth_32_add_64, setWidth_32_setWidth_64]
      simp [h4])
  -- 11: mov %eax, (%rcx)
  let m1 : Memory := s0.mem.writeLE P 4 hi.toNat
  have hmem11_eq : s11.mem = s0.mem := by
    rw [hmem11, hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  have hrcx11 : s11.regs 1 = BitVec.ofNat 64 P := by
    simp only [hreg11, hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1,
      show (1 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 7 by decide, show (1 : Nat) ≠ 0 by decide,
      show (1 : Nat) ≠ 6 by decide, ite_false, hP]
  obtain ⟨s12, hr11, hrip12, hmem12, _, hreg12⟩ := run_step_store (n := 6)
    (b := base_butterfly) (off := 44) (len := 2) (m' := m1)
    (by decide) (by decide) (fetch_butterfly (by decide)) hrip11 (by
      rw [step_of_decode dec_bf_11]
      have hrax11 : s11.regs 0 = hi.setWidth 64 := by
        simp only [hreg11, hreg10, hreg9, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 7 by decide,
          ite_false, ite_true]
      have hPaddr : (BitVec.ofNat 64 P + 0 + 0#64).toNat = P := by
        simpa using rip_toNat_gen (by omega : P < 2 ^ 64)
      simp only [exec, ea, eaOff, Bool.false_eq_true, ite_false, readSrc, readLoc, writeLoc, store,
        State.getReg, hrip11, hrcx11, hrax11, hmem11_eq,
        rip_toNat_gen (show base_butterfly + 44 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_butterfly + (44 + 2) < 2 ^ 64 by decide),
        hPaddr, hP0acc_r, hP0acc, setWidth_32_setWidth_64,
        show (32 : Nat) / 8 = 4 from rfl, ite_true]
      rfl)
  -- 12: sar $0x17, %edx
  obtain ⟨s13, hr12, hrip13, hmem13, _, hreg13⟩ := run_step_reg_flags (n := 5)
    (b := base_butterfly) (off := 46) (len := 3) (dst := 2) (val := rq.setWidth 64)
    (f := { cf := some (h4.getLsbD 22), pf := some (parity rq.toNat), af := none,
            zf := some (decide (rq = 0)), sf := some rq.msb, ovf := none })
    (by decide) (by decide) (fetch_butterfly (by decide)) hrip12 (by
      rw [step_of_decode dec_bf_12]
      have hrdx12 : s12.regs 2 = h4.setWidth 64 := by rw [hreg12]; simp [hreg11]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip12, hrdx12,
        rip_toNat_gen (show base_butterfly + 46 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_butterfly + (46 + 3) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64, BitVec.toNat_ofNat]
      rfl)
  -- 13: mov %edi, 0x4(%rcx)
  let m2 : Memory := m1.writeLE (P + 4) 4 lo.toNat
  have hP4acc1 : m1.accessible (P + 4) 4 true = true := by
    rw [accessible_writeLE]; exact hP4acc
  have hrcx13 : s13.regs 1 = BitVec.ofNat 64 P := by
    simp only [hreg13, hreg12, show (1 : Nat) ≠ 2 by decide, ite_false, hrcx11]
  obtain ⟨s14, hr13, hrip14, hmem14, _, hreg14⟩ := run_step_store (n := 4)
    (b := base_butterfly) (off := 49) (len := 3) (m' := m2)
    (by decide) (by decide) (fetch_butterfly (by decide)) hrip13 (by
      rw [step_of_decode dec_bf_13]
      have hrdi13 : s13.regs 7 = lo.setWidth 64 := by
        simp only [hreg13, hreg12, hreg11, hreg10, show (7 : Nat) ≠ 2 by decide, ite_false, ite_true]
      have hP4acc1_r : m1.accessible (P + 4) 4 false = true := by
        rw [accessible_writeLE]; exact hP4acc_r
      have hP4addr : (BitVec.ofNat 64 P + 0 + 4#64).toNat = P + 4 := by
        have h0 : BitVec.ofNat 64 P + 0 = BitVec.ofNat 64 P := BitVec.add_zero _
        rw [h0, BitVec.toNat_add, rip_toNat_gen (by omega : P < 2 ^ 64)]
        simp only [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [exec, ea, eaOff, Bool.false_eq_true, ite_false, readSrc, readLoc, writeLoc, store,
        State.getReg, hrip13, hrcx13, hrdi13, hmem13, hmem12,
        rip_toNat_gen (show base_butterfly + 49 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_butterfly + (49 + 3) < 2 ^ 64 by decide),
        hP4addr, hP4acc1_r, hP4acc1, setWidth_32_setWidth_64, show (32 : Nat) / 8 = 4 from rfl, ite_true]
      rfl)
  -- 14: imul $-q, %edx, %edx
  obtain ⟨s15, hr14, hrip15, hmem15, _, hreg15⟩ := run_step_reg_flags (n := 3)
    (b := base_butterfly) (off := 52) (len := 6) (dst := 2) (val := rqm.setWidth 64)
    (f := { cf := some (decide (rqm.toInt ≠ rq.toInt * MldsaX86.negQ32.toInt)),
            ovf := some (decide (rqm.toInt ≠ rq.toInt * MldsaX86.negQ32.toInt)),
            sf := none, zf := none, af := none, pf := none })
    (by decide) (by decide) (fetch_butterfly (by decide)) hrip14 (by
      rw [step_of_decode dec_bf_14]
      have hrdx14 : s14.regs 2 = rq.setWidth 64 := by rw [hreg14]; simp [hreg13]
      simp only [exec, execImul, readLoc, readSrc, State.getReg, putReg_32, hrip14, hrdx14,
        rip_toNat_gen (show base_butterfly + 52 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_butterfly + (52 + 6) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64]
      rfl)
  -- 15: add %edx, %eax
  obtain ⟨s16, hr15, hrip16, hmem16, _, hreg16⟩ := run_step_reg_flags (n := 2)
    (b := base_butterfly) (off := 58) (len := 2) (dst := 0) (val := red.setWidth 64)
    (f := (addFlags hi rqm false).2)
    (by decide) (by decide) (fetch_butterfly (by decide)) hrip15 (by
      rw [step_of_decode dec_bf_15]
      have hrax15 : s15.regs 0 = hi.setWidth 64 := by
        simp only [hreg15, hreg14, hreg13, hreg12, hreg11, hreg10, hreg9,
          show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 7 by decide, ite_false, ite_true]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32,
        hrip15, hreg15, hrax15,
        rip_toNat_gen (show base_butterfly + 58 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_butterfly + (58 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, addFlags_false_fst]
      rfl)
  -- 16: ret
  have hmem_all : s16.mem = m2 := by rw [hmem16, hmem15, hmem14]
  have hSPacc2 : m2.accessible SP 8 false = true := by
    rw [accessible_writeLE, accessible_writeLE]; exact hSPacc
  have hra2 : m2.readLE SP 8 = 0 := by
    unfold m2 m1
    rw [readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega), hra]
  have hrsp16 : s16.regs 4 = BitVec.ofNat 64 SP := by
    simp only [hreg16, hreg15, hreg14, hreg13, hreg12, hreg11, hreg10, hreg9, hreg8, hreg7,
      hreg6, hreg5, hreg4, hreg3, hreg2, hreg1,
      show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 7 by decide,
      show (4 : Nat) ≠ 6 by decide, ite_false, hSP]
  have hret := run_ret_exit (b := base_butterfly) (off := 60) (SP := SP)
    (by decide) (by decide) (fetch_butterfly (by decide)) hrip16 dec_bf_16
    hrsp16 hSPbound (by rw [hmem_all]; exact hSPacc2) (by rw [hmem_all]; exact hra2)
  have ht_eq : t = MldsaX86.montgomeryReduceSpec (v64 * z64) := by
    have hcomm : prod = v64 * z64 := BitVec.mul_comm z64 v64
    show (BitVec.sshiftRight (t64 * MldsaX86.negQ64 + prod) 32).truncate 32 = _
    rw [← hcomm]
    exact awslc_montgomery_eq_spec prod
  refine ⟨(s16.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, hr14, hr15, hret]
  · simp only [State.setRip, State.setReg, show (0 : Nat) ≠ 4 by decide, ite_false, hreg16, ite_true,
      BitVec.truncate_eq_setWidth, setWidth_32_setWidth_64, MldsaX86.butterflySpec, MldsaX86.reduce32Spec]
    show hi + rqm = BitVec.sshiftRight (u + MldsaX86.montgomeryReduceSpec (v64 * z64) + BitVec.ofNat 32 0x400000) 23 * MldsaX86.negQ32 + (u + MldsaX86.montgomeryReduceSpec (v64 * z64))
    rw [BitVec.add_comm]
    simp only [rqm, rq, h4, hi, ht_eq]
  · simp only [State.setRip, State.setReg, hmem_all, MldsaX86.butterflySpec]
    unfold m2 m1
    rw [readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_self]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by have := hi.isLt; omega), Nat.mod_eq_of_lt (by have := hi.isLt; omega)]
    simp only [hi, ht_eq, v64, z64]
  · simp only [State.setRip, State.setReg, hmem_all, MldsaX86.butterflySpec]
    unfold m2
    rw [readLE_writeLE_self]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by have := lo.isLt; omega), Nat.mod_eq_of_lt (by have := lo.isLt; omega)]
    simp only [lo, ht_eq, v64, z64]
  · simp [State.setRip, State.setReg]
  · intro a ha
    simp only [State.setRip, State.setReg, hmem_all, m2, m1]
    rw [bytes_writeLE_outside _ (by omega), bytes_writeLE_outside _ (by omega)]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [State.setRip, State.setReg, hreg16, hreg15, hreg14, hreg13, hreg12, hreg11, hreg10,
        hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1]

end AwslcMldsaX86
