/-
Binary-level correctness proofs of mldsa_use_hint_44 (27 instructions, 90 bytes) and
mldsa_use_hint_6587 (26 instructions, 82 bytes) under Janus x86-64 semantics.
-/
import MldsaX86.Helpers

namespace MldsaX86
open Janus.Amd64
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- Headline binary correctness theorem for mldsa_use_hint_44. -/
theorem mldsa_use_hint_44_correct (s0 : State) (h r : BitVec 32) (SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 base_useHint44)
    (hh : (s0.regs 7).truncate 32 = h)
    (hr_in : (s0.regs 6).truncate 32 = r)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ s1, program.run 28 s0 = .ok (.returned s1) ∧
      (s1.regs 0).truncate 32 = useHint44Spec h r ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      s1.mem = s0.mem ∧
      (∀ reg ∈ ([3, 5, 12, 13, 14, 15] : List Nat), s1.regs reg = s0.regs reg) := by
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hrip0 : s0.rip = BitVec.ofNat 64 (base_useHint44 + 0) := by simpa using hrip
  let v0 : BitVec 32 := r + BitVec.ofNat 32 127
  let a1 : BitVec 32 := v0 >>> 7
  let p1 : BitVec 32 := a1 * BitVec.ofNat 32 11275
  let c : BitVec 32 := p1 + BitVec.ofNat 32 0x800000
  let r1_raw : BitVec 32 := c >>> 24
  let r1 : BitVec 32 := if c.toNat < 0x2c000000 then r1_raw else 0#32
  let r0_neg : BitVec 32 := r1 * BitVec.ofNat 32 0xfffd1800
  let r0 : BitVec 32 := r0_neg + r
  let mask : BitVec 32 := BitVec.sshiftRight r0 31
  let corr : BitVec 32 := mask &&& BitVec.ofNat 32 q
  let r0c : BitVec 32 := corr + r0
  let r0m1 : BitVec 32 := r0c - 1#32
  let delta : BitVec 32 := if r0m1.toNat < 95232 then 1#32 else 43#32
  let stepv : BitVec 32 := if (h &&& 1#32) = 0#32 then 0#32 else delta
  let moved : BitVec 32 := stepv + r1
  let sub44 : BitVec 32 := moved - 44#32
  let res : BitVec 32 := if moved.toNat < 44 then moved else sub44
  -- 0: lea 0x7f(%rsi), %eax
  obtain ⟨s1, hr0, hrip1, hmem1, _, hreg1⟩ := run_step_reg_noflags (n := 27)
    (b := base_useHint44) (off := 0) (len := 3) (dst := 0) (val := v0.setWidth 64)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip0 (by
      rw [step_of_decode decode_uh44_0]
      simp only [exec, ea, eaOff, putReg_32, hrip0,
        rip_toNat_gen (show base_useHint44 + 0 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (0 + 3) < 2 ^ 64 by decide),
        Bool.false_eq_true, ite_false, setWidth_32_add_64, BitVec.truncate_eq_setWidth] at hr_in ⊢
      have h0 : (0#64).setWidth 32 = 0#32 := rfl
      have h127 : (BitVec.ofNat 64 127).setWidth 32 = BitVec.ofNat 32 127 := rfl
      rw [hr_in]; change Except.ok ((s0.setReg 0 ((r + (0#64).setWidth 32 + (BitVec.ofNat 64 127).setWidth 32).setWidth 64)).setRip _) = _
      rw [h0, h127, BitVec.add_zero])
  -- 1: shr $0x7, %eax
  obtain ⟨s2, hr1, hrip2, hmem2, _, hreg2⟩ := run_step_reg_flags (n := 26)
    (b := base_useHint44) (off := 3) (len := 3) (dst := 0) (val := a1.setWidth 64)
    (f := { cf := some (v0.getLsbD 6), pf := some (parity a1.toNat), af := none,
            zf := some (decide (a1 = 0)), sf := some a1.msb, ovf := none })
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip1 (by
      rw [step_of_decode decode_uh44_1]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip1, hreg1,
        rip_toNat_gen (show base_useHint44 + 3 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (3 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, BitVec.toNat_ofNat]; rfl)
  -- 2: imul $0x2c0b, %eax, %eax
  obtain ⟨s3, hr2, hrip3, hmem3, _, hreg3⟩ := run_step_reg_flags (n := 25)
    (b := base_useHint44) (off := 6) (len := 6) (dst := 0) (val := p1.setWidth 64)
    (f := { cf := some (decide (p1.toInt ≠ a1.toInt * (BitVec.ofNat 32 11275).toInt)),
            ovf := some (decide (p1.toInt ≠ a1.toInt * (BitVec.ofNat 32 11275).toInt)),
            sf := none, zf := none, af := none, pf := none })
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip2 (by
      rw [step_of_decode decode_uh44_2]
      simp only [exec, execImul, readLoc, readSrc, State.getReg, putReg_32, hrip2, hreg2,
        rip_toNat_gen (show base_useHint44 + 6 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (6 + 6) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64]; rfl)
  -- 3: add $0x800000, %eax
  obtain ⟨s4, hr3, hrip4, hmem4, _, hreg4⟩ := run_step_reg_flags (n := 24)
    (b := base_useHint44) (off := 12) (len := 5) (dst := 0) (val := c.setWidth 64)
    (f := (addFlags p1 (BitVec.ofNat 32 0x800000) false).2)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip3 (by
      rw [step_of_decode decode_uh44_3]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip3, hreg3,
        rip_toNat_gen (show base_useHint44 + 12 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (12 + 5) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, addFlags_false_fst]; rfl)
  -- 4: mov %eax, %ecx
  obtain ⟨s5, hr4, hrip5, hmem5, _, hreg5⟩ := run_step_reg_noflags (n := 23)
    (b := base_useHint44) (off := 17) (len := 2) (dst := 1) (val := c.setWidth 64)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip4 (by
      rw [step_of_decode decode_uh44_4]
      simp only [exec, readSrc, readLoc, writeLoc, State.getReg, putReg_32, hrip4, hreg4,
        rip_toNat_gen (show base_useHint44 + 17 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (17 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64])
  -- 5: shr $0x18, %ecx
  obtain ⟨s6, hr5, hrip6, hmem6, _, hreg6⟩ := run_step_reg_flags (n := 22)
    (b := base_useHint44) (off := 19) (len := 3) (dst := 1) (val := r1_raw.setWidth 64)
    (f := { cf := some (c.getLsbD 23), pf := some (parity r1_raw.toNat), af := none,
            zf := some (decide (r1_raw = 0)), sf := some r1_raw.msb, ovf := none })
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip5 (by
      rw [step_of_decode decode_uh44_5]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip5, hreg5,
        rip_toNat_gen (show base_useHint44 + 19 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (19 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, BitVec.toNat_ofNat]; rfl)
  -- 6: xor %edx, %edx
  obtain ⟨s7, hr6, hrip7, hmem7, _, hreg7⟩ := run_step_reg_flags (n := 21)
    (b := base_useHint44) (off := 22) (len := 2) (dst := 2) (val := (0#32).setWidth 64)
    (f := logicFlags (0#32))
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip6 (by
      rw [step_of_decode decode_uh44_6]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32, hrip6,
        rip_toNat_gen (show base_useHint44 + 22 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (22 + 2) < 2 ^ 64 by decide),
        bv32_xor_self])
  -- 7: cmp $0x2c000000, %eax
  obtain ⟨s8, hr7, hrip8, hmem8, hfl8, hreg8⟩ := run_step_flags_only (n := 20)
    (b := base_useHint44) (off := 24) (len := 5)
    (f := (subFlags c (BitVec.ofNat 32 0x2c000000) false).2)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip7 (by
      rw [step_of_decode decode_uh44_7]
      have hax7 : s7.regs 0 = c.setWidth 64 := by
        simp only [hreg7, hreg6, hreg5, hreg4, ite_true, ite_false,
          show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 1 by decide]
      simp only [exec, execAlu, readLoc, readSrc, State.getReg, hrip7, hax7,
        rip_toNat_gen (show base_useHint44 + 24 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (24 + 5) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64])
  -- 8: cmovae %edx, %ecx
  obtain ⟨s9, hr8, hrip9, hmem9, _, hreg9⟩ := run_step_reg_noflags (n := 19)
    (b := base_useHint44) (off := 29) (len := 3) (dst := 1) (val := r1.setWidth 64)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip8 (by
      rw [step_of_decode decode_uh44_8]
      have hdx8 : s8.regs 2 = (0#32).setWidth 64 := by
        simp only [hreg8, hreg7, ite_true]
      have hcx8 : s8.regs 1 = r1_raw.setWidth 64 := by
        simp only [hreg8, hreg7, hreg6, ite_true, ite_false, show (1 : Nat) ≠ 2 by decide]
      simp only [exec, readLoc, condition, subFlags, State.getReg, putReg_32, hrip8, hfl8, hdx8, hcx8,
        rip_toNat_gen (show base_useHint44 + 29 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (29 + 3) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64, Bool.toNat_false, Nat.add_zero, BitVec.toNat_ofNat]
      by_cases hlt : c.toNat < 0x2c000000 <;> simp [hlt, r1])
  -- 9: imul $0xfffd1800, %ecx, %eax
  obtain ⟨s10, hr9, hrip10, hmem10, _, hreg10⟩ := run_step_reg_flags (n := 18)
    (b := base_useHint44) (off := 32) (len := 6) (dst := 0) (val := r0_neg.setWidth 64)
    (f := { cf := some (decide (r0_neg.toInt ≠ r1.toInt * (BitVec.ofNat 32 0xfffd1800).toInt)),
            ovf := some (decide (r0_neg.toInt ≠ r1.toInt * (BitVec.ofNat 32 0xfffd1800).toInt)),
            sf := none, zf := none, af := none, pf := none })
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip9 (by
      rw [step_of_decode decode_uh44_9]
      simp only [exec, execImul, readLoc, readSrc, State.getReg, putReg_32, hrip9, hreg9,
        rip_toNat_gen (show base_useHint44 + 32 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (32 + 6) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64]; rfl)
  -- 10: add %esi, %eax
  obtain ⟨s11, hr10, hrip11, hmem11, _, hreg11⟩ := run_step_reg_flags (n := 17)
    (b := base_useHint44) (off := 38) (len := 2) (dst := 0) (val := r0.setWidth 64)
    (f := (addFlags r0_neg r false).2)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip10 (by
      rw [step_of_decode decode_uh44_10]
      have hsi10 : (s10.regs 6).setWidth 32 = r := by
        simp only [hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1, ite_false,
          show (6 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 1 by decide, show (6 : Nat) ≠ 2 by decide]
        simpa [BitVec.truncate_eq_setWidth] using hr_in
      have hax10 : s10.regs 0 = r0_neg.setWidth 64 := by simp only [hreg10, ite_true]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32, hrip10,
        hax10, hsi10, rip_toNat_gen (show base_useHint44 + 38 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (38 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, addFlags_false_fst]; rfl)
  -- 11: mov %eax, %esi
  obtain ⟨s12, hr11, hrip12, hmem12, _, hreg12⟩ := run_step_reg_noflags (n := 16)
    (b := base_useHint44) (off := 40) (len := 2) (dst := 6) (val := r0.setWidth 64)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip11 (by
      rw [step_of_decode decode_uh44_11]
      simp only [exec, readSrc, readLoc, writeLoc, State.getReg, putReg_32, hrip11, hreg11,
        rip_toNat_gen (show base_useHint44 + 40 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (40 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64])
  -- 12: sar $0x1f, %eax
  obtain ⟨s13, hr12, hrip13, hmem13, _, hreg13⟩ := run_step_reg_flags (n := 15)
    (b := base_useHint44) (off := 42) (len := 3) (dst := 0) (val := mask.setWidth 64)
    (f := { cf := some (r0.getLsbD 30), pf := some (parity mask.toNat), af := none,
            zf := some (decide (mask = 0)), sf := some mask.msb, ovf := none })
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip12 (by
      rw [step_of_decode decode_uh44_12]
      have hax12 : s12.regs 0 = r0.setWidth 64 := by
        simp only [hreg12, hreg11, ite_true, ite_false, show (0 : Nat) ≠ 6 by decide]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip12, hax12,
        rip_toNat_gen (show base_useHint44 + 42 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (42 + 3) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64, BitVec.toNat_ofNat]; rfl)
  -- 13: and $0x7fe001, %eax
  obtain ⟨s14, hr13, hrip14, hmem14, _, hreg14⟩ := run_step_reg_flags (n := 14)
    (b := base_useHint44) (off := 45) (len := 5) (dst := 0) (val := corr.setWidth 64)
    (f := logicFlags corr)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip13 (by
      rw [step_of_decode decode_uh44_13]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip13, hreg13,
        rip_toNat_gen (show base_useHint44 + 45 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (45 + 5) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64]; rfl)
  -- 14: add %esi, %eax
  obtain ⟨s15, hr14, hrip15, hmem15, _, hreg15⟩ := run_step_reg_flags (n := 13)
    (b := base_useHint44) (off := 50) (len := 2) (dst := 0) (val := r0c.setWidth 64)
    (f := (addFlags corr r0 false).2)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip14 (by
      rw [step_of_decode decode_uh44_14]
      have hsi14 : s14.regs 6 = r0.setWidth 64 := by
        simp only [hreg14, hreg13, hreg12, ite_true, ite_false, show (6 : Nat) ≠ 0 by decide]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32, hrip14,
        hreg14, hsi14, rip_toNat_gen (show base_useHint44 + 50 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (50 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, addFlags_false_fst]; rfl)
  -- 15: dec %eax
  obtain ⟨s16, hr15, hrip16, hmem16, _, hreg16⟩ := run_step_reg_flags (n := 12)
    (b := base_useHint44) (off := 52) (len := 2) (dst := 0) (val := r0m1.setWidth 64)
    (f := { (subFlags r0c 1#32 false).2 with cf := s15.flags.cf })
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip15 (by
      rw [step_of_decode decode_uh44_15]
      simp only [exec, execUnary, readLocRW, writeLoc, State.getReg, putReg_32, hrip15, hreg15,
        rip_toNat_gen (show base_useHint44 + 52 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (52 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, subFlags_false_fst]; rfl)
  -- 16: cmp $0x17400, %eax
  obtain ⟨s17, hr16, hrip17, hmem17, hfl17, hreg17⟩ := run_step_flags_only (n := 11)
    (b := base_useHint44) (off := 54) (len := 5)
    (f := (subFlags r0m1 (BitVec.ofNat 32 95232) false).2)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip16 (by
      rw [step_of_decode decode_uh44_16]
      simp only [exec, execAlu, readLoc, readSrc, State.getReg, hrip16, hreg16,
        rip_toNat_gen (show base_useHint44 + 54 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (54 + 5) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64])
  -- 17: mov $1, %eax
  obtain ⟨s18, hr17, hrip18, hmem18, hfl18, hreg18⟩ := run_step_reg_noflags (n := 10)
    (b := base_useHint44) (off := 59) (len := 5) (dst := 0) (val := (1#32).setWidth 64)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip17 (by
      rw [step_of_decode decode_uh44_17]
      simp only [exec, readSrc, writeLoc, putReg_32, hrip17,
        rip_toNat_gen (show base_useHint44 + 59 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (59 + 5) < 2 ^ 64 by decide)])
  -- 18: mov $0x2b, %esi
  obtain ⟨s19, hr18, hrip19, hmem19, hfl19, hreg19⟩ := run_step_reg_noflags (n := 9)
    (b := base_useHint44) (off := 64) (len := 5) (dst := 6) (val := (43#32).setWidth 64)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip18 (by
      rw [step_of_decode decode_uh44_18]
      simp only [exec, readSrc, writeLoc, putReg_32, hrip18,
        rip_toNat_gen (show base_useHint44 + 64 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (64 + 5) < 2 ^ 64 by decide)])
  -- 19: cmovb %eax, %esi
  obtain ⟨s20, hr19, hrip20, hmem20, _, hreg20⟩ := run_step_reg_noflags (n := 8)
    (b := base_useHint44) (off := 69) (len := 3) (dst := 6) (val := delta.setWidth 64)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip19 (by
      rw [step_of_decode decode_uh44_19]
      have hax19 : s19.regs 0 = (1#32).setWidth 64 := by
        simp only [hreg19, hreg18, ite_true, ite_false, show (0 : Nat) ≠ 6 by decide]
      have hfl19_eq : s19.flags = (subFlags r0m1 (BitVec.ofNat 32 95232) false).2 := by
        rw [hfl19, hfl18, hfl17]
      simp only [exec, readLoc, condition, subFlags, State.getReg, putReg_32, hrip19, hfl19_eq,
        hax19, hreg19, ite_true, rip_toNat_gen (show base_useHint44 + 69 < 2 ^ 64 by decide),
        Nat.add_assoc, Nat.mod_eq_of_lt (show base_useHint44 + (69 + 3) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64, Bool.toNat_false, Nat.add_zero, BitVec.toNat_ofNat]
      by_cases hlt : r0m1.toNat < 95232 <;> simp [hlt, delta])
  -- 20: test $1, %dil
  obtain ⟨s21, hr20, hrip21, hmem21, hfl21, hreg21⟩ := run_step_flags_only (n := 7)
    (b := base_useHint44) (off := 72) (len := 4)
    (f := logicFlags (h.setWidth 8 &&& 1#8))
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip20 (by
      rw [step_of_decode decode_uh44_20]
      have hdi20 : (s20.regs 7).setWidth 8 = h.setWidth 8 := by
        have h7 : s20.regs 7 = s0.regs 7 := by
          simp only [hreg20, hreg19, hreg18, hreg17, hreg16, hreg15, hreg14, hreg13, hreg12, hreg11,
            hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1, ite_false,
            show (7 : Nat) ≠ 6 by decide, show (7 : Nat) ≠ 0 by decide,
            show (7 : Nat) ≠ 1 by decide, show (7 : Nat) ≠ 2 by decide]
        rw [h7, ← hh, BitVec.truncate_eq_setWidth]; ext i hi; simp
      simp only [exec, readLoc, readSrc, State.getReg, hrip20, hdi20,
        rip_toNat_gen (show base_useHint44 + 72 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (72 + 4) < 2 ^ 64 by decide)])
  -- 21: cmove %edx, %esi
  obtain ⟨s22, hr21, hrip22, hmem22, _, hreg22⟩ := run_step_reg_noflags (n := 6)
    (b := base_useHint44) (off := 76) (len := 3) (dst := 6) (val := stepv.setWidth 64)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip21 (by
      rw [step_of_decode decode_uh44_21]
      have hdx21 : s21.regs 2 = (0#32).setWidth 64 := by
        simp only [hreg21, hreg20, hreg19, hreg18, hreg17, hreg16, hreg15, hreg14, hreg13, hreg12,
          hreg11, hreg10, hreg9, hreg8, hreg7, ite_true, ite_false,
          show (2 : Nat) ≠ 6 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide]
      have hsi21 : s21.regs 6 = delta.setWidth 64 := by
        simp only [hreg21, hreg20, ite_true]
      simp only [exec, readLoc, condition, logicFlags, State.getReg, putReg_32, hrip21, hfl21,
        hdx21, hsi21, rip_toNat_gen (show base_useHint44 + 76 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (76 + 3) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64]
      by_cases hz : h &&& 1#32 = 0#32
      · have hz8 : h.setWidth 8 &&& 1#8 = 0#8 := (bv8_and_1_eq_zero_iff h).2 hz
        simp [hz, hz8, stepv]
      · have hz8 : h.setWidth 8 &&& 1#8 ≠ 0#8 := fun heq => hz ((bv8_and_1_eq_zero_iff h).1 heq)
        simp [hz, hz8, stepv])
  -- 22: add %ecx, %esi
  obtain ⟨s23, hr22, hrip23, hmem23, _, hreg23⟩ := run_step_reg_flags (n := 5)
    (b := base_useHint44) (off := 79) (len := 2) (dst := 6) (val := moved.setWidth 64)
    (f := (addFlags stepv r1 false).2)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip22 (by
      rw [step_of_decode decode_uh44_22]
      have hcx22 : s22.regs 1 = r1.setWidth 64 := by
        simp only [hreg22, hreg21, hreg20, hreg19, hreg18, hreg17, hreg16, hreg15, hreg14, hreg13,
          hreg12, hreg11, hreg10, hreg9, ite_true, ite_false,
          show (1 : Nat) ≠ 6 by decide, show (1 : Nat) ≠ 0 by decide]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32, hrip22,
        hreg22, hcx22, rip_toNat_gen (show base_useHint44 + 79 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (79 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, addFlags_false_fst]; rfl)
  -- 23: mov %esi, %eax
  obtain ⟨s24, hr23, hrip24, hmem24, _, hreg24⟩ := run_step_reg_noflags (n := 4)
    (b := base_useHint44) (off := 81) (len := 2) (dst := 0) (val := moved.setWidth 64)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip23 (by
      rw [step_of_decode decode_uh44_23]
      simp only [exec, readSrc, readLoc, writeLoc, State.getReg, putReg_32, hrip23, hreg23,
        rip_toNat_gen (show base_useHint44 + 81 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (81 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64])
  -- 24: sub $0x2c, %eax
  obtain ⟨s25, hr24, hrip25, hmem25, hfl25, hreg25⟩ := run_step_reg_flags (n := 3)
    (b := base_useHint44) (off := 83) (len := 3) (dst := 0) (val := sub44.setWidth 64)
    (f := (subFlags moved (BitVec.ofNat 32 44) false).2)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip24 (by
      rw [step_of_decode decode_uh44_24]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip24, hreg24,
        rip_toNat_gen (show base_useHint44 + 83 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint44 + (83 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, subFlags_false_fst]; rfl)
  -- 25: cmovb %esi, %eax
  obtain ⟨s26, hr25, hrip26, hmem26, _, hreg26⟩ := run_step_reg_noflags (n := 2)
    (b := base_useHint44) (off := 86) (len := 3) (dst := 0) (val := res.setWidth 64)
    (by decide) (by decide) (fetch_useHint44 (by decide)) hrip25 (by
      rw [step_of_decode decode_uh44_25]
      have hsi25 : s25.regs 6 = moved.setWidth 64 := by
        simp only [hreg25, hreg24, hreg23, ite_true, ite_false, show (6 : Nat) ≠ 0 by decide]
      simp only [exec, readLoc, condition, subFlags, State.getReg, putReg_32, hrip25, hfl25,
        hsi25, hreg25, ite_true, rip_toNat_gen (show base_useHint44 + 86 < 2 ^ 64 by decide),
        Nat.add_assoc, Nat.mod_eq_of_lt (show base_useHint44 + (86 + 3) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64, Bool.toNat_false, Nat.add_zero, BitVec.toNat_ofNat]
      by_cases hlt : moved.toNat < 44 <;> simp [hlt, res])
  -- 26: ret
  have hmem26_eq : s26.mem = s0.mem := by
    rw [hmem26, hmem25, hmem24, hmem23, hmem22, hmem21, hmem20, hmem19, hmem18, hmem17, hmem16,
      hmem15, hmem14, hmem13, hmem12, hmem11, hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4,
      hmem3, hmem2, hmem1]
  have hSP26 : s26.regs 4 = BitVec.ofNat 64 SP := by
    simp only [hreg26, hreg25, hreg24, hreg23, hreg22, hreg21, hreg20, hreg19, hreg18, hreg17,
      hreg16, hreg15, hreg14, hreg13, hreg12, hreg11, hreg10, hreg9, hreg8, hreg7, hreg6, hreg5,
      hreg4, hreg3, hreg2, hreg1, ite_false, show (4 : Nat) ≠ 0 by decide,
      show (4 : Nat) ≠ 6 by decide, show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, hSP]
  have hr26 := run_ret_exit (b := base_useHint44) (off := 89) (SP := SP)
    (by decide) (by decide) (fetch_useHint44 (by decide)) decode_uh44_26
    hrip26 hSP26 hSPbound (by rw [hmem26_eq]; exact hSPacc) (by rw [hmem26_eq]; exact hra)
  dsimp only at hr26
  let s27 := (s26.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0)
  have hrun : program.run 28 s0 = .ok (.returned s27) := by
    rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, hr14, hr15,
      hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25, hr26]
  refine ⟨s27, hrun, ?_, ?_, ?_, ?_⟩
  · simp only [s27, State.setRip, State.setReg, hreg26, ite_true, ite_false,
      show (0 : Nat) ≠ 4 by decide, BitVec.truncate_eq_setWidth, setWidth_32_setWidth_64]
    show res = useHint44Spec h r
    have hr1_eq : r1 = highBits44Spec r := rfl
    have hr0_eq : r0 = r - r1 * BitVec.ofNat 32 190464 := neg_two_gamma2_44 r1 r
    have hr0c_eq : r0c = r0 + (BitVec.sshiftRight r0 31 &&& BitVec.ofNat 32 q) := BitVec.add_comm corr r0
    have hmoved_eq : moved = r1 + stepv := BitVec.add_comm stepv r1
    unfold useHint44Spec
    dsimp only [res, sub44, moved, stepv, delta, r0m1, r0c, corr, mask, r0, r0_neg] at hr0_eq hr0c_eq hmoved_eq ⊢
    simp only [← hr1_eq, ← hr0_eq, ← hr0c_eq, BitVec.add_comm r1]
  · simp [s27, State.setRip, State.setReg]
  · exact hmem26_eq
  · intro reg hreg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [s27, State.setRip, State.setReg, hreg26, hreg25, hreg24, hreg23, hreg22, hreg21,
        hreg20, hreg19, hreg18, hreg17, hreg16, hreg15, hreg14, hreg13, hreg12, hreg11, hreg10,
        hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1]

/-- Headline binary correctness theorem for mldsa_use_hint_6587. -/
theorem mldsa_use_hint_6587_correct (s0 : State) (h r : BitVec 32) (SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 base_useHint6587)
    (hh : (s0.regs 7).truncate 32 = h)
    (hr_in : (s0.regs 6).truncate 32 = r)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ s1, program.run 27 s0 = .ok (.returned s1) ∧
      (s1.regs 0).truncate 32 = useHint6587Spec h r ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      s1.mem = s0.mem ∧
      (∀ reg ∈ ([3, 5, 12, 13, 14, 15] : List Nat), s1.regs reg = s0.regs reg) := by
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hrip0 : s0.rip = BitVec.ofNat 64 (base_useHint6587 + 0) := by simpa using hrip
  let v0 : BitVec 32 := r + BitVec.ofNat 32 127
  let a1 : BitVec 32 := v0 >>> 7
  let sh : BitVec 32 := a1 <<< 10
  let p1 : BitVec 32 := a1 + sh
  let c : BitVec 32 := p1 + BitVec.ofNat 32 0x200000
  let r1_raw : BitVec 32 := c >>> 22
  let r1 : BitVec 32 := r1_raw &&& BitVec.ofNat 32 15
  let r0_neg : BitVec 32 := r1 * BitVec.ofNat 32 0xfff80200
  let r0 : BitVec 32 := r0_neg + r
  let mask : BitVec 32 := BitVec.sshiftRight r0 31
  let corr : BitVec 32 := mask &&& BitVec.ofNat 32 q
  let r0c : BitVec 32 := corr + r0
  let r0m1 : BitVec 32 := r0c - 1#32
  let delta : BitVec 32 := if r0m1.toNat < 261888 then 1#32 else 15#32
  let stepv : BitVec 32 := if (h &&& 1#32) = 0#32 then 0#32 else delta
  let sumv : BitVec 32 := stepv + r1_raw
  let res : BitVec 32 := sumv &&& BitVec.ofNat 32 15
  -- 0: lea 0x7f(%rsi), %eax
  obtain ⟨s1, hr0, hrip1, hmem1, _, hreg1⟩ := run_step_reg_noflags (n := 26)
    (b := base_useHint6587) (off := 0) (len := 3) (dst := 0) (val := v0.setWidth 64)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip0 (by
      rw [step_of_decode decode_uh6587_0]
      simp only [exec, ea, eaOff, putReg_32, hrip0,
        rip_toNat_gen (show base_useHint6587 + 0 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (0 + 3) < 2 ^ 64 by decide),
        Bool.false_eq_true, ite_false, setWidth_32_add_64, BitVec.truncate_eq_setWidth] at hr_in ⊢
      have h0 : (0#64).setWidth 32 = 0#32 := rfl
      have h127 : (BitVec.ofNat 64 127).setWidth 32 = BitVec.ofNat 32 127 := rfl
      rw [hr_in]; change Except.ok ((s0.setReg 0 ((r + (0#64).setWidth 32 + (BitVec.ofNat 64 127).setWidth 32).setWidth 64)).setRip _) = _
      rw [h0, h127, BitVec.add_zero])
  -- 1: shr $0x7, %eax
  obtain ⟨s2, hr1, hrip2, hmem2, _, hreg2⟩ := run_step_reg_flags (n := 25)
    (b := base_useHint6587) (off := 3) (len := 3) (dst := 0) (val := a1.setWidth 64)
    (f := { cf := some (v0.getLsbD 6), pf := some (parity a1.toNat), af := none,
            zf := some (decide (a1 = 0)), sf := some a1.msb, ovf := none })
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip1 (by
      rw [step_of_decode decode_uh6587_1]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip1, hreg1,
        rip_toNat_gen (show base_useHint6587 + 3 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (3 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, BitVec.toNat_ofNat]; rfl)
  -- 2: mov %eax, %ecx
  obtain ⟨s3, hr2, hrip3, hmem3, _, hreg3⟩ := run_step_reg_noflags (n := 24)
    (b := base_useHint6587) (off := 6) (len := 2) (dst := 1) (val := a1.setWidth 64)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip2 (by
      rw [step_of_decode decode_uh6587_2]
      simp only [exec, readSrc, readLoc, writeLoc, State.getReg, putReg_32, hrip2, hreg2,
        rip_toNat_gen (show base_useHint6587 + 6 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (6 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64])
  -- 3: shl $0xa, %eax
  obtain ⟨s4, hr3, hrip4, hmem4, _, hreg4⟩ := run_step_reg_flags (n := 23)
    (b := base_useHint6587) (off := 8) (len := 3) (dst := 0) (val := sh.setWidth 64)
    (f := { cf := some (a1.getLsbD 22), pf := some (parity sh.toNat), af := none,
            zf := some (decide (sh = 0)), sf := some sh.msb, ovf := none })
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip3 (by
      rw [step_of_decode decode_uh6587_3]
      have hax3 : s3.regs 0 = a1.setWidth 64 := by
        simp only [hreg3, hreg2, ite_true, ite_false, show (0 : Nat) ≠ 1 by decide]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip3, hax3,
        rip_toNat_gen (show base_useHint6587 + 8 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (8 + 3) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64, BitVec.toNat_ofNat]; rfl)
  -- 4: add %eax, %ecx
  obtain ⟨s5, hr4, hrip5, hmem5, _, hreg5⟩ := run_step_reg_flags (n := 22)
    (b := base_useHint6587) (off := 11) (len := 2) (dst := 1) (val := p1.setWidth 64)
    (f := (addFlags a1 sh false).2)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip4 (by
      rw [step_of_decode decode_uh6587_4]
      have hcx4 : s4.regs 1 = a1.setWidth 64 := by
        simp only [hreg4, hreg3, ite_true, ite_false, show (1 : Nat) ≠ 0 by decide]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32, hrip4,
        hreg4, hcx4, rip_toNat_gen (show base_useHint6587 + 11 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (11 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, addFlags_false_fst]; rfl)
  -- 5: add $0x200000, %ecx
  obtain ⟨s6, hr5, hrip6, hmem6, _, hreg6⟩ := run_step_reg_flags (n := 21)
    (b := base_useHint6587) (off := 13) (len := 6) (dst := 1) (val := c.setWidth 64)
    (f := (addFlags p1 (BitVec.ofNat 32 0x200000) false).2)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip5 (by
      rw [step_of_decode decode_uh6587_5]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip5, hreg5,
        rip_toNat_gen (show base_useHint6587 + 13 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (13 + 6) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, addFlags_false_fst]; rfl)
  -- 6: shr $0x16, %ecx
  obtain ⟨s7, hr6, hrip7, hmem7, _, hreg7⟩ := run_step_reg_flags (n := 20)
    (b := base_useHint6587) (off := 19) (len := 3) (dst := 1) (val := r1_raw.setWidth 64)
    (f := { cf := some (c.getLsbD 21), pf := some (parity r1_raw.toNat), af := none,
            zf := some (decide (r1_raw = 0)), sf := some r1_raw.msb, ovf := none })
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip6 (by
      rw [step_of_decode decode_uh6587_6]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip6, hreg6,
        rip_toNat_gen (show base_useHint6587 + 19 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (19 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, BitVec.toNat_ofNat]; rfl)
  -- 7: mov %ecx, %eax
  obtain ⟨s8, hr7, hrip8, hmem8, _, hreg8⟩ := run_step_reg_noflags (n := 19)
    (b := base_useHint6587) (off := 22) (len := 2) (dst := 0) (val := r1_raw.setWidth 64)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip7 (by
      rw [step_of_decode decode_uh6587_7]
      simp only [exec, readSrc, readLoc, writeLoc, State.getReg, putReg_32, hrip7, hreg7,
        rip_toNat_gen (show base_useHint6587 + 22 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (22 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64])
  -- 8: and $0xf, %eax
  obtain ⟨s9, hr8, hrip9, hmem9, _, hreg9⟩ := run_step_reg_flags (n := 18)
    (b := base_useHint6587) (off := 24) (len := 3) (dst := 0) (val := r1.setWidth 64)
    (f := logicFlags r1)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip8 (by
      rw [step_of_decode decode_uh6587_8]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip8, hreg8,
        rip_toNat_gen (show base_useHint6587 + 24 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (24 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64]; rfl)
  -- 9: imul $0xfff80200, %eax, %eax
  obtain ⟨s10, hr9, hrip10, hmem10, _, hreg10⟩ := run_step_reg_flags (n := 17)
    (b := base_useHint6587) (off := 27) (len := 6) (dst := 0) (val := r0_neg.setWidth 64)
    (f := { cf := some (decide (r0_neg.toInt ≠ r1.toInt * (BitVec.ofNat 32 0xfff80200).toInt)),
            ovf := some (decide (r0_neg.toInt ≠ r1.toInt * (BitVec.ofNat 32 0xfff80200).toInt)),
            sf := none, zf := none, af := none, pf := none })
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip9 (by
      rw [step_of_decode decode_uh6587_9]
      simp only [exec, execImul, readLoc, readSrc, State.getReg, putReg_32, hrip9, hreg9,
        rip_toNat_gen (show base_useHint6587 + 27 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (27 + 6) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64]; rfl)
  -- 10: add %esi, %eax
  obtain ⟨s11, hr10, hrip11, hmem11, _, hreg11⟩ := run_step_reg_flags (n := 16)
    (b := base_useHint6587) (off := 33) (len := 2) (dst := 0) (val := r0.setWidth 64)
    (f := (addFlags r0_neg r false).2)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip10 (by
      rw [step_of_decode decode_uh6587_10]
      have hsi10 : (s10.regs 6).setWidth 32 = r := by
        simp only [hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1, ite_false,
          show (6 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 1 by decide]
        simpa [BitVec.truncate_eq_setWidth] using hr_in
      have hax10 : s10.regs 0 = r0_neg.setWidth 64 := by simp only [hreg10, ite_true]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32, hrip10,
        hax10, hsi10, rip_toNat_gen (show base_useHint6587 + 33 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (33 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, addFlags_false_fst]; rfl)
  -- 11: mov %eax, %edx
  obtain ⟨s12, hr11, hrip12, hmem12, _, hreg12⟩ := run_step_reg_noflags (n := 15)
    (b := base_useHint6587) (off := 35) (len := 2) (dst := 2) (val := r0.setWidth 64)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip11 (by
      rw [step_of_decode decode_uh6587_11]
      simp only [exec, readSrc, readLoc, writeLoc, State.getReg, putReg_32, hrip11, hreg11,
        rip_toNat_gen (show base_useHint6587 + 35 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (35 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64])
  -- 12: sar $0x1f, %eax
  obtain ⟨s13, hr12, hrip13, hmem13, _, hreg13⟩ := run_step_reg_flags (n := 14)
    (b := base_useHint6587) (off := 37) (len := 3) (dst := 0) (val := mask.setWidth 64)
    (f := { cf := some (r0.getLsbD 30), pf := some (parity mask.toNat), af := none,
            zf := some (decide (mask = 0)), sf := some mask.msb, ovf := none })
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip12 (by
      rw [step_of_decode decode_uh6587_12]
      have hax12 : s12.regs 0 = r0.setWidth 64 := by
        simp only [hreg12, hreg11, ite_true, ite_false, show (0 : Nat) ≠ 2 by decide]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip12, hax12,
        rip_toNat_gen (show base_useHint6587 + 37 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (37 + 3) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64, BitVec.toNat_ofNat]; rfl)
  -- 13: and $0x7fe001, %eax
  obtain ⟨s14, hr13, hrip14, hmem14, _, hreg14⟩ := run_step_reg_flags (n := 13)
    (b := base_useHint6587) (off := 40) (len := 5) (dst := 0) (val := corr.setWidth 64)
    (f := logicFlags corr)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip13 (by
      rw [step_of_decode decode_uh6587_13]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip13, hreg13,
        rip_toNat_gen (show base_useHint6587 + 40 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (40 + 5) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64]; rfl)
  -- 14: add %edx, %eax
  obtain ⟨s15, hr14, hrip15, hmem15, _, hreg15⟩ := run_step_reg_flags (n := 12)
    (b := base_useHint6587) (off := 45) (len := 2) (dst := 0) (val := r0c.setWidth 64)
    (f := (addFlags corr r0 false).2)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip14 (by
      rw [step_of_decode decode_uh6587_14]
      have hdx14 : s14.regs 2 = r0.setWidth 64 := by
        simp only [hreg14, hreg13, hreg12, ite_true, ite_false, show (2 : Nat) ≠ 0 by decide]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32, hrip14,
        hreg14, hdx14, rip_toNat_gen (show base_useHint6587 + 45 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (45 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, addFlags_false_fst]; rfl)
  -- 15: dec %eax
  obtain ⟨s16, hr15, hrip16, hmem16, _, hreg16⟩ := run_step_reg_flags (n := 11)
    (b := base_useHint6587) (off := 47) (len := 2) (dst := 0) (val := r0m1.setWidth 64)
    (f := { (subFlags r0c 1#32 false).2 with cf := s15.flags.cf })
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip15 (by
      rw [step_of_decode decode_uh6587_15]
      simp only [exec, execUnary, readLocRW, writeLoc, State.getReg, putReg_32, hrip15, hreg15,
        rip_toNat_gen (show base_useHint6587 + 47 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (47 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, subFlags_false_fst]; rfl)
  -- 16: cmp $0x3ff00, %eax
  obtain ⟨s17, hr16, hrip17, hmem17, hfl17, hreg17⟩ := run_step_flags_only (n := 10)
    (b := base_useHint6587) (off := 49) (len := 5)
    (f := (subFlags r0m1 (BitVec.ofNat 32 261888) false).2)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip16 (by
      rw [step_of_decode decode_uh6587_16]
      simp only [exec, execAlu, readLoc, readSrc, State.getReg, hrip16, hreg16,
        rip_toNat_gen (show base_useHint6587 + 49 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (49 + 5) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64])
  -- 17: mov $1, %eax
  obtain ⟨s18, hr17, hrip18, hmem18, hfl18, hreg18⟩ := run_step_reg_noflags (n := 9)
    (b := base_useHint6587) (off := 54) (len := 5) (dst := 0) (val := (1#32).setWidth 64)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip17 (by
      rw [step_of_decode decode_uh6587_17]
      simp only [exec, readSrc, writeLoc, putReg_32, hrip17,
        rip_toNat_gen (show base_useHint6587 + 54 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (54 + 5) < 2 ^ 64 by decide)])
  -- 18: mov $0xf, %edx
  obtain ⟨s19, hr18, hrip19, hmem19, hfl19, hreg19⟩ := run_step_reg_noflags (n := 8)
    (b := base_useHint6587) (off := 59) (len := 5) (dst := 2) (val := (15#32).setWidth 64)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip18 (by
      rw [step_of_decode decode_uh6587_18]
      simp only [exec, readSrc, writeLoc, putReg_32, hrip18,
        rip_toNat_gen (show base_useHint6587 + 59 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (59 + 5) < 2 ^ 64 by decide)])
  -- 19: cmovb %eax, %edx
  obtain ⟨s20, hr19, hrip20, hmem20, _, hreg20⟩ := run_step_reg_noflags (n := 7)
    (b := base_useHint6587) (off := 64) (len := 3) (dst := 2) (val := delta.setWidth 64)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip19 (by
      rw [step_of_decode decode_uh6587_19]
      have hax19 : s19.regs 0 = (1#32).setWidth 64 := by
        simp only [hreg19, hreg18, ite_true, ite_false, show (0 : Nat) ≠ 2 by decide]
      have hfl19_eq : s19.flags = (subFlags r0m1 (BitVec.ofNat 32 261888) false).2 := by
        rw [hfl19, hfl18, hfl17]
      simp only [exec, readLoc, condition, subFlags, State.getReg, putReg_32, hrip19, hfl19_eq,
        hax19, hreg19, ite_true, rip_toNat_gen (show base_useHint6587 + 64 < 2 ^ 64 by decide),
        Nat.add_assoc, Nat.mod_eq_of_lt (show base_useHint6587 + (64 + 3) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64, Bool.toNat_false, Nat.add_zero, BitVec.toNat_ofNat]
      by_cases hlt : r0m1.toNat < 261888 <;> simp [hlt, delta])
  -- 20: xor %eax, %eax
  obtain ⟨s21, hr20, hrip21, hmem21, _, hreg21⟩ := run_step_reg_flags (n := 6)
    (b := base_useHint6587) (off := 67) (len := 2) (dst := 0) (val := (0#32).setWidth 64)
    (f := logicFlags (0#32))
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip20 (by
      rw [step_of_decode decode_uh6587_20]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32, hrip20,
        rip_toNat_gen (show base_useHint6587 + 67 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (67 + 2) < 2 ^ 64 by decide),
        bv32_xor_self])
  -- 21: test $1, %dil
  obtain ⟨s22, hr21, hrip22, hmem22, hfl22, hreg22⟩ := run_step_flags_only (n := 5)
    (b := base_useHint6587) (off := 69) (len := 4)
    (f := logicFlags (h.setWidth 8 &&& 1#8))
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip21 (by
      rw [step_of_decode decode_uh6587_21]
      have hdi21 : (s21.regs 7).setWidth 8 = h.setWidth 8 := by
        have h7 : s21.regs 7 = s0.regs 7 := by
          simp only [hreg21, hreg20, hreg19, hreg18, hreg17, hreg16, hreg15, hreg14, hreg13, hreg12,
            hreg11, hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1, ite_false,
            show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 2 by decide, show (7 : Nat) ≠ 1 by decide]
        rw [h7, ← hh, BitVec.truncate_eq_setWidth]; ext i hi; simp
      simp only [exec, readLoc, readSrc, State.getReg, hrip21, hdi21,
        rip_toNat_gen (show base_useHint6587 + 69 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (69 + 4) < 2 ^ 64 by decide)])
  -- 22: cmovne %edx, %eax
  obtain ⟨s23, hr22, hrip23, hmem23, _, hreg23⟩ := run_step_reg_noflags (n := 4)
    (b := base_useHint6587) (off := 73) (len := 3) (dst := 0) (val := stepv.setWidth 64)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip22 (by
      rw [step_of_decode decode_uh6587_22]
      have hdx22 : s22.regs 2 = delta.setWidth 64 := by
        simp only [hreg22, hreg21, hreg20, ite_true, ite_false, show (2 : Nat) ≠ 0 by decide]
      have hax22 : s22.regs 0 = (0#32).setWidth 64 := by
        simp only [hreg22, hreg21, ite_true]
      simp only [exec, readLoc, condition, logicFlags, State.getReg, putReg_32, hrip22, hfl22,
        hdx22, hax22, rip_toNat_gen (show base_useHint6587 + 73 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (73 + 3) < 2 ^ 64 by decide),
        setWidth_32_setWidth_64]
      by_cases hz : h &&& 1#32 = 0#32
      · have hz8 : h.setWidth 8 &&& 1#8 = 0#8 := (bv8_and_1_eq_zero_iff h).2 hz
        simp [hz, hz8, stepv]
      · have hz8 : h.setWidth 8 &&& 1#8 ≠ 0#8 := fun heq => hz ((bv8_and_1_eq_zero_iff h).1 heq)
        simp [hz, hz8, stepv])
  -- 23: add %ecx, %eax
  obtain ⟨s24, hr23, hrip24, hmem24, _, hreg24⟩ := run_step_reg_flags (n := 3)
    (b := base_useHint6587) (off := 76) (len := 2) (dst := 0) (val := sumv.setWidth 64)
    (f := (addFlags stepv r1_raw false).2)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip23 (by
      rw [step_of_decode decode_uh6587_23]
      have hcx23 : s23.regs 1 = r1_raw.setWidth 64 := by
        simp only [hreg23, hreg22, hreg21, hreg20, hreg19, hreg18, hreg17, hreg16, hreg15, hreg14,
          hreg13, hreg12, hreg11, hreg10, hreg9, hreg8, hreg7, ite_true, ite_false,
          show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 2 by decide]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32, hrip23,
        hreg23, hcx23, rip_toNat_gen (show base_useHint6587 + 76 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (76 + 2) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64, addFlags_false_fst]; rfl)
  -- 24: and $0xf, %eax
  obtain ⟨s25, hr24, hrip25, hmem25, _, hreg25⟩ := run_step_reg_flags (n := 2)
    (b := base_useHint6587) (off := 78) (len := 3) (dst := 0) (val := res.setWidth 64)
    (f := logicFlags res)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) hrip24 (by
      rw [step_of_decode decode_uh6587_24]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip24, hreg24,
        rip_toNat_gen (show base_useHint6587 + 78 < 2 ^ 64 by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base_useHint6587 + (78 + 3) < 2 ^ 64 by decide),
        ite_true, setWidth_32_setWidth_64]; rfl)
  -- 25: ret
  have hmem25_eq : s25.mem = s0.mem := by
    rw [hmem25, hmem24, hmem23, hmem22, hmem21, hmem20, hmem19, hmem18, hmem17, hmem16,
      hmem15, hmem14, hmem13, hmem12, hmem11, hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4,
      hmem3, hmem2, hmem1]
  have hSP25 : s25.regs 4 = BitVec.ofNat 64 SP := by
    simp only [hreg25, hreg24, hreg23, hreg22, hreg21, hreg20, hreg19, hreg18, hreg17,
      hreg16, hreg15, hreg14, hreg13, hreg12, hreg11, hreg10, hreg9, hreg8, hreg7, hreg6, hreg5,
      hreg4, hreg3, hreg2, hreg1, ite_false, show (4 : Nat) ≠ 0 by decide,
      show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, hSP]
  have hr25 := run_ret_exit (b := base_useHint6587) (off := 81) (SP := SP)
    (by decide) (by decide) (fetch_useHint6587 (by decide)) decode_uh6587_25
    hrip25 hSP25 hSPbound (by rw [hmem25_eq]; exact hSPacc) (by rw [hmem25_eq]; exact hra)
  dsimp only at hr25
  let s26 := (s25.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0)
  have hrun : program.run 27 s0 = .ok (.returned s26) := by
    rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, hr14, hr15,
      hr16, hr17, hr18, hr19, hr20, hr21, hr22, hr23, hr24, hr25]
  refine ⟨s26, hrun, ?_, ?_, ?_, ?_⟩
  · simp only [s26, State.setRip, State.setReg, hreg25, ite_true, ite_false,
      show (0 : Nat) ≠ 4 by decide, BitVec.truncate_eq_setWidth, setWidth_32_setWidth_64]
    show res = useHint6587Spec h r
    have hr1_eq : r1 = highBits6587Spec r := by
      unfold highBits6587Spec; dsimp only [r1, r1_raw, c, p1, sh, a1, v0]; rw [mul_1025_eq_add_shl10]
    have hr0_eq : r0 = r - r1 * BitVec.ofNat 32 523776 := neg_two_gamma2_6587 r1 r
    have hr0c_eq : r0c = r0 + (BitVec.sshiftRight r0 31 &&& BitVec.ofNat 32 q) := BitVec.add_comm corr r0
    have hres_eq : res = (r1 + stepv) &&& BitVec.ofNat 32 15 := add_and_15_left r1_raw stepv
    rw [hres_eq]
    unfold useHint6587Spec
    dsimp only [stepv, delta, r0m1, r0c, corr, mask, r0, r0_neg] at hr0_eq hr0c_eq ⊢
    simp only [← hr1_eq, ← hr0_eq, ← hr0c_eq]
  · simp [s26, State.setRip, State.setReg]
  · exact hmem25_eq
  · intro reg hreg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hreg
    rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [s26, State.setRip, State.setReg, hreg25, hreg24, hreg23, hreg22, hreg21,
        hreg20, hreg19, hreg18, hreg17, hreg16, hreg15, hreg14, hreg13, hreg12, hreg11, hreg10,
        hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1]

end MldsaX86
