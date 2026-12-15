/-
Binary-level correctness proof of `mldsa_ntt_butterfly` (ML-DSA Montgomery reduction +
Cooley-Tukey butterfly + 32-bit reduction) under Janus x86-64 semantics.
-/
import MldsaX86.Code
import MldsaX86.Spec
import MldsaX86.Decodes
import Janus.Amd64.Run
import Janus.Arm64.MemoryLemmas

namespace MldsaX86
open Janus.Amd64
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Fetch, decode, and register-update helpers -/

private theorem step_of_decode {w : List Nat} {i : Instr} {n : Nat} {s : State}
    (h : decode w = some (i, n)) :
    Janus.Amd64.step w s = exec i n s := by
  simp [Janus.Amd64.step, h]

private theorem fetch_window {off : Nat} (hoff : off < codeLen) :
    program.fetch (base + off) = some (window off) := by
  simp only [program, Program.fetch, Program.fetchIn, base, codeLen, window] at hoff ⊢
  have hle : 0x2011c0 ≤ 0x2011c0 + off := Nat.le_add_right _ _
  have hlt : 0x2011c0 + off < 0x2011c0 + code.length := by
    have : code.length = 73 := by decide
    omega
  simp [hle, hlt]

private theorem rip_toNat {off : Nat} (hoff : off ≤ codeLen) :
    (BitVec.ofNat 64 (base + off)).toNat = base + off := by
  simp only [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by unfold base codeLen at *; omega)

private theorem rip_base_toNat : (BitVec.ofNat 64 base).toNat = base := by decide

private theorem rip_ne_exit {off : Nat} (hoff : off ≤ codeLen) :
    (BitVec.ofNat 64 (base + off)).toNat ≠ program.exitAddr := by
  rw [rip_toNat hoff]; simp only [base, program]; omega

private theorem stub_none (a : Nat) : program.stubAt a = none := rfl

private theorem putReg_64 (s : State) (r : Nat) (v : BitVec 64) :
    s.putReg 64 r v = s.setReg r v := by
  simp [State.putReg, State.setReg, BitVec.setWidth_eq]

private theorem putReg_32 (s : State) (r : Nat) (v : BitVec 32) :
    s.putReg 32 r v = s.setReg r (v.setWidth 64) := by
  simp [State.putReg, State.setReg]

private theorem setWidth_32_setWidth_64 (x : BitVec 32) :
    (x.setWidth 64).setWidth 32 = x := by
  ext i hi; simp [BitVec.getLsbD_setWidth, hi]

private theorem setWidth_32_add_64 (a b : BitVec 64) :
    (a + b).setWidth 32 = a.setWidth 32 + b.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, Nat.add_mod]

/-! ## Decodes imported from `MldsaX86.Decodes` -/

/-! ## Compact step transition lemmas (abstracting away unused flags) -/

private theorem run_step_reg64 {n off len dst : Nat} {s : State} {val : BitVec 64}
    (hoff : off < codeLen) (hnext : off + len ≤ codeLen)
    (hrip : s.rip = BitVec.ofNat 64 (base + off))
    (hstep : ∃ f, Janus.Amd64.step (window off) s =
      .ok (((s.setReg dst val).setFlags f).setRip (BitVec.ofNat 64 (base + (off + len))))) :
    ∃ s', program.run (n + 1) s = program.run n s' ∧
      s'.rip = BitVec.ofNat 64 (base + (off + len)) ∧
      s'.mem = s.mem ∧
      s'.regs = fun i => if i = dst then val else s.regs i := by
  obtain ⟨f, hf⟩ := hstep
  refine ⟨((s.setReg dst val).setFlags f).setRip (BitVec.ofNat 64 (base + (off + len))), ?_, rfl, rfl, rfl⟩
  exact Program.run_succ_step
    (by rw [hrip]; exact rip_ne_exit (by omega))
    (stub_none _)
    (by rw [hrip, rip_toNat (by omega)]; exact fetch_window hoff)
    hf

private theorem run_step_reg64_noflags {n off len dst : Nat} {s : State} {val : BitVec 64}
    (hoff : off < codeLen) (hnext : off + len ≤ codeLen)
    (hrip : s.rip = BitVec.ofNat 64 (base + off))
    (hstep : Janus.Amd64.step (window off) s =
      .ok ((s.setReg dst val).setRip (BitVec.ofNat 64 (base + (off + len))))) :
    ∃ s', program.run (n + 1) s = program.run n s' ∧
      s'.rip = BitVec.ofNat 64 (base + (off + len)) ∧
      s'.mem = s.mem ∧
      s'.regs = fun i => if i = dst then val else s.regs i := by
  refine ⟨(s.setReg dst val).setRip (BitVec.ofNat 64 (base + (off + len))), ?_, rfl, rfl, rfl⟩
  exact Program.run_succ_step
    (by rw [hrip]; exact rip_ne_exit (by omega))
    (stub_none _)
    (by rw [hrip, rip_toNat (by omega)]; exact fetch_window hoff)
    hstep

/-- **Headline binary correctness theorem for `mldsa_ntt_butterfly`.**

For any initial x86-64 machine state `s0` at `s0.rip = base` with:
- `rdi` holding `u : BitVec 32` in its low 32 bits,
- `rsi` holding `v : BitVec 32` in its low 32 bits,
- `rdx` holding `zeta : BitVec 32` in its low 32 bits,
- `rcx` holding output buffer pointer `P` with 8 writable bytes `[P, P + 8)`,
- `rsp` holding stack pointer `SP` with readable return address `0` (the program's
  `exitAddr`) at `[SP, SP + 8)`, disjoint from `[P, P + 8)`,

running `program` for 20 steps terminates cleanly with `.ok (.returned s1)` where:
1. `(s1.regs 0).truncate 32 = (butterflySpec u v zeta).2.2` (`eax = BaseField::reduce(u + t)`),
2. `BitVec.ofNat 32 (s1.mem.readLE P 4) = (butterflySpec u v zeta).1` (`out[0] = u + t`),
3. `BitVec.ofNat 32 (s1.mem.readLE (P + 4) 4) = (butterflySpec u v zeta).2.1` (`out[1] = u - t`),
4. `s1.regs 4 = BitVec.ofNat 64 (SP + 8)` (return address popped),
5. every memory byte outside `[P, P + 8)` is unchanged, and
6. every callee-saved register (`rbx, rbp, r12, r13, r14, r15`) is unchanged. -/
theorem mldsa_butterfly_correct (s0 : State) (u v zeta : BitVec 32) (P SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 base)
    (hu : (s0.regs 7).truncate 32 = u)
    (hv : (s0.regs 6).truncate 32 = v)
    (hz : (s0.regs 2).truncate 32 = zeta)
    (hP : s0.regs 1 = BitVec.ofNat 64 P)
    (hSP : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPacc : s0.mem.accessible P 8 true = true)
    (hSPacc : s0.mem.accessible SP 8 false = true)
    (hdisj : P + 8 ≤ SP ∨ SP + 8 ≤ P)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ s1, program.run 20 s0 = .ok (.returned s1) ∧
      (s1.regs 0).truncate 32 = (butterflySpec u v zeta).2.2 ∧
      BitVec.ofNat 32 (s1.mem.readLE P 4) = (butterflySpec u v zeta).1 ∧
      BitVec.ofNat 32 (s1.mem.readLE (P + 4) 4) = (butterflySpec u v zeta).2.1 ∧
      s1.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ a, ¬ (P ≤ a ∧ a < P + 8) → s1.mem.bytes a = s0.mem.bytes a) ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), s1.regs r = s0.regs r) := by
  have hPbound : P + 8 ≤ 2 ^ 48 := accessible_bound _ hPacc
  have hSPbound : SP + 8 ≤ 2 ^ 48 := accessible_bound _ hSPacc
  have hP4_0_w : s0.mem.accessible P 4 true = true := accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)
  have hP4_0_r : s0.mem.accessible P 4 false = true := accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega)
  have hP4_1_w : s0.mem.accessible (P + 4) 4 true = true := accessible_sub s0.mem hPacc (Or.inr rfl) (by omega) (by omega)
  have hP4_1_r : s0.mem.accessible (P + 4) 4 false = true := accessible_sub s0.mem hPacc (Or.inl rfl) (by omega) (by omega)
  let prod : BitVec 64 := BitVec.signExtend 64 v * BitVec.signExtend 64 zeta
  let qprod : BitVec 64 := qinvShl32 * prod
  let t1 : BitVec 64 := BitVec.sshiftRight qprod 32
  let t2 : BitVec 64 := t1 * negQ64
  let t3 : BitVec 64 := t2 + prod
  let t4 : BitVec 64 := t3 >>> 32
  let hi : BitVec 32 := u + t4.truncate 32
  let hiBias : BitVec 32 := hi + BitVec.ofNat 32 0x400000
  let lo : BitVec 32 := u - t4.truncate 32
  let qred : BitVec 32 := BitVec.sshiftRight hiBias 23
  let qmul : BitVec 32 := qred * negQ32
  let res : BitVec 32 := qmul + hi
  -- 0: movslq %edx, %rax
  obtain ⟨s1, hr0, hrip1, hmem1, hreg1⟩ := run_step_reg64_noflags (n := 19) (off := 0) (len := 3)
    (dst := 0) (val := BitVec.signExtend 64 zeta) (by decide) (by decide) hrip (by
      rw [step_of_decode decode_0]
      simp only [exec, readLoc, State.getReg, putReg_64, hrip, rip_base_toNat,
        Nat.zero_add, Nat.mod_eq_of_lt (show base + 3 < 2 ^ 64 by unfold base; omega),
        ite_true, BitVec.truncate_eq_setWidth] at hz ⊢
      rw [hz])
  -- 1: movslq %esi, %rdx
  obtain ⟨s2, hr1, hrip2, hmem2, hreg2⟩ := run_step_reg64_noflags (n := 18) (off := 3) (len := 3)
    (dst := 2) (val := BitVec.signExtend 64 v) (by decide) (by decide) hrip1 (by
      rw [step_of_decode decode_1]
      simp only [exec, readLoc, State.getReg, putReg_64, hrip1, hreg1,
        rip_toNat (show 3 ≤ codeLen by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base + (3 + 3) < 2 ^ 64 by unfold base; omega),
        ite_true, ite_false, show (6 : Nat) ≠ 0 by decide, BitVec.truncate_eq_setWidth] at hv ⊢
      rw [hv])
  -- 2: imul %rax, %rdx
  obtain ⟨s3, hr2, hrip3, hmem3, hreg3⟩ := run_step_reg64 (n := 17) (off := 6) (len := 4)
    (dst := 2) (val := prod) (by decide) (by decide) hrip2 (by
      rw [step_of_decode decode_2]
      simp only [exec, execImul, readLoc, readSrc, State.getReg, putReg_64, hrip2, hreg2, hreg1,
        rip_toNat (show 6 ≤ codeLen by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base + (6 + 4) < 2 ^ 64 by unfold base; omega),
        ite_true, ite_false, show (0 : Nat) ≠ 2 by decide, BitVec.setWidth_eq]
      exact ⟨_, rfl⟩)
  -- 3: movabs $0x0380200100000000, %rax
  obtain ⟨s4, hr3, hrip4, hmem4, hreg4⟩ := run_step_reg64_noflags (n := 16) (off := 10) (len := 10)
    (dst := 0) (val := qinvShl32) (by decide) (by decide) hrip3 (by
      rw [step_of_decode decode_3]
      simp only [exec, readSrc, writeLoc, putReg_64, hrip3,
        rip_toNat (show 10 ≤ codeLen by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base + (10 + 10) < 2 ^ 64 by unfold base; omega)]
      rfl)
  -- 4: imul %rdx, %rax
  obtain ⟨s5, hr4, hrip5, hmem5, hreg5⟩ := run_step_reg64 (n := 15) (off := 20) (len := 4)
    (dst := 0) (val := qprod) (by decide) (by decide) hrip4 (by
      rw [step_of_decode decode_4]
      simp only [exec, execImul, readLoc, readSrc, State.getReg, putReg_64, hrip4, hreg4, hreg3,
        rip_toNat (show 20 ≤ codeLen by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base + (20 + 4) < 2 ^ 64 by unfold base; omega),
        ite_true, ite_false, show (2 : Nat) ≠ 0 by decide, BitVec.setWidth_eq]
      exact ⟨_, rfl⟩)
  -- 5: sar $0x20, %rax
  obtain ⟨s6, hr5, hrip6, hmem6, hreg6⟩ := run_step_reg64 (n := 14) (off := 24) (len := 4)
    (dst := 0) (val := t1) (by decide) (by decide) hrip5 (by
      rw [step_of_decode decode_5]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_64, hrip5, hreg5,
        rip_toNat (show 24 ≤ codeLen by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base + (24 + 4) < 2 ^ 64 by unfold base; omega),
        ite_true, BitVec.setWidth_eq, BitVec.toNat_ofNat]
      exact ⟨_, rfl⟩)
  -- 6: imul $-q, %rax, %rax
  obtain ⟨s7, hr6, hrip7, hmem7, hreg7⟩ := run_step_reg64 (n := 13) (off := 28) (len := 7)
    (dst := 0) (val := t2) (by decide) (by decide) hrip6 (by
      rw [step_of_decode decode_6]
      simp only [exec, execImul, readLoc, readSrc, State.getReg, putReg_64, hrip6, hreg6,
        rip_toNat (show 28 ≤ codeLen by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base + (28 + 7) < 2 ^ 64 by unfold base; omega),
        ite_true, BitVec.setWidth_eq]
      exact ⟨_, rfl⟩)
  -- 7: add %rdx, %rax
  obtain ⟨s8, hr7, hrip8, hmem8, hreg8⟩ := run_step_reg64 (n := 12) (off := 35) (len := 3)
    (dst := 0) (val := t3) (by decide) (by decide) hrip7 (by
      rw [step_of_decode decode_7]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_64, hrip7,
        hreg7, hreg6, hreg5, hreg4, hreg3,
        rip_toNat (show 35 ≤ codeLen by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base + (35 + 3) < 2 ^ 64 by unfold base; omega),
        ite_true, ite_false, show (2 : Nat) ≠ 0 by decide, BitVec.setWidth_eq, addFlags_false_fst]
      exact ⟨_, rfl⟩)
  -- 8: shr $0x20, %rax
  obtain ⟨s9, hr8, hrip9, hmem9, hreg9⟩ := run_step_reg64 (n := 11) (off := 38) (len := 4)
    (dst := 0) (val := t4) (by decide) (by decide) hrip8 (by
      rw [step_of_decode decode_8]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_64, hrip8, hreg8,
        rip_toNat (show 38 ≤ codeLen by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base + (38 + 4) < 2 ^ 64 by unfold base; omega),
        ite_true, BitVec.setWidth_eq, BitVec.toNat_ofNat]
      exact ⟨_, rfl⟩)
  -- 9: lea (%rdi, %rax, 1), %edx
  obtain ⟨s10, hr9, hrip10, hmem10, hreg10⟩ := run_step_reg64_noflags (n := 10) (off := 42) (len := 3)
    (dst := 2) (val := hi.setWidth 64) (by decide) (by decide) hrip9 (by
      rw [step_of_decode decode_9]
      simp only [exec, ea, eaOff, putReg_32, hrip9, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1,
        rip_toNat (show 42 ≤ codeLen by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base + (42 + 3) < 2 ^ 64 by unfold base; omega),
        Bool.false_eq_true, ite_true, ite_false, show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 2 by decide,
        BitVec.add_zero, BitVec.shiftLeft_zero, setWidth_32_add_64, BitVec.truncate_eq_setWidth] at hu ⊢
      rw [hu])
  -- 10: lea (%rdi, %rax, 1), %esi
  obtain ⟨s11, hr10, hrip11, hmem11, hreg11⟩ := run_step_reg64_noflags (n := 9) (off := 45) (len := 3)
    (dst := 6) (val := hi.setWidth 64) (by decide) (by decide) hrip10 (by
      rw [step_of_decode decode_10]
      simp only [exec, ea, eaOff, putReg_32, hrip10, hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1,
        rip_toNat (show 45 ≤ codeLen by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base + (45 + 3) < 2 ^ 64 by unfold base; omega),
        Bool.false_eq_true, ite_true, ite_false, show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 2 by decide,
        show (0 : Nat) ≠ 2 by decide, BitVec.add_zero, BitVec.shiftLeft_zero, setWidth_32_add_64,
        BitVec.truncate_eq_setWidth] at hu ⊢
      rw [hu])
  -- 11: add $0x400000, %esi
  obtain ⟨s12, hr11, hrip12, hmem12, hreg12⟩ := run_step_reg64 (n := 8) (off := 48) (len := 6)
    (dst := 6) (val := hiBias.setWidth 64) (by decide) (by decide) hrip11 (by
      rw [step_of_decode decode_11]
      simp only [exec, execAlu, readLocRW, readSrc, writeLoc, State.getReg, putReg_32, hrip11, hreg11,
        rip_toNat (show 48 ≤ codeLen by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base + (48 + 6) < 2 ^ 64 by unfold base; omega),
        ite_true, setWidth_32_setWidth_64, addFlags_false_fst]
      exact ⟨_, rfl⟩)
  -- 12: sub %eax, %edi
  obtain ⟨s13, hr12, hrip13, hmem13, hreg13⟩ := run_step_reg64 (n := 7) (off := 54) (len := 2)
    (dst := 7) (val := lo.setWidth 64) (by decide) (by decide) hrip12 (by
      rw [step_of_decode decode_12]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32, hrip12,
        hreg12, hreg11, hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1,
        rip_toNat (show 54 ≤ codeLen by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base + (54 + 2) < 2 ^ 64 by unfold base; omega),
        ite_true, ite_false, show (7 : Nat) ≠ 6 by decide, show (7 : Nat) ≠ 2 by decide,
        show (7 : Nat) ≠ 0 by decide, show (0 : Nat) ≠ 6 by decide, show (0 : Nat) ≠ 2 by decide,
        BitVec.truncate_eq_setWidth] at hu ⊢
      rw [hu, subFlags_false_fst]
      exact ⟨_, rfl⟩)
  -- 13: mov %edx, (%rcx)
  have hmem13_eq : s13.mem = s0.mem := by
    rw [hmem13, hmem12, hmem11, hmem10, hmem9, hmem8, hmem7, hmem6, hmem5, hmem4, hmem3, hmem2, hmem1]
  have hP13 : s13.regs 1 = BitVec.ofNat 64 P := by
    simp only [hreg13, hreg12, hreg11, hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3,
      hreg2, hreg1, ite_false, show (1 : Nat) ≠ 7 by decide, show (1 : Nat) ≠ 6 by decide,
      show (1 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 0 by decide, hP]
  have hPmod : (BitVec.ofNat 64 P).toNat = P := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  let m1 : Memory := s0.mem.writeLE P 4 hi.toNat
  let s14 : State := ({ s13 with mem := m1 }).setRip (BitVec.ofNat 64 (base + 58))
  have hs13 : Janus.Amd64.step (window 56) s13 = .ok s14 := by
    rw [step_of_decode decode_13]
    have hdx13 : s13.regs 2 = hi.setWidth 64 := by
      simp only [hreg13, hreg12, hreg11, hreg10, ite_true, ite_false,
        show (2 : Nat) ≠ 7 by decide, show (2 : Nat) ≠ 6 by decide]
    simp only [exec, readSrc, readLoc, writeLoc, store, ea, eaOff, State.getReg, hrip13, hP13,
      hdx13, hmem13_eq, rip_toNat (show 56 ≤ codeLen by decide), Nat.add_assoc,
      Nat.mod_eq_of_lt (show base + (56 + 2) < 2 ^ 64 by unfold base; omega),
      Bool.false_eq_true, ite_false, setWidth_32_setWidth_64]
    have haddr : (BitVec.ofNat 64 P + 0 + 0#64).toNat = P := by
      simpa using hPmod
    have h4 : (32 : Nat) / 8 = 4 := rfl
    simp only [haddr, h4, hP4_0_r, hP4_0_w, ite_true]
    rfl
  have hr13 : program.run 7 s13 = program.run 6 s14 :=
    Program.run_succ_step (by rw [hrip13]; exact rip_ne_exit (by decide)) (stub_none _)
      (by rw [hrip13, rip_toNat (by decide)]; exact fetch_window (by decide)) hs13
  -- 14: mov %edi, 4(%rcx)
  let m2 : Memory := m1.writeLE (P + 4) 4 lo.toNat
  let s15 : State := ({ s14 with mem := m2 }).setRip (BitVec.ofNat 64 (base + 61))
  have hrip14 : s14.rip = BitVec.ofNat 64 (base + 58) := rfl
  have hs14 : Janus.Amd64.step (window 58) s14 = .ok s15 := by
    rw [step_of_decode decode_14]
    have hP4mod : (BitVec.ofNat 64 P + BitVec.ofNat 64 4).toNat = P + 4 := by
      rw [BitVec.toNat_add, hPmod]
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hacc1_w : m1.accessible (P + 4) 4 true = true := by
      unfold m1; rw [accessible_writeLE]; exact hP4_1_w
    have hacc1_r : m1.accessible (P + 4) 4 false = true := by
      unfold m1; rw [accessible_writeLE]; exact hP4_1_r
    have hdi14 : s14.regs 7 = lo.setWidth 64 := by
      simp only [s14, State.setRip, hreg13, ite_true]
    have hP14 : s14.regs 1 = BitVec.ofNat 64 P := hP13
    have hmem14 : s14.mem = m1 := rfl
    simp only [exec, readSrc, readLoc, writeLoc, store, ea, eaOff, State.getReg, hrip14, hmem14,
      hP14, hdi14, rip_toNat (show 58 ≤ codeLen by decide), Nat.add_assoc,
      Nat.mod_eq_of_lt (show base + (58 + 3) < 2 ^ 64 by unfold base; omega),
      Bool.false_eq_true, ite_false, setWidth_32_setWidth_64]
    have haddr : (BitVec.ofNat 64 P + 0 + 4#64).toNat = P + 4 := by
      simpa using hP4mod
    have h4 : (32 : Nat) / 8 = 4 := rfl
    simp only [haddr, h4, hacc1_r, hacc1_w, ite_true]
    rfl
  have hr14 : program.run 6 s14 = program.run 5 s15 :=
    Program.run_succ_step (by rw [hrip14]; exact rip_ne_exit (by decide)) (stub_none _)
      (by rw [hrip14, rip_toNat (by decide)]; exact fetch_window (by decide)) hs14
  -- 15: sar $0x17, %esi
  have hrip15 : s15.rip = BitVec.ofNat 64 (base + 61) := rfl
  obtain ⟨s16, hr15, hrip16, hmem16, hreg16⟩ := run_step_reg64 (n := 4) (off := 61) (len := 3)
    (dst := 6) (val := qred.setWidth 64) (by decide) (by decide) hrip15 (by
      rw [step_of_decode decode_15]
      have hsi15 : s15.regs 6 = hiBias.setWidth 64 := by
        simp only [s15, s14, State.setRip, hreg13, hreg12, ite_true, ite_false, show (6 : Nat) ≠ 7 by decide]
      simp only [exec, execShift, readLocRW, readSrc, writeLoc, State.getReg, putReg_32,
        hrip15, hsi15, rip_toNat (show 61 ≤ codeLen by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base + (61 + 3) < 2 ^ 64 by unfold base; omega),
        setWidth_32_setWidth_64, BitVec.toNat_ofNat]
      exact ⟨_, rfl⟩)
  -- 16: imul $-q, %esi, %eax
  obtain ⟨s17, hr16, hrip17, hmem17, hreg17⟩ := run_step_reg64 (n := 3) (off := 64) (len := 6)
    (dst := 0) (val := qmul.setWidth 64) (by decide) (by decide) hrip16 (by
      rw [step_of_decode decode_16]
      simp only [exec, execImul, readLoc, readSrc, State.getReg, putReg_32, hrip16, hreg16,
        rip_toNat (show 64 ≤ codeLen by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base + (64 + 6) < 2 ^ 64 by unfold base; omega),
        ite_true, setWidth_32_setWidth_64]
      exact ⟨_, rfl⟩)
  -- 17: add %edx, %eax
  obtain ⟨s18, hr17, hrip18, hmem18, hreg18⟩ := run_step_reg64 (n := 2) (off := 70) (len := 2)
    (dst := 0) (val := res.setWidth 64) (by decide) (by decide) hrip17 (by
      rw [step_of_decode decode_17]
      have hdx17 : s17.regs 2 = hi.setWidth 64 := by
        simp only [hreg17, hreg16, s15, s14, State.setRip, hreg13, hreg12, hreg11, hreg10,
          ite_true, ite_false, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 6 by decide,
          show (2 : Nat) ≠ 7 by decide]
      simp only [exec, execAlu, readLocRW, readLoc, readSrc, writeLoc, State.getReg, putReg_32,
        hrip17, hreg17, hdx17, rip_toNat (show 70 ≤ codeLen by decide), Nat.add_assoc,
        Nat.mod_eq_of_lt (show base + (70 + 2) < 2 ^ 64 by unfold base; omega),
        ite_true, setWidth_32_setWidth_64, addFlags_false_fst]
      exact ⟨_, rfl⟩)
  -- 18: ret
  have hmem18_eq : s18.mem = m2 := by rw [hmem18, hmem17, hmem16]; rfl
  have hSP18 : s18.regs 4 = BitVec.ofNat 64 SP := by
    simp only [hreg18, hreg17, hreg16, s15, s14, State.setRip, hreg13, hreg12, hreg11, hreg10,
      hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1, ite_false,
      show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 6 by decide,
      show (4 : Nat) ≠ 7 by decide, show (4 : Nat) ≠ 2 by decide, hSP]
  let s19 : State := (s18.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0)
  have hs18 : Janus.Amd64.step (window 72) s18 = .ok s19 := by
    rw [step_of_decode decode_18]
    have hSPmod : (BitVec.ofNat 64 SP).toNat = SP := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have hSPadd : BitVec.ofNat 64 SP + BitVec.ofNat 64 (8 + 0) = BitVec.ofNat 64 (SP + 8) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hSPmod]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega)]
    have hSPacc2 : m2.accessible SP 8 false = true := by
      unfold m2 m1; rw [accessible_writeLE, accessible_writeLE]; exact hSPacc
    have hreadSP : m2.readLE SP 8 = 0 := by
      unfold m2 m1
      rw [readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_of_disjoint _ _ (by omega), hra]
    simp only [exec, load, branchTo, hrip18, hmem18_eq, hSP18, hSPmod, hSPacc2, hreadSP,
      hSPadd, rip_toNat (show 72 ≤ codeLen by decide), BitVec.toNat_ofNat, ite_true]
    rfl
  have hr18 : program.run 2 s18 = program.run 1 s19 :=
    Program.run_succ_step (by rw [hrip18]; exact rip_ne_exit (by decide)) (stub_none _)
      (by rw [hrip18, rip_toNat (by decide)]; exact fetch_window (by decide)) hs18
  have hr19 : program.run 1 s19 = .ok (.returned s19) :=
    Program.run_succ_exit (by simp [s19, State.setRip, program])
  have hrun : program.run 20 s0 = .ok (.returned s19) := by
    rw [hr0, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, hr14,
      hr15, hr16, hr17, hr18, hr19]
  refine ⟨s19, hrun, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- eax = reduce32Spec hi
    simp only [s19, State.setRip, State.setReg, hreg18, ite_false, ite_true,
      show (0 : Nat) ≠ 4 by decide, BitVec.truncate_eq_setWidth, setWidth_32_setWidth_64]
    rfl
  · -- out[0] = hi
    have : s19.mem = m2 := hmem18_eq
    rw [this]; unfold m2 m1
    rw [readLE_writeLE_of_disjoint _ _ (by omega), readLE_writeLE_self]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := hi.isLt; omega)
  · -- out[1] = lo
    have : s19.mem = m2 := hmem18_eq
    rw [this]; unfold m2
    rw [readLE_writeLE_self]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := lo.isLt; omega)
  · -- rsp = SP + 8
    simp [s19, State.setRip, State.setReg]
  · -- Frame preservation outside [P, P + 8)
    intro a ha
    have : s19.mem = m2 := hmem18_eq
    rw [this]; unfold m2 m1
    rw [bytes_writeLE_outside _ (by omega), bytes_writeLE_outside _ (by omega)]
  · -- Callee-saved registers preserved
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [s19, State.setRip, State.setReg, hreg18, hreg17, hreg16, s15, s14,
        hreg13, hreg12, hreg11, hreg10, hreg9, hreg8, hreg7, hreg6, hreg5, hreg4, hreg3, hreg2, hreg1]

end MldsaX86
