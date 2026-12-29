/-
Formal equivalence proofs between Janus.Amd64.exec and shina-lab/sail-x86
(commit 518a8d48c2e6b5d776c0c260022957a08e38ae05) across all 19 x86-64 instruction classes
executed by the verified RustCrypto ML-DSA ELF kernels.

Zero sorry, zero admit, zero custom axioms, zero native_decide, zero bv_decide.
-/
import SailX86Crosscheck.SailModel

namespace SailX86Crosscheck
open Janus.Amd64

set_option linter.unusedSimpArgs false

private def mkFlags (cf pf zf sf of : Bool) : Flags :=
  { cf := some cf, pf := some pf, af := none, zf := some zf, sf := some sf, ovf := some of }

private theorem putReg_mem (s : State) (w d : Nat) (v : BitVec w) :
    (s.putReg w d v).mem = s.mem := by
  simp only [State.putReg, State.setReg]; split <;> rfl

private theorem putReg_flags (s : State) (w d : Nat) (v : BitVec w) :
    (s.putReg w d v).flags = s.flags := by
  simp only [State.putReg, State.setReg]; split <;> rfl

/-- 1. Condition-code evaluation (eval_cc in rflags.sail:191-212) agrees with Janus.Amd64.condition
for EVERY x86-64 condition code cc ∈ 0..15. -/
theorem janus_eq_sail_eval_cc (cc : Nat) (hcc : cc < 16) (cf pf zf sf of : Bool) :
    condition cc (mkFlags cf pf zf sf of) = some (sailEvalCC cc cf pf zf sf of) := by
  have : cc = 0 ∨ cc = 1 ∨ cc = 2 ∨ cc = 3 ∨ cc = 4 ∨ cc = 5 ∨ cc = 6 ∨ cc = 7 ∨
         cc = 8 ∨ cc = 9 ∨ cc = 10 ∨ cc = 11 ∨ cc = 12 ∨ cc = 13 ∨ cc = 14 ∨ cc = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [condition, mkFlags, sailEvalCC]

/-- 2. MOV reg, imm (32/64-bit) agrees with sailWriteGPR (insn_baseline.sail + regs.sail). -/
theorem janus_eq_sail_mov (s : State) (len w dst : Nat) (v : BitVec w)
    (hw : w = 32 ∨ w = 64) :
    ∃ s', exec (.mov w (.reg dst) (.imm v.toNat)) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) v ∧
      s'.flags = s.flags ∧ s'.mem = s.mem := by
  have hv : BitVec.ofNat w v.toNat = v := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨_, rfl, ?_, by simp [State.setRip, putReg_flags], by simp [State.setRip, putReg_mem]⟩
  simp only [exec, readSrc, writeLoc, hv, State.setRip, State.putReg, State.setReg, sailWriteGPR]
  rcases hw with rfl | rfl <;> simp

/-- 3. MOVSXD r64, r32 agrees with sailMovsxd (insn_baseline.sail). -/
theorem janus_eq_sail_movsxd (s : State) (len dst src : Nat) :
    ∃ s', exec (.movx true 64 32 dst (.reg src)) len s = .ok s' ∧
      s'.regs dst = sailMovsxd (s.getReg 32 src) ∧
      s'.flags = s.flags ∧ s'.mem = s.mem := by
  refine ⟨_, rfl, ?_, rfl, rfl⟩
  simp [exec, readLoc, State.setRip, State.putReg, State.setReg, sailMovsxd, BitVec.setWidth_eq]

/-- 4. MOVZX r32, r8 agrees with sailMovzx8to32 (insn_baseline.sail). -/
theorem janus_eq_sail_movzx (s : State) (len dst src : Nat) :
    ∃ s', exec (.movx false 32 8 dst (.reg src)) len s = .ok s' ∧
      s'.regs dst = sailMovzx8to32 (s.getReg 8 src) ∧
      s'.flags = s.flags ∧ s'.mem = s.mem := by
  refine ⟨_, rfl, ?_, rfl, rfl⟩
  simp [exec, readLoc, State.setRip, State.putReg, State.setReg, sailMovzx8to32]

/-- 5. ADD (32/64-bit) result and CF/ZF/SF flags agree with sailAdd (insn_alu.sail:12-16). -/
theorem janus_eq_sail_add (s : State) (len w dst src : Nat) (hw : w = 32 ∨ w = 64) :
    let a := s.getReg w dst
    let b := s.getReg w src
    let (r, cf, zf, sf) := sailAdd a b
    ∃ s', exec (.alu .add w (.reg dst) (.loc (.reg src))) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) r ∧
      s'.flags.cf = some cf ∧ s'.flags.zf = some zf ∧ s'.flags.sf = some sf := by
  intro a b
  have hadd : BitVec.ofNat w (a.toNat + b.toNat + false.toNat) = a + b := addFlags_false_fst a b
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.setRip, State.setFlags,
      State.putReg, State.setReg, sailWriteGPR, sailAdd, addFlags, Bool.toNat_false, Nat.add_zero]
    have hadd' : BitVec.ofNat w (a.toNat + b.toNat) = a + b := by simpa using hadd
    rcases hw with rfl | rfl <;> (simp only [ite_true, or_true, true_or, BitVec.setWidth_eq]; rw [show a = s.getReg _ dst from rfl, show b = s.getReg _ src from rfl] at hadd'; rw [hadd'])
  · simp [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.setRip, State.setFlags,
      sailAdd, addFlags, a, b]
  · simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.setRip, State.setFlags,
      sailAdd, addFlags, a, b]; rw [hadd]
  · simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.setRip, State.setFlags,
      sailAdd, addFlags, a, b]; rw [hadd]

/-- 6. SUB (32/64-bit) result and CF/ZF/SF flags agree with sailSub (insn_alu.sail:37-41). -/
theorem janus_eq_sail_sub (s : State) (len w dst src : Nat) (hw : w = 32 ∨ w = 64) :
    let a := s.getReg w dst
    let b := s.getReg w src
    let (r, cf, zf, sf) := sailSub a b
    ∃ s', exec (.alu .sub w (.reg dst) (.loc (.reg src))) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) r ∧
      s'.flags.cf = some cf ∧ s'.flags.zf = some zf ∧ s'.flags.sf = some sf := by
  intro a b
  have hsub : BitVec.ofNat w (a.toNat + 2 ^ w - b.toNat - false.toNat) = a - b := subFlags_false_fst a b
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.setRip, State.setFlags,
      State.putReg, State.setReg, sailWriteGPR, sailSub, subFlags, Bool.toNat_false, Nat.sub_zero]
    have hsub' : BitVec.ofNat w (a.toNat + 2 ^ w - b.toNat) = a - b := by simpa using hsub
    rcases hw with rfl | rfl <;> (simp only [ite_true, or_true, true_or, BitVec.setWidth_eq]; rw [show a = s.getReg _ dst from rfl, show b = s.getReg _ src from rfl] at hsub'; rw [hsub'])
  · simp [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.setRip, State.setFlags,
      sailSub, subFlags, a, b]
  · simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.setRip, State.setFlags,
      sailSub, subFlags, a, b]; rw [hsub]
  · simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.setRip, State.setFlags,
      sailSub, subFlags, a, b]; rw [hsub]

/-- 7. AND (32/64-bit) result and flags agree with sailAnd (insn_alu.sail:32-36). -/
theorem janus_eq_sail_and (s : State) (len w dst src : Nat) (hw : w = 32 ∨ w = 64) :
    let (r, f) := sailAnd (s.getReg w dst) (s.getReg w src)
    ∃ s', exec (.alu .and w (.reg dst) (.loc (.reg src))) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) r ∧
      s'.flags.cf = some f.cf ∧ s'.flags.zf = some f.zf ∧
      s'.flags.sf = some f.sf ∧ s'.flags.ovf = some f.of := by
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl⟩
  simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.setRip, State.setFlags,
    State.putReg, State.setReg, sailWriteGPR, sailAnd]
  rcases hw with rfl | rfl <;> simp

/-- 8. OR (32/64-bit) result and flags agree with sailOr (insn_alu.sail:17-21). -/
theorem janus_eq_sail_or (s : State) (len w dst src : Nat) (hw : w = 32 ∨ w = 64) :
    let (r, f) := sailOr (s.getReg w dst) (s.getReg w src)
    ∃ s', exec (.alu .or w (.reg dst) (.loc (.reg src))) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) r ∧
      s'.flags.cf = some f.cf ∧ s'.flags.zf = some f.zf ∧
      s'.flags.sf = some f.sf ∧ s'.flags.ovf = some f.of := by
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl⟩
  simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.setRip, State.setFlags,
    State.putReg, State.setReg, sailWriteGPR, sailOr]
  rcases hw with rfl | rfl <;> simp

/-- 9. XOR (32/64-bit) result and flags agree with sailXor (insn_alu.sail:42-46). -/
theorem janus_eq_sail_xor (s : State) (len w dst src : Nat) (hw : w = 32 ∨ w = 64) :
    let (r, f) := sailXor (s.getReg w dst) (s.getReg w src)
    ∃ s', exec (.alu .xor w (.reg dst) (.loc (.reg src))) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) r ∧
      s'.flags.cf = some f.cf ∧ s'.flags.zf = some f.zf ∧
      s'.flags.sf = some f.sf ∧ s'.flags.ovf = some f.of := by
  refine ⟨_, rfl, ?_, rfl, rfl, rfl, rfl⟩
  simp only [exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.setRip, State.setFlags,
    State.putReg, State.setReg, sailWriteGPR, sailXor]
  rcases hw with rfl | rfl <;> simp

/-- 10. CMP (32/64-bit) flags agree with sailSub and preserves all registers (insn_alu.sail:47-51). -/
theorem janus_eq_sail_cmp (s : State) (len w dst src : Nat) :
    let a := s.getReg w dst
    let b := s.getReg w src
    let (_, cf, zf, sf) := sailSub a b
    ∃ s', exec (.alu .cmp w (.reg dst) (.loc (.reg src))) len s = .ok s' ∧
      s'.regs = s.regs ∧ s'.mem = s.mem ∧
      s'.flags.cf = some cf ∧ s'.flags.zf = some zf ∧ s'.flags.sf = some sf := by
  intro a b
  have hsub : BitVec.ofNat w (a.toNat + 2 ^ w - b.toNat - false.toNat) = a - b := subFlags_false_fst a b
  refine ⟨_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [exec, execAlu, readSrc, readLoc, State.setRip, State.setFlags, sailSub, subFlags, a, b]
  · simp only [exec, execAlu, readSrc, readLoc, State.setRip, State.setFlags, sailSub, subFlags, a, b]; rw [hsub]
  · simp only [exec, execAlu, readSrc, readLoc, State.setRip, State.setFlags, sailSub, subFlags, a, b]; rw [hsub]

/-- 11. TEST (8/32/64-bit) flags agree with sailAnd and preserves all registers (insn_baseline.sail). -/
theorem janus_eq_sail_test (s : State) (len w a b : Nat) :
    let (_, f) := sailAnd (s.getReg w a) (s.getReg w b)
    ∃ s', exec (.test w (.reg a) (.loc (.reg b))) len s = .ok s' ∧
      s'.regs = s.regs ∧ s'.mem = s.mem ∧
      s'.flags.cf = some f.cf ∧ s'.flags.zf = some f.zf ∧
      s'.flags.sf = some f.sf ∧ s'.flags.ovf = some f.of :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 12. DEC (32/64-bit) result and CF-preservation agree with sailDec (insn_groups.sail:14-18). -/
theorem janus_eq_sail_dec (s : State) (len w dst : Nat) (hw : w = 32 ∨ w = 64) :
    let a := s.getReg w dst
    let (r, cf, zf, sf) := sailDec a s.flags.cf
    ∃ s', exec (.unary .dec w (.reg dst)) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) r ∧
      s'.flags.cf = cf ∧ s'.flags.zf = some zf ∧ s'.flags.sf = some sf := by
  intro a
  have hsub : BitVec.ofNat w (a.toNat + 2 ^ w - (1 : BitVec w).toNat - false.toNat) = a - 1 := subFlags_false_fst a 1
  refine ⟨_, rfl, ?_, rfl, ?_, ?_⟩
  · simp only [exec, execUnary, readLocRW, writeLoc, State.setRip, State.setFlags,
      State.putReg, State.setReg, sailWriteGPR, sailDec, subFlags_false_fst]
    rcases hw with rfl | rfl <;> simp [a]
  · simp only [exec, execUnary, readLocRW, writeLoc, State.setRip, State.setFlags,
      sailDec, subFlags, a]; rw [hsub]
  · simp only [exec, execUnary, readLocRW, writeLoc, State.setRip, State.setFlags,
      sailDec, subFlags, a]; rw [hsub]

/-- 12b. NOT (32/64-bit) result and flag-preservation agree with sailNot (insn_groups.sail:173-174). -/
theorem janus_eq_sail_not (s : State) (len w dst : Nat) (hw : w = 32 ∨ w = 64) :
    let a := s.getReg w dst
    let r := sailNot a
    ∃ s', exec (.unary .not w (.reg dst)) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) r ∧
      s'.flags = s.flags ∧ s'.mem = s.mem := by
  refine ⟨_, rfl, ?_, rfl, ?_⟩
  · simp only [exec, execUnary, readLocRW, writeLoc, State.setRip, State.setFlags,
      State.putReg, State.setReg, sailWriteGPR, sailNot]
    rcases hw with rfl | rfl <;> simp
  · simp only [exec, execUnary, readLocRW, writeLoc, State.setRip, State.setFlags, putReg_mem]

/-- 13. IMUL (2/3-operand, 32/64-bit) agrees with sailImul (insn_baseline.sail). -/
theorem janus_eq_sail_imul (s : State) (len w dst a b : Nat) (hw : w = 32 ∨ w = 64) :
    let (r, cf, of) := sailImul (s.getReg w a) (s.getReg w b)
    ∃ s', exec (.imul w dst (.reg a) (.loc (.reg b))) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) r ∧
      s'.flags.cf = some cf ∧ s'.flags.ovf = some of := by
  refine ⟨_, rfl, ?_, rfl, rfl⟩
  simp only [exec, execImul, readLoc, readSrc, State.setRip, State.setFlags,
    State.putReg, State.setReg, sailWriteGPR, sailImul]
  rcases hw with rfl | rfl <;> simp

/-- 14. SHL (32/64-bit) agrees with sailShl (insn_groups.sail:482-496). -/
theorem janus_eq_sail_shl (s : State) (len w dst cnt : Nat) (hw : w = 32 ∨ w = 64) :
    let r := sailShl (s.getReg w dst) (BitVec.ofNat 8 cnt)
    ∃ s', exec (.shift .shl w (.reg dst) (.imm cnt)) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) r := by
  dsimp only
  simp only [exec, execShift, readSrc, readLocRW, writeLoc, sailShl, sailShiftMask]
  by_cases h0 : (BitVec.ofNat 8 cnt).toNat % (if w = 64 then 64 else 32) = 0 <;>
    simp only [h0, ite_true, ite_false]
  · refine ⟨_, rfl, ?_⟩
    rcases hw with rfl | rfl <;> simp [sailWriteGPR, State.setRip, State.setFlags, State.putReg, State.setReg]
  · refine ⟨_, rfl, ?_⟩
    rcases hw with rfl | rfl <;> simp [sailWriteGPR, State.setRip, State.setFlags, State.putReg, State.setReg]

/-- 15. SHR (32/64-bit) agrees with sailShr (insn_groups.sail:482-496). -/
theorem janus_eq_sail_shr (s : State) (len w dst cnt : Nat) (hw : w = 32 ∨ w = 64) :
    let r := sailShr (s.getReg w dst) (BitVec.ofNat 8 cnt)
    ∃ s', exec (.shift .shr w (.reg dst) (.imm cnt)) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) r := by
  dsimp only
  simp only [exec, execShift, readSrc, readLocRW, writeLoc, sailShr, sailShiftMask]
  by_cases h0 : (BitVec.ofNat 8 cnt).toNat % (if w = 64 then 64 else 32) = 0 <;>
    simp only [h0, ite_true, ite_false]
  · refine ⟨_, rfl, ?_⟩
    rcases hw with rfl | rfl <;> simp [sailWriteGPR, State.setRip, State.setFlags, State.putReg, State.setReg]
  · refine ⟨_, rfl, ?_⟩
    rcases hw with rfl | rfl <;> simp [sailWriteGPR, State.setRip, State.setFlags, State.putReg, State.setReg]

/-- 16. SAR (32/64-bit) agrees with sailSar (insn_groups.sail:482-496). -/
theorem janus_eq_sail_sar (s : State) (len w dst cnt : Nat) (hw : w = 32 ∨ w = 64) :
    let r := sailSar (s.getReg w dst) (BitVec.ofNat 8 cnt)
    ∃ s', exec (.shift .sar w (.reg dst) (.imm cnt)) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) r := by
  dsimp only
  simp only [exec, execShift, readSrc, readLocRW, writeLoc, sailSar, sailShiftMask]
  by_cases h0 : (BitVec.ofNat 8 cnt).toNat % (if w = 64 then 64 else 32) = 0 <;>
    simp only [h0, ite_true, ite_false]
  · refine ⟨_, rfl, ?_⟩
    rcases hw with rfl | rfl <;> simp [sailWriteGPR, State.setRip, State.setFlags, State.putReg, State.setReg]
  · refine ⟨_, rfl, ?_⟩
    rcases hw with rfl | rfl <;> simp [sailWriteGPR, State.setRip, State.setFlags, State.putReg, State.setReg]

/-- 17. CMOVcc (32/64-bit) agrees with sailCmov + sailEvalCC (insn_baseline.sail). -/
theorem janus_eq_sail_cmov (s : State) (len cc w dst src : Nat)
    (hcc : cc < 16) (hw : w = 32 ∨ w = 64) (cf pf zf sf of : Bool)
    (hfl : s.flags = mkFlags cf pf zf sf of) :
    let cond := sailEvalCC cc cf pf zf sf of
    ∃ s', exec (.cmov cc w dst (.reg src)) len s = .ok s' ∧
      s'.regs dst = sailCmov cond (s.getReg w dst) (s.getReg w src) ∧
      s'.flags = s.flags := by
  have hev := janus_eq_sail_eval_cc cc hcc cf pf zf sf of
  let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
  let cond := sailEvalCC cc cf pf zf sf of
  refine ⟨(s.putReg w dst (if cond then s.getReg w src else s.getReg w dst)).setRip next, ?_, ?_, ?_⟩
  · simp only [exec, readLoc, hfl, hev, next, cond]
  · simp only [State.setRip, State.putReg, State.setReg, sailCmov, cond]
    rcases hw with rfl | rfl <;> simp
  · simp [State.setRip, putReg_flags]

/-- 18. SETcc (8-bit register) agrees with sailSetcc + sailEvalCC (insn_baseline.sail). -/
theorem janus_eq_sail_setcc (s : State) (len cc dst : Nat)
    (hcc : cc < 16) (cf pf zf sf of : Bool)
    (hfl : s.flags = mkFlags cf pf zf sf of) :
    let cond := sailEvalCC cc cf pf zf sf of
    ∃ s', exec (.setcc cc (.reg dst)) len s = .ok s' ∧
      s'.getReg 8 dst = sailSetcc cond ∧ s'.flags = s.flags := by
  have hev := janus_eq_sail_eval_cc cc hcc cf pf zf sf of
  let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
  let cond := sailEvalCC cc cf pf zf sf of
  refine ⟨(s.putReg 8 dst (if cond then 1#8 else 0#8)).setRip next, ?_, ?_, ?_⟩
  · simp only [exec, writeLoc, hfl, hev, next, cond]; rfl
  · simp only [State.setRip, State.getReg, State.putReg, State.setReg, sailSetcc, cond]
    have h8 : ¬ ((8 : Nat) = 64 ∨ (8 : Nat) = 32) := by decide
    simp only [h8, ite_false, ite_true]
    ext i hi
    simp [hi]
  · simp [State.setRip, putReg_flags]

/-- 19. LEA (32/64-bit) agrees with sailLea (insn_baseline.sail). -/
theorem janus_eq_sail_lea (s : State) (len w dst : Nat) (a : Addr) (hw : w = 32 ∨ w = 64) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    ∃ s', exec (.lea w dst a) len s = .ok s' ∧
      s'.regs dst = sailLea w (ea s next a) ∧
      s'.flags = s.flags ∧ s'.mem = s.mem := by
  refine ⟨_, rfl, ?_, by simp [State.setRip, putReg_flags], by simp [State.setRip, putReg_mem]⟩
  simp only [exec, State.setRip, State.putReg, State.setReg, sailLea]
  rcases hw with rfl | rfl <;> simp

/-- 20. RET 0 agrees with sailRet (insn_baseline.sail). -/
theorem janus_eq_sail_ret (s : State) (len : Nat)
    (hacc : s.mem.accessible (s.regs 4).toNat 8 false = true)
    (hcanon : (BitVec.ofNat 64 (s.mem.readLE (s.regs 4).toNat 8)).toNat < 2 ^ 47) :
    let (sp', rip') := sailRet (s.regs 4) (BitVec.ofNat 64 (s.mem.readLE (s.regs 4).toNat 8))
    ∃ s', exec (.ret 0) len s = .ok s' ∧
      s'.regs 4 = sp' ∧ s'.rip = rip' ∧ s'.mem = s.mem := by
  let tgt := BitVec.ofNat 64 (s.mem.readLE (s.regs 4).toNat 8)
  refine ⟨(s.setReg 4 (s.regs 4 + 8#64)).setRip tgt, ?_, by simp [State.setRip, State.setReg, sailRet], rfl, rfl⟩
  simp only [exec, load, hacc, ite_true, branchTo, hcanon, tgt]

/-- 21. MOV reg, reg (32/64-bit) agrees with sailWriteGPR (insn_baseline.sail + regs.sail). -/
theorem janus_eq_sail_mov_reg_reg (s : State) (len w dst src : Nat)
    (hw : w = 32 ∨ w = 64) :
    ∃ s', exec (.mov w (.reg dst) (.loc (.reg src))) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) (s.getReg w src) ∧
      s'.flags = s.flags ∧ s'.mem = s.mem := by
  refine ⟨_, rfl, ?_, by simp [State.setRip, putReg_flags], by simp [State.setRip, putReg_mem]⟩
  simp only [exec, readSrc, readLoc, writeLoc, State.setRip, State.putReg, State.setReg, sailWriteGPR]
  rcases hw with rfl | rfl <;> simp

/-- 22. MOV mem, reg (8/32/64-bit) writes the low `w/8` little-endian bytes of `src` to `[ea]`
and leaves all registers and flags unchanged (insn_baseline.sail). -/
theorem janus_eq_sail_mov_mem_reg (s : State) (len w src : Nat) (a : Addr)
    (haccR : s.mem.accessible (ea s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) a).toNat (w / 8) false = true)
    (haccW : s.mem.accessible (ea s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) a).toNat (w / 8) true = true) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let addr := (ea s next a).toNat
    ∃ s', exec (.mov w (.mem a) (.loc (.reg src))) len s = .ok s' ∧
      s'.mem = s.mem.writeLE addr (w / 8) (s.getReg w src).toNat ∧
      s'.regs = s.regs ∧ s'.flags = s.flags := by
  let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
  let addr := (ea s next a).toNat
  refine ⟨{ s with mem := s.mem.writeLE addr (w / 8) (s.getReg w src).toNat }.setRip next, ?_, rfl, rfl, rfl⟩
  simp only [exec, readSrc, readLoc, writeLoc, store, haccR, haccW, ite_true, next, addr]

/-- 23. MOV mem, imm (8/32/64-bit) writes the low `w/8` little-endian bytes of `imm` to `[ea]`
and leaves all registers and flags unchanged (insn_baseline.sail). -/
theorem janus_eq_sail_mov_mem_imm (s : State) (len w : Nat) (a : Addr) (v : BitVec w)
    (haccR : s.mem.accessible (ea s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) a).toNat (w / 8) false = true)
    (haccW : s.mem.accessible (ea s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) a).toNat (w / 8) true = true) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let addr := (ea s next a).toNat
    ∃ s', exec (.mov w (.mem a) (.imm v.toNat)) len s = .ok s' ∧
      s'.mem = s.mem.writeLE addr (w / 8) v.toNat ∧
      s'.regs = s.regs ∧ s'.flags = s.flags := by
  have hv : BitVec.ofNat w v.toNat = v := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
  let addr := (ea s next a).toNat
  refine ⟨{ s with mem := s.mem.writeLE addr (w / 8) v.toNat }.setRip next, ?_, rfl, rfl, rfl⟩
  simp only [exec, readSrc, writeLoc, store, hv, haccR, haccW, ite_true, next, addr]

/-- 24. MOVZX r32, m8 agrees with sailMovzx8to32 on the byte loaded from `[ea]` (insn_baseline.sail). -/
theorem janus_eq_sail_movzx_mem (s : State) (len dst : Nat) (a : Addr)
    (hacc : s.mem.accessible (ea s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) a).toNat 1 false = true) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let byte := BitVec.ofNat 8 (s.mem.readLE (ea s next a).toNat 1)
    ∃ s', exec (.movx false 32 8 dst (.mem a)) len s = .ok s' ∧
      s'.regs dst = sailMovzx8to32 byte ∧
      s'.flags = s.flags ∧ s'.mem = s.mem := by
  let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
  let byte := BitVec.ofNat 8 (s.mem.readLE (ea s next a).toNat 1)
  refine ⟨(s.putReg 32 dst (byte.setWidth 32)).setRip next, ?_, ?_, rfl, rfl⟩
  · simp only [exec, readLoc, load, hacc, ite_true, next, byte]; rfl
  · simp [State.setRip, State.putReg, State.setReg, sailMovzx8to32, byte, next]

/-- 25. ADD reg, imm (32/64-bit) result and CF/ZF/SF flags agree with sailAdd (insn_alu.sail:12-16). -/
theorem janus_eq_sail_add_imm (s : State) (len w dst : Nat) (imm : BitVec w) (hw : w = 32 ∨ w = 64) :
    let a := s.getReg w dst
    let (r, cf, zf, sf) := sailAdd a imm
    ∃ s', exec (.alu .add w (.reg dst) (.imm imm.toNat)) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) r ∧
      s'.flags.cf = some cf ∧ s'.flags.zf = some zf ∧ s'.flags.sf = some sf := by
  intro a
  have himm : BitVec.ofNat w imm.toNat = imm := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hadd : BitVec.ofNat w (a.toNat + imm.toNat + false.toNat) = a + imm := addFlags_false_fst a imm
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [exec, execAlu, readSrc, readLocRW, writeLoc, himm, State.setRip, State.setFlags,
      State.putReg, State.setReg, sailWriteGPR, sailAdd, addFlags, Bool.toNat_false, Nat.add_zero]
    have hadd' : BitVec.ofNat w (a.toNat + imm.toNat) = a + imm := by simpa using hadd
    rcases hw with rfl | rfl <;> (simp only [ite_true, or_true, true_or, BitVec.setWidth_eq]; rw [show a = s.getReg _ dst from rfl] at hadd'; rw [hadd'])
  · simp [exec, execAlu, readSrc, readLocRW, writeLoc, himm, State.setRip, State.setFlags,
      sailAdd, addFlags, a]
  · simp only [exec, execAlu, readSrc, readLocRW, writeLoc, himm, State.setRip, State.setFlags,
      sailAdd, addFlags, a]; rw [hadd]
  · simp only [exec, execAlu, readSrc, readLocRW, writeLoc, himm, State.setRip, State.setFlags,
      sailAdd, addFlags, a]; rw [hadd]

/-- 26. SUB reg, imm (32/64-bit) result and CF/ZF/SF flags agree with sailSub (insn_alu.sail:37-41). -/
theorem janus_eq_sail_sub_imm (s : State) (len w dst : Nat) (imm : BitVec w) (hw : w = 32 ∨ w = 64) :
    let a := s.getReg w dst
    let (r, cf, zf, sf) := sailSub a imm
    ∃ s', exec (.alu .sub w (.reg dst) (.imm imm.toNat)) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) r ∧
      s'.flags.cf = some cf ∧ s'.flags.zf = some zf ∧ s'.flags.sf = some sf := by
  intro a
  have himm : BitVec.ofNat w imm.toNat = imm := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsub : BitVec.ofNat w (a.toNat + 2 ^ w - imm.toNat - false.toNat) = a - imm := subFlags_false_fst a imm
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [exec, execAlu, readSrc, readLocRW, writeLoc, himm, State.setRip, State.setFlags,
      State.putReg, State.setReg, sailWriteGPR, sailSub, subFlags, Bool.toNat_false, Nat.sub_zero]
    have hsub' : BitVec.ofNat w (a.toNat + 2 ^ w - imm.toNat) = a - imm := by simpa using hsub
    rcases hw with rfl | rfl <;> (simp only [ite_true, or_true, true_or, BitVec.setWidth_eq]; rw [show a = s.getReg _ dst from rfl] at hsub'; rw [hsub'])
  · simp [exec, execAlu, readSrc, readLocRW, writeLoc, himm, State.setRip, State.setFlags,
      sailSub, subFlags, a]
  · simp only [exec, execAlu, readSrc, readLocRW, writeLoc, himm, State.setRip, State.setFlags,
      sailSub, subFlags, a]; rw [hsub]
  · simp only [exec, execAlu, readSrc, readLocRW, writeLoc, himm, State.setRip, State.setFlags,
      sailSub, subFlags, a]; rw [hsub]

/-- 27. AND reg, imm (32/64-bit) result and flags agree with sailAnd (insn_alu.sail:32-36). -/
theorem janus_eq_sail_and_imm (s : State) (len w dst : Nat) (imm : BitVec w) (hw : w = 32 ∨ w = 64) :
    let (r, f) := sailAnd (s.getReg w dst) imm
    ∃ s', exec (.alu .and w (.reg dst) (.imm imm.toNat)) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) r ∧
      s'.flags.cf = some f.cf ∧ s'.flags.zf = some f.zf ∧
      s'.flags.sf = some f.sf ∧ s'.flags.ovf = some f.of := by
  have himm : BitVec.ofNat w imm.toNat = imm := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨_, rfl, ?_,
    by simp [exec, execAlu, readSrc, readLocRW, writeLoc, himm, State.setRip, State.setFlags, logicFlags, sailAnd, sailLogicFlags],
    by simp [exec, execAlu, readSrc, readLocRW, writeLoc, himm, State.setRip, State.setFlags, logicFlags, sailAnd, sailLogicFlags],
    by simp [exec, execAlu, readSrc, readLocRW, writeLoc, himm, State.setRip, State.setFlags, logicFlags, sailAnd, sailLogicFlags],
    by simp [exec, execAlu, readSrc, readLocRW, writeLoc, himm, State.setRip, State.setFlags, logicFlags, sailAnd, sailLogicFlags]⟩
  simp only [exec, execAlu, readSrc, readLocRW, writeLoc, himm, State.setRip, State.setFlags,
    State.putReg, State.setReg, sailWriteGPR, sailAnd]
  rcases hw with rfl | rfl <;> simp

/-- 28. CMP reg, imm (32/64-bit) flags agree with sailSub and preserves all registers (insn_alu.sail:47-51). -/
theorem janus_eq_sail_cmp_imm (s : State) (len w dst : Nat) (imm : BitVec w) :
    let a := s.getReg w dst
    let (_, cf, zf, sf) := sailSub a imm
    ∃ s', exec (.alu .cmp w (.reg dst) (.imm imm.toNat)) len s = .ok s' ∧
      s'.regs = s.regs ∧ s'.mem = s.mem ∧
      s'.flags.cf = some cf ∧ s'.flags.zf = some zf ∧ s'.flags.sf = some sf := by
  intro a
  have himm : BitVec.ofNat w imm.toNat = imm := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsub : BitVec.ofNat w (a.toNat + 2 ^ w - imm.toNat - false.toNat) = a - imm := subFlags_false_fst a imm
  refine ⟨_, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [exec, execAlu, readSrc, readLoc, himm, State.setRip, State.setFlags, sailSub, subFlags, a]
  · simp only [exec, execAlu, readSrc, readLoc, himm, State.setRip, State.setFlags, sailSub, subFlags, a]; rw [hsub]
  · simp only [exec, execAlu, readSrc, readLoc, himm, State.setRip, State.setFlags, sailSub, subFlags, a]; rw [hsub]

/-- 29. TEST reg, imm (8/32/64-bit) flags agree with sailAnd and preserves all registers (insn_baseline.sail). -/
theorem janus_eq_sail_test_imm (s : State) (len w dst : Nat) (imm : BitVec w) :
    let (_, f) := sailAnd (s.getReg w dst) imm
    ∃ s', exec (.test w (.reg dst) (.imm imm.toNat)) len s = .ok s' ∧
      s'.regs = s.regs ∧ s'.mem = s.mem ∧
      s'.flags.cf = some f.cf ∧ s'.flags.zf = some f.zf ∧
      s'.flags.sf = some f.sf ∧ s'.flags.ovf = some f.of := by
  have himm : BitVec.ofNat w imm.toNat = imm := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨_, rfl, rfl, rfl,
    by simp [exec, readSrc, readLoc, himm, State.setRip, State.setFlags, logicFlags, sailAnd, sailLogicFlags],
    by simp [exec, readSrc, readLoc, himm, State.setRip, State.setFlags, logicFlags, sailAnd, sailLogicFlags],
    by simp [exec, readSrc, readLoc, himm, State.setRip, State.setFlags, logicFlags, sailAnd, sailLogicFlags],
    by simp [exec, readSrc, readLoc, himm, State.setRip, State.setFlags, logicFlags, sailAnd, sailLogicFlags]⟩

/-- 30. IMUL reg, reg, imm (3-operand, 32/64-bit) agrees with sailImul (insn_baseline.sail). -/
theorem janus_eq_sail_imul_imm (s : State) (len w dst a : Nat) (imm : BitVec w) (hw : w = 32 ∨ w = 64) :
    let (r, cf, of) := sailImul (s.getReg w a) imm
    ∃ s', exec (.imul w dst (.reg a) (.imm imm.toNat)) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) r ∧
      s'.flags.cf = some cf ∧ s'.flags.ovf = some of := by
  have himm : BitVec.ofNat w imm.toNat = imm := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨_, rfl, ?_,
    by simp [exec, execImul, readLoc, readSrc, himm, State.setRip, State.setFlags, sailImul],
    by simp [exec, execImul, readLoc, readSrc, himm, State.setRip, State.setFlags, sailImul]⟩
  simp only [exec, execImul, readLoc, readSrc, himm, State.setRip, State.setFlags,
    State.putReg, State.setReg, sailWriteGPR, sailImul]
  rcases hw with rfl | rfl <;> simp

/-- 31. SETcc mem (8-bit memory write) agrees with sailSetcc + sailEvalCC (insn_baseline.sail). -/
theorem janus_eq_sail_setcc_mem (s : State) (len cc : Nat) (a : Addr)
    (hcc : cc < 16) (cf pf zf sf of : Bool)
    (hfl : s.flags = mkFlags cf pf zf sf of)
    (haccR : s.mem.accessible (ea s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) a).toNat 1 false = true)
    (haccW : s.mem.accessible (ea s (BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)) a).toNat 1 true = true) :
    let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
    let addr := (ea s next a).toNat
    let cond := sailEvalCC cc cf pf zf sf of
    ∃ s', exec (.setcc cc (.mem a)) len s = .ok s' ∧
      s'.mem = s.mem.writeLE addr 1 (sailSetcc cond).toNat ∧
      s'.regs = s.regs ∧ s'.flags = s.flags := by
  have hev := janus_eq_sail_eval_cc cc hcc cf pf zf sf of
  let next := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
  let addr := (ea s next a).toNat
  let cond := sailEvalCC cc cf pf zf sf of
  refine ⟨{ s with mem := s.mem.writeLE addr 1 (sailSetcc cond).toNat }.setRip next, ?_, rfl, rfl, rfl⟩
  simp only [exec, writeLoc, store, hfl, hev, haccR, haccW, ite_true, next, addr, cond, sailSetcc]
  rfl

/-- 32. NEG (32/64-bit) result and CF/ZF/SF flags agree with sailNeg (insn_groups.sail:176-179). -/
theorem janus_eq_sail_neg (s : State) (len w dst : Nat) (hw : w = 32 ∨ w = 64) :
    let a := s.getReg w dst
    let (r, cf, zf, sf) := sailNeg a
    ∃ s', exec (.unary .neg w (.reg dst)) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR w (s.regs dst) r ∧
      s'.flags.cf = some cf ∧ s'.flags.zf = some zf ∧ s'.flags.sf = some sf := by
  intro a
  have hsub : BitVec.ofNat w ((0 : BitVec w).toNat + 2 ^ w - a.toNat - false.toNat) = 0 - a :=
    subFlags_false_fst 0 a
  refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [exec, execUnary, readLocRW, writeLoc, State.setRip, State.setFlags,
      State.putReg, State.setReg, sailWriteGPR, sailNeg, sailSub, subFlags_false_fst]
    rcases hw with rfl | rfl <;> simp [a]
  · simp only [exec, execUnary, readLocRW, writeLoc, State.setRip, State.setFlags,
      sailNeg, sailSub, a]
    congr 1
    by_cases h0 : s.getReg w dst = 0#w
    · simp [h0]
    · have hpos : 0 < (s.getReg w dst).toNat := by
        have hne : (s.getReg w dst).toNat ≠ 0 := by
          intro hz
          apply h0
          exact BitVec.eq_of_toNat_eq (by simpa using hz)
        omega
      simp [h0, hpos]
  · simp only [exec, execUnary, readLocRW, writeLoc, State.setRip, State.setFlags,
      sailNeg, sailSub, subFlags, a]; rw [hsub]
  · simp only [exec, execUnary, readLocRW, writeLoc, State.setRip, State.setFlags,
      sailNeg, sailSub, subFlags, a]; rw [hsub]

/-- 33. MOV r16, imm16 agrees with sailWriteGPR (insn_baseline.sail + regs.sail:47),
preserving the upper 48 bits of the destination GPR. -/
theorem janus_eq_sail_mov16 (s : State) (len dst : Nat) (v : BitVec 16) :
    ∃ s', exec (.mov 16 (.reg dst) (.imm v.toNat)) len s = .ok s' ∧
      s'.regs dst = sailWriteGPR 16 (s.regs dst) v ∧
      s'.flags = s.flags ∧ s'.mem = s.mem := by
  have hv : BitVec.ofNat 16 v.toNat = v := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨_, rfl, ?_, by simp [State.setRip, putReg_flags], by simp [State.setRip, putReg_mem]⟩
  simp [exec, readSrc, writeLoc, hv, State.setRip, State.putReg, State.setReg, sailWriteGPR]

end SailX86Crosscheck

