/-
Soundness of the symbolic straight-line evaluator (`runSym`) against Janus `Amd64`
traced execution (`CtTrace.StepsTrace`).
-/
import Janus.Arm64.MemoryLemmas
import SlhDsaRustCrypto.Machine

namespace SlhDsaRustCrypto
open Janus.Amd64
open Janus.Arm64.Memory
open SlhDsaRustCrypto.CtTrace

set_option linter.unusedSimpArgs false

/-! ## Memory & arithmetic helpers -/

theorem Setup.bounds {F A B : Nat} {m : Memory} (h : Setup F A B m) :
    F + 24 ≤ 2 ^ 48 ∧ A + 64 ≤ 2 ^ 48 ∧ B + 64 ≤ 2 ^ 48 :=
  ⟨accessible_bound _ h.fr, accessible_bound _ h.ka, accessible_bound _ h.kb⟩

theorem readLE_congr_outside {m m0 : Memory} {F a n : Nat}
    (hout : ∀ x, ¬ inF F x → m.bytes x = m0.bytes x)
    (hdisj : F + 16 ≤ a ∨ a + n ≤ F) :
    m.readLE a n = m0.readLE a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Janus.Arm64.Memory.readLE]
    have h0 : m.bytes a = m0.bytes a := hout a (by unfold inF; omega)
    have hrest : m.readLE (a + 1) n = m0.readLE (a + 1) n := ih (by omega)
    rw [h0, hrest]

theorem code_len_eq : code.length = codeLen := by decide +kernel

theorem fetch_window {off : Nat} (h : off < codeLen) :
    program.fetch (base + off) = some (window off) := by
  unfold program Program.fetch Program.fetchIn window
  rw [code_len_eq]
  rw [ite_eq_left (by omega : base ≤ base + off ∧ base + off < base + codeLen)]
  simp [Nat.add_sub_cancel_left]

theorem fetch_withExit {ret off : Nat} (h : off < codeLen) :
    (program.withExit ret).fetch (base + off) = some (window off) :=
  fetch_window h

theorem rip_ne_exit {ret off : Nat} (hret : OutCode ret) (hoff : off < codeLen) :
    (BitVec.ofNat 64 (base + off)).toNat ≠ (program.withExit ret).exitAddr := by
  have hbase : base + codeLen < 2 ^ 64 := by decide
  simp only [Program.withExit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base + off < 2 ^ 64)]
  rcases hret with h | h <;> omega

theorem stubAt_none (ret pc : Nat) : (program.withExit ret).stubAt pc = none := rfl

theorem ea_base_disp (s : State) (next : W64) (r d : Nat) :
    (ea s next ⟨some r, none, 0, d, false, false⟩).toNat = ((s.regs r).toNat + d) % 2 ^ 64 := by
  simp [ea, eaOff]

theorem ea_stack_minus1 {F : Nat} (hF : F + 24 ≤ 2 ^ 48) {s : State} (next : W64)
    (hrsp : s.regs 4 = BitVec.ofNat 64 (F + 8)) :
    (ea s next ⟨some 4, none, 0, 2 ^ 64 - 1, false, false⟩).toNat = F + 7 := by
  rw [ea_base_disp, hrsp, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : F + 8 < 2 ^ 64)]
  omega

theorem ea_stack_minus1_bv {F : Nat} (hF : F + 24 ≤ 2 ^ 48) {s : State} (next : W64)
    (hrsp : s.regs 4 = BitVec.ofNat 64 (F + 8)) :
    ea s next ⟨some 4, none, 0, 2 ^ 64 - 1, false, false⟩ = BitVec.ofNat 64 (F + 7) := by
  apply BitVec.eq_of_toNat_eq
  rw [ea_stack_minus1 hF next hrsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : F + 7 < 2 ^ 64)]

theorem ea_key {K : Nat} (hK : K + 64 ≤ 2 ^ 48) {s : State} (next : W64) {r idx : Nat}
    (hr : s.regs r = BitVec.ofNat 64 K) (hidx : idx < 8) :
    (ea s next ⟨some r, none, 0, 8 * idx, false, false⟩).toNat = K + 8 * idx := by
  rw [ea_base_disp, hr, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : K < 2 ^ 64)]
  exact Nat.mod_eq_of_lt (by omega)

theorem okR_of_okRB {r : Nat} (h : okRB r = true) : okR r := by
  unfold okRB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  exact h

theorem okR_3 : okR 3 := ⟨by omega, by omega⟩
theorem okR_6 : okR 6 := ⟨by omega, by omega⟩
theorem okR_7 : okR 7 := ⟨by omega, by omega⟩

theorem putReg_64 (s : State) (r : Nat) (v : W64) : s.putReg 64 r v = s.setReg r v := by
  simp [State.putReg]

theorem putReg_32 (s : State) (r : Nat) (v : BitVec 32) :
    s.putReg 32 r v = s.setReg r (v.setWidth 64) := by
  simp [State.putReg]

theorem putReg_16 (s : State) (r : Nat) (v : BitVec 16) :
    s.putReg 16 r v = s.setReg r ((s.regs r &&& ~~~(BitVec.allOnes 16).setWidth 64) ||| v.setWidth 64) := by
  simp [State.putReg]

theorem Rep.setReg_upd {c : Ctx} {st : Sym} {s : State} (h : Rep c st s) {r : Nat} (hr : okR r)
    (e : E) :
    Rep c { st with R := upd st.R r e } (s.setReg r (e.eval c)) := by
  refine ⟨fun r' hr' => ?_, ?_, h.spValid, h.zf, h.saved, h.redVal, h.out, h.regions⟩
  · simp only [State.setReg, upd]
    split
    · rfl
    · exact h.reg r' hr'
  · simp only [State.setReg, ite_eq_right (show (4 : Nat) ≠ r from hr.2.symm)]
    exact h.rsp

theorem Rep.setRip {c : Ctx} {st : Sym} {s : State} (h : Rep c st s) (v : W64) :
    Rep c st (s.setRip v) :=
  ⟨h.reg, h.rsp, h.spValid, h.zf, h.saved, h.redVal, h.out, h.regions⟩

theorem Rep.setFlags_zf {c : Ctx} {st : Sym} {s : State} (h : Rep c st s) (f : Flags)
    (e : E) (w : Nat) (hzf : f.zf = some (decide ((e.eval c).setWidth w = 0))) :
    Rep c { st with zf := some (e, w) } (s.setFlags f) := by
  refine ⟨h.reg, h.rsp, h.spValid, ?_, h.saved, h.redVal, h.out, h.regions⟩
  intro p hp
  cases hp
  exact hzf

/-! ## Single-step soundness by `cases op` (12 cases) -/

theorem op_step_sound {c : Ctx} (hS : Setup c.F c.A c.B c.m0)
    {off len : Nat} {op : Op} {st : Sym} {s : State}
    (_hoff : off < codeLen) (hlen : off + len ≤ codeLen)
    (hdec : decode (window off) = some (op.toInstr, len))
    (hval : op.valid st = true)
    (hrep : Rep c st s) (hrip : s.rip = BitVec.ofNat 64 (base + off)) :
    ∃ s', stepTrace (window off) s = .ok (s', (stepOp off st op).2.eval c.F c.A c.B) ∧
      Rep c (stepOp off st op).1 s' ∧
      s'.rip = BitVec.ofNat 64 (base + (off + len)) := by
  obtain ⟨hFb, hAb, hBb⟩ := hS.bounds
  have hbase : base + codeLen < 2 ^ 64 := by decide
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (base + (off + len)) := by
    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base + off < 2 ^ 64)]
    rw [Nat.mod_eq_of_lt (by omega : base + off + len < 2 ^ 64), Nat.add_assoc]
  have hnext' : BitVec.ofNat 64 (((BitVec.ofNat 64 (base + off)).toNat + len) % 2 ^ 64) =
      BitVec.ofNat 64 (base + (off + len)) := by
    rw [← hrip]; exact hnext
  cases op with
  | pushRbx =>
    have hsp : st.sp = 16 := by simpa [Op.valid] using hval
    have hrsp : s.regs 4 = BitVec.ofNat 64 (c.F + 16) := by rw [hrep.rsp, hsp]
    have hsp8 : s.regs 4 - 8 = BitVec.ofNat 64 (c.F + 8) := by
      rw [hrsp]; apply BitVec.eq_of_toNat_eq
      have h8 : (8 : W64).toNat = 8 := rfl
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, h8]
      rw [Nat.mod_eq_of_lt (by omega : c.F + 16 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : c.F + 8 < 2 ^ 64)]
      omega
    have hsp8_nat : (s.regs 4 - 8).toNat = c.F + 8 := by
      rw [hsp8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.F + 8 < 2 ^ 64)]
    have hacc : s.mem.accessible (c.F + 8) 8 true = true := by
      rw [accessible_congr hrep.regions]
      exact accessible_mono _ hS.fr (by omega) (by omega)
    have haccR : s.mem.accessible (c.F + 8) 8 false = true :=
      accessible_read_of_write _ hacc
    have hstore : Janus.Amd64.store s.mem (c.F + 8) 8 (s.regs 3).toNat =
        .ok (s.mem.writeLE (c.F + 8) 8 (s.regs 3).toNat) := by
      simp [Janus.Amd64.store, hacc, haccR]
    refine ⟨({ s with mem := s.mem.writeLE (c.F + 8) 8 (s.regs 3).toNat }.setReg 4 (BitVec.ofNat 64 (c.F + 8))).setRip (BitVec.ofNat 64 (base + (off + len))), ?_, ?_, rfl⟩
    · rw [stepTrace_of_decode hdec]
      have hsp8_nat' : (BitVec.ofNat 64 (c.F + 8)).toNat = c.F + 8 := by rw [← hsp8]; exact hsp8_nat
      simp only [Op.toInstr, exec, readSrc, readLoc, State.getReg, BitVec.setWidth_eq,
        push64, hsp8, hsp8_nat', hstore, hrip, hnext', Except.map, instrLeak, srcMem, locMem,
        stepOp, LeakTpl.eval, AddrBase.eval, List.map]
    · simp only [stepOp]
      refine ⟨fun r' hr' => ?_, ?_, Or.inl rfl, hrep.zf, ?_, ?_, ?_, ?_⟩
      · simp only [State.setRip, State.setReg, ite_eq_right hr'.2]; exact hrep.reg r' hr'
      · simp [State.setRip, State.setReg]
      · intro _
        simp only [State.setRip, State.setReg]
        rw [readLE_writeLE_self]
        have hlt := (s.regs 3).isLt
        rw [Nat.mod_eq_of_lt (by simpa using hlt), BitVec.ofNat_toNat]
        exact hrep.reg 3 okR_3
      · intro hred
        simp only [State.setRip, State.setReg]
        rw [readLE_writeLE_of_disjoint _ _ (by omega)]
        exact hrep.redVal hred
      · intro a ha
        simp only [State.setRip, State.setReg]
        rw [bytes_writeLE_outside _ (by unfold inF at ha; omega)]
        exact hrep.out a ha
      · simp [State.setRip, State.setReg, regions_writeLE, hrep.regions]
  | popRbx =>
    have hsp : st.sp = 8 := by simpa [Op.valid] using hval
    have hrsp : s.regs 4 = BitVec.ofNat 64 (c.F + 8) := by rw [hrep.rsp, hsp]
    have hrsp_nat : (s.regs 4).toNat = c.F + 8 := by
      rw [hrsp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.F + 8 < 2 ^ 64)]
    have hacc : s.mem.accessible (c.F + 8) 8 false = true := by
      rw [accessible_congr hrep.regions]
      exact accessible_mono _ (accessible_read_of_write _ hS.fr) (by omega) (by omega)
    have hload : Janus.Amd64.load s.mem (c.F + 8) 8 = .ok (s.mem.readLE (c.F + 8) 8) := by
      simp [Janus.Amd64.load, hacc]
    have hsp16 : s.regs 4 + 8 = BitVec.ofNat 64 (c.F + 16) := by
      rw [hrsp]; apply BitVec.eq_of_toNat_eq
      have h8 : (8 : W64).toNat = 8 := rfl
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, h8]
      rw [Nat.mod_eq_of_lt (by omega : c.F + 8 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : c.F + 16 < 2 ^ 64)]
    refine ⟨(((s.setReg 4 (BitVec.ofNat 64 (c.F + 16))).setReg 3 (BitVec.ofNat 64 (s.mem.readLE (c.F + 8) 8))).setRip (BitVec.ofNat 64 (base + (off + len)))), ?_, ?_, rfl⟩
    · rw [stepTrace_of_decode hdec]
      simp only [Op.toInstr, exec, hrsp_nat, hload, hsp16, hrip, hnext', Except.map, instrLeak,
        stepOp, LeakTpl.eval, AddrBase.eval, List.map]
    · simp only [stepOp]
      refine ⟨fun r' hr' => ?_, ?_, Or.inr rfl, hrep.zf, (fun h => by cases h), hrep.redVal, hrep.out, hrep.regions⟩
      · simp only [State.setRip, State.setReg, upd]
        split
        · exact hrep.saved hsp
        · rw [ite_eq_right hr'.2]; exact hrep.reg r' hr'
      · simp [State.setRip, State.setReg]
  | loadA dst idx =>
    simp only [Op.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
    obtain ⟨⟨hdstB, hidx⟩, hr7⟩ := hval
    have hdst := okR_of_okRB hdstB
    have hr7v : s.regs 7 = BitVec.ofNat 64 c.A := by
      have := hrep.reg 7 okR_7; rw [hr7] at this; exact this
    have hea : (ea s (BitVec.ofNat 64 (base + (off + len))) ⟨some 7, none, 0, 8 * idx, false, false⟩).toNat = c.A + 8 * idx :=
      ea_key hAb _ hr7v hidx
    have hacc : s.mem.accessible (c.A + 8 * idx) 8 false = true := by
      rw [accessible_congr hrep.regions]
      exact accessible_mono _ hS.ka (by omega) (by omega)
    have hload : Janus.Amd64.load s.mem (c.A + 8 * idx) 8 = .ok (c.m0.readLE (c.A + 8 * idx) 8) := by
      simp only [Janus.Amd64.load, hacc, ↓reduceIte]
      rw [readLE_congr_outside hrep.out (by rcases hS.disjFA with h | h <;> omega)]
    refine ⟨(s.setReg dst (Spec.wordAt c.m0 c.A idx)).setRip (BitVec.ofNat 64 (base + (off + len))), ?_, ?_, rfl⟩
    · rw [stepTrace_of_decode hdec]
      simp only [Op.toInstr, exec, hrip, hnext', readSrc, readLoc, hea, hload, writeLoc, putReg_64,
        Except.map, instrLeak, srcMem, locMem, stepOp, LeakTpl.eval, AddrBase.eval, List.map, Spec.wordAt]
    · exact (hrep.setReg_upd hdst (.wordA idx)).setRip _
  | loadB dst idx =>
    simp only [Op.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hval
    obtain ⟨⟨hdstB, hidx⟩, hr6⟩ := hval
    have hdst := okR_of_okRB hdstB
    have hr6v : s.regs 6 = BitVec.ofNat 64 c.B := by
      have := hrep.reg 6 okR_6; rw [hr6] at this; exact this
    have hea : (ea s (BitVec.ofNat 64 (base + (off + len))) ⟨some 6, none, 0, 8 * idx, false, false⟩).toNat = c.B + 8 * idx :=
      ea_key hBb _ hr6v hidx
    have hacc : s.mem.accessible (c.B + 8 * idx) 8 false = true := by
      rw [accessible_congr hrep.regions]
      exact accessible_mono _ hS.kb (by omega) (by omega)
    have hload : Janus.Amd64.load s.mem (c.B + 8 * idx) 8 = .ok (c.m0.readLE (c.B + 8 * idx) 8) := by
      simp only [Janus.Amd64.load, hacc, ↓reduceIte]
      rw [readLE_congr_outside hrep.out (by rcases hS.disjFB with h | h <;> omega)]
    refine ⟨(s.setReg dst (Spec.wordAt c.m0 c.B idx)).setRip (BitVec.ofNat 64 (base + (off + len))), ?_, ?_, rfl⟩
    · rw [stepTrace_of_decode hdec]
      simp only [Op.toInstr, exec, hrip, hnext', readSrc, readLoc, hea, hload, writeLoc, putReg_64,
        Except.map, instrLeak, srcMem, locMem, stepOp, LeakTpl.eval, AddrBase.eval, List.map, Spec.wordAt]
    · exact (hrep.setReg_upd hdst (.wordB idx)).setRip _
  | movImm16 dst val =>
    have hdst := okR_of_okRB hval
    have hval16 : (BitVec.ofNat 16 val) = (BitVec.ofNat 64 val).setWidth 16 := by
      apply BitVec.eq_of_toNat_eq; simp [Nat.mod_mod_of_dvd]
    refine ⟨(s.setReg dst ((E.merge16 (st.R dst) (.lit (BitVec.ofNat 64 val))).eval c)).setRip (BitVec.ofNat 64 (base + (off + len))), ?_, ?_, rfl⟩
    · rw [stepTrace_of_decode hdec]
      simp only [Op.toInstr, exec, hrip, hnext', readSrc, writeLoc, putReg_16, Except.map, instrLeak, srcMem, locMem,
        stepOp, LeakTpl.eval, List.map, E.eval, hrep.reg dst hdst, hval16]
    · exact (hrep.setReg_upd hdst _).setRip _
  | xorRR w dst src =>
    simp only [Op.valid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hval
    obtain ⟨⟨hdstB, hsrcB⟩, hw⟩ := hval
    have hdst := okR_of_okRB hdstB
    have hsrc := okR_of_okRB hsrcB
    rcases hw with (rfl | rfl) | rfl
    · -- w = 16
      have hres : (s.getReg 16 dst ^^^ s.getReg 16 src) =
          ((E.xor16 (st.R dst) (st.R src)).eval c).setWidth 16 := by
        simp only [State.getReg, hrep.reg dst hdst, hrep.reg src hsrc, E.eval]
        ext i hi
        simp [hi]
      refine ⟨(((s.setReg dst ((E.xor16 (st.R dst) (st.R src)).eval c)).setFlags
          (logicFlags (s.getReg 16 dst ^^^ s.getReg 16 src))).setRip (BitVec.ofNat 64 (base + (off + len)))), ?_, ?_, rfl⟩
      · rw [stepTrace_of_decode hdec]
        simp only [Op.toInstr, exec, execAlu, hrip, hnext', readSrc, readLocRW, readLoc, writeLoc, putReg_16,
          State.getReg, hrep.reg dst hdst, hrep.reg src hsrc, Except.map, instrLeak, srcMem, locMem,
          stepOp, LeakTpl.eval, List.map, List.nil_append, E.eval]
      · have h1 := (hrep.setReg_upd hdst (E.xor16 (st.R dst) (st.R src))).setFlags_zf
          (logicFlags (s.getReg 16 dst ^^^ s.getReg 16 src))
          (E.xor16 (st.R dst) (st.R src)) 16 (by simp [logicFlags, hres])
        simpa [stepOp] using h1.setRip (BitVec.ofNat 64 (base + (off + len)))
    · -- w = 32
      by_cases heq : dst = src
      · subst heq
        have hzero : s.getReg 32 dst ^^^ s.getReg 32 dst = 0 := BitVec.xor_self
        refine ⟨(((s.setReg dst ((E.lit 0).eval c)).setFlags (logicFlags (0 : BitVec 32))).setRip (BitVec.ofNat 64 (base + (off + len)))), ?_, ?_, rfl⟩
        · rw [stepTrace_of_decode hdec]
          simp only [Op.toInstr, exec, execAlu, hrip, hnext', readSrc, readLocRW, readLoc, writeLoc, putReg_32,
            hzero, Except.map, instrLeak, srcMem, locMem, stepOp, LeakTpl.eval, List.map, List.nil_append, E.eval]
          simp
        · have h1 := (hrep.setReg_upd hdst (.lit 0)).setFlags_zf (logicFlags (0 : BitVec 32)) (.lit 0) 32 (by simp [logicFlags, E.eval])
          simpa [stepOp] using h1.setRip (BitVec.ofNat 64 (base + (off + len)))
      · have hne : (dst == src) = false := beq_false_of_ne heq
        have hres : (s.getReg 32 dst ^^^ s.getReg 32 src) =
            ((E.xor32 (st.R dst) (st.R src)).eval c).setWidth 32 := by
          simp [State.getReg, hrep.reg dst hdst, hrep.reg src hsrc, E.eval, BitVec.setWidth_setWidth_of_le]
        refine ⟨(((s.setReg dst ((E.xor32 (st.R dst) (st.R src)).eval c)).setFlags
            (logicFlags (s.getReg 32 dst ^^^ s.getReg 32 src))).setRip (BitVec.ofNat 64 (base + (off + len)))), ?_, ?_, rfl⟩
        · rw [stepTrace_of_decode hdec]
          simp only [Op.toInstr, exec, execAlu, hrip, hnext', readSrc, readLocRW, readLoc, writeLoc, putReg_32,
            State.getReg, hrep.reg dst hdst, hrep.reg src hsrc, Except.map, instrLeak, srcMem, locMem,
            stepOp, hne, LeakTpl.eval, List.map, List.nil_append, E.eval]
        · have h1 := (hrep.setReg_upd hdst (E.xor32 (st.R dst) (st.R src))).setFlags_zf
            (logicFlags (s.getReg 32 dst ^^^ s.getReg 32 src))
            (E.xor32 (st.R dst) (st.R src)) 32 (by simp [logicFlags, hres])
          simpa [stepOp, hne] using h1.setRip (BitVec.ofNat 64 (base + (off + len)))
    · -- w = 64
      have hres : (s.getReg 64 dst ^^^ s.getReg 64 src) =
          ((E.xor64 (st.R dst) (st.R src)).eval c).setWidth 64 := by
        simp [State.getReg, hrep.reg dst hdst, hrep.reg src hsrc, E.eval]
      refine ⟨(((s.setReg dst ((E.xor64 (st.R dst) (st.R src)).eval c)).setFlags
          (logicFlags (s.getReg 64 dst ^^^ s.getReg 64 src))).setRip (BitVec.ofNat 64 (base + (off + len)))), ?_, ?_, rfl⟩
      · rw [stepTrace_of_decode hdec]
        simp only [Op.toInstr, exec, execAlu, hrip, hnext', readSrc, readLocRW, readLoc, writeLoc, putReg_64,
          State.getReg, BitVec.setWidth_eq, hrep.reg dst hdst, hrep.reg src hsrc, Except.map,
          instrLeak, srcMem, locMem, stepOp, LeakTpl.eval, List.map, List.nil_append, E.eval]
      · have h1 := (hrep.setReg_upd hdst (E.xor64 (st.R dst) (st.R src))).setFlags_zf
          (logicFlags (s.getReg 64 dst ^^^ s.getReg 64 src))
          (E.xor64 (st.R dst) (st.R src)) 64 (by simp [logicFlags, hres])
        simpa [stepOp] using h1.setRip (BitVec.ofNat 64 (base + (off + len)))
  | and32RR dst src =>
    simp only [Op.valid, Bool.and_eq_true] at hval
    have hdst := okR_of_okRB hval.1
    have hsrc := okR_of_okRB hval.2
    have hres : (s.getReg 32 dst &&& s.getReg 32 src) =
        ((E.and32 (st.R dst) (st.R src)).eval c).setWidth 32 := by
      simp [State.getReg, hrep.reg dst hdst, hrep.reg src hsrc, E.eval, BitVec.setWidth_setWidth_of_le]
    refine ⟨(((s.setReg dst ((E.and32 (st.R dst) (st.R src)).eval c)).setFlags
        (logicFlags (s.getReg 32 dst &&& s.getReg 32 src))).setRip (BitVec.ofNat 64 (base + (off + len)))), ?_, ?_, rfl⟩
    · rw [stepTrace_of_decode hdec]
      simp only [Op.toInstr, exec, execAlu, hrip, hnext', readSrc, readLocRW, readLoc, writeLoc, putReg_32,
        State.getReg, hrep.reg dst hdst, hrep.reg src hsrc, Except.map, instrLeak, srcMem, locMem,
        stepOp, LeakTpl.eval, List.map, List.nil_append, E.eval]
    · have h1 := (hrep.setReg_upd hdst (E.and32 (st.R dst) (st.R src))).setFlags_zf
        (logicFlags (s.getReg 32 dst &&& s.getReg 32 src))
        (E.and32 (st.R dst) (st.R src)) 32 (by simp [logicFlags, hres])
      exact h1.setRip _
  | cmovRR cc w dst src =>
    simp only [Op.valid, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hval
    obtain ⟨⟨⟨⟨hdstB, hsrcB⟩, hcc⟩, hw⟩, ⟨⟨zfE, zfW⟩, hzfEq⟩⟩ := hval
    have hdst := okR_of_okRB hdstB
    have hsrc := okR_of_okRB hsrcB
    have hzfS := hrep.zf (zfE, zfW) hzfEq
    rcases hcc with rfl | rfl <;> rcases hw with rfl | rfl
    · have hcond : condition 4 s.flags = some (decide ((zfE.eval c).setWidth zfW = 0)) := by simp [condition, hzfS]
      refine ⟨(s.setReg dst ((E.cmov32 false zfE zfW (st.R src) (st.R dst)).eval c)).setRip (BitVec.ofNat 64 (base + (off + len))), ?_, ?_, rfl⟩
      · rw [stepTrace_of_decode hdec]
        simp only [Op.toInstr, exec, hrip, hnext', readLoc, hcond, putReg_32, State.getReg,
          hrep.reg dst hdst, hrep.reg src hsrc, Except.map, instrLeak, locMem,
          stepOp, hzfEq, Option.getD_some, LeakTpl.eval, List.map, E.eval]
        simp
      · simpa [stepOp, hzfEq] using (hrep.setReg_upd hdst (E.cmov32 false zfE zfW (st.R src) (st.R dst))).setRip (BitVec.ofNat 64 (base + (off + len)))
    · have hcond : condition 4 s.flags = some (decide ((zfE.eval c).setWidth zfW = 0)) := by simp [condition, hzfS]
      refine ⟨(s.setReg dst ((E.cmov64 false zfE zfW (st.R src) (st.R dst)).eval c)).setRip (BitVec.ofNat 64 (base + (off + len))), ?_, ?_, rfl⟩
      · rw [stepTrace_of_decode hdec]
        simp only [Op.toInstr, exec, hrip, hnext', readLoc, hcond, putReg_64, State.getReg, BitVec.setWidth_eq,
          hrep.reg dst hdst, hrep.reg src hsrc, Except.map, instrLeak, locMem,
          stepOp, hzfEq, Option.getD_some, LeakTpl.eval, List.map, E.eval]
        simp
      · simpa [stepOp, hzfEq] using (hrep.setReg_upd hdst (E.cmov64 false zfE zfW (st.R src) (st.R dst))).setRip (BitVec.ofNat 64 (base + (off + len)))
    · have hcond : condition 5 s.flags = some (!(decide ((zfE.eval c).setWidth zfW = 0))) := by simp [condition, hzfS]
      refine ⟨(s.setReg dst ((E.cmov32 true zfE zfW (st.R src) (st.R dst)).eval c)).setRip (BitVec.ofNat 64 (base + (off + len))), ?_, ?_, rfl⟩
      · rw [stepTrace_of_decode hdec]
        simp only [Op.toInstr, exec, hrip, hnext', readLoc, hcond, putReg_32, State.getReg,
          hrep.reg dst hdst, hrep.reg src hsrc, Except.map, instrLeak, locMem,
          stepOp, hzfEq, Option.getD_some, LeakTpl.eval, List.map, E.eval]
        simp
      · simpa [stepOp, hzfEq] using (hrep.setReg_upd hdst (E.cmov32 true zfE zfW (st.R src) (st.R dst))).setRip (BitVec.ofNat 64 (base + (off + len)))
    · have hcond : condition 5 s.flags = some (!(decide ((zfE.eval c).setWidth zfW = 0))) := by simp [condition, hzfS]
      refine ⟨(s.setReg dst ((E.cmov64 true zfE zfW (st.R src) (st.R dst)).eval c)).setRip (BitVec.ofNat 64 (base + (off + len))), ?_, ?_, rfl⟩
      · rw [stepTrace_of_decode hdec]
        simp only [Op.toInstr, exec, hrip, hnext', readLoc, hcond, putReg_64, State.getReg, BitVec.setWidth_eq,
          hrep.reg dst hdst, hrep.reg src hsrc, Except.map, instrLeak, locMem,
          stepOp, hzfEq, Option.getD_some, LeakTpl.eval, List.map, E.eval]
        simp
      · simpa [stepOp, hzfEq] using (hrep.setReg_upd hdst (E.cmov64 true zfE zfW (st.R src) (st.R dst))).setRip (BitVec.ofNat 64 (base + (off + len)))
  | movzblRR dst src =>
    simp only [Op.valid, Bool.and_eq_true] at hval
    have hdst := okR_of_okRB hval.1
    have hsrc := okR_of_okRB hval.2
    refine ⟨(s.setReg dst ((E.zext8 (st.R src)).eval c)).setRip (BitVec.ofNat 64 (base + (off + len))), ?_, ?_, rfl⟩
    · rw [stepTrace_of_decode hdec]
      have hsw : ((E.eval c (st.R src)).setWidth 8 |>.setWidth 32).setWidth 64 =
          ((E.eval c (st.R src)).setWidth 8).setWidth 64 := by
        ext i hi; simp [hi]
      simp only [Op.toInstr, exec, hrip, hnext', readLoc, putReg_32, State.getReg, hrep.reg src hsrc,
        Except.map, instrLeak, locMem, stepOp, LeakTpl.eval, List.map, E.eval, Bool.false_eq_true, ↓reduceIte, hsw]
    · exact (hrep.setReg_upd hdst (.zext8 (st.R src))).setRip _
  | storeRedByte src =>
    simp only [Op.valid, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨hsrcB, hsp8⟩ := hval
    have hsrc := okR_of_okRB hsrcB
    have hrsp : s.regs 4 = BitVec.ofNat 64 (c.F + 8) := by rw [hrep.rsp, hsp8]
    have hea : (ea s (BitVec.ofNat 64 (base + (off + len))) ⟨some 4, none, 0, 2 ^ 64 - 1, false, false⟩).toNat = c.F + 7 :=
      ea_stack_minus1 hFb _ hrsp
    have hacc : s.mem.accessible (c.F + 7) 1 true = true := by
      rw [accessible_congr hrep.regions]
      exact accessible_mono _ hS.fr (by omega) (by omega)
    have haccR : s.mem.accessible (c.F + 7) 1 false = true :=
      accessible_read_of_write _ hacc
    have hv : (s.getReg 8 src).toNat = (((st.R src).eval c).setWidth 8).toNat := by
      simp [State.getReg, hrep.reg src hsrc]
    have hstore : Janus.Amd64.store s.mem (c.F + 7) 1 (s.getReg 8 src).toNat =
        .ok (s.mem.writeLE (c.F + 7) 1 (s.getReg 8 src).toNat) := by
      simp [Janus.Amd64.store, hacc, haccR]
    refine ⟨({ s with mem := s.mem.writeLE (c.F + 7) 1 (s.getReg 8 src).toNat }).setRip (BitVec.ofNat 64 (base + (off + len))), ?_, ?_, rfl⟩
    · rw [stepTrace_of_decode hdec]
      simp only [Op.toInstr, exec, hrip, hnext', readSrc, readLoc, writeLoc, hea, hstore,
        Except.map, instrLeak, srcMem, locMem, stepOp, LeakTpl.eval, AddrBase.eval, List.map]
    · simp only [stepOp]
      refine ⟨hrep.reg, hrep.rsp, hrep.spValid, hrep.zf, ?_, ?_, ?_, ?_⟩
      · intro hsp
        simp only [State.setRip]
        rw [readLE_writeLE_of_disjoint _ _ (by omega)]
        exact hrep.saved hsp
      · intro _
        simp only [State.setRip, E.eval]
        rw [readLE_writeLE_self]
        have hlt := (s.getReg 8 src).isLt
        rw [Nat.mod_eq_of_lt (by simpa using hlt), hv]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      · intro a ha
        simp only [State.setRip]
        rw [bytes_writeLE_outside _ (by unfold inF at ha; omega)]
        exact hrep.out a ha
      · simp [State.setRip, regions_writeLE, hrep.regions]
  | leaRedByte dst =>
    simp only [Op.valid, Bool.and_eq_true, beq_iff_eq] at hval
    obtain ⟨hdstB, hsp8⟩ := hval
    have hdst := okR_of_okRB hdstB
    have hrsp : s.regs 4 = BitVec.ofNat 64 (c.F + 8) := by rw [hrep.rsp, hsp8]
    have hea : ea s (BitVec.ofNat 64 (base + (off + len))) ⟨some 4, none, 0, 2 ^ 64 - 1, false, false⟩ = BitVec.ofNat 64 (c.F + 7) :=
      ea_stack_minus1_bv hFb _ hrsp
    refine ⟨(s.setReg dst (BitVec.ofNat 64 (c.F + 7))).setRip (BitVec.ofNat 64 (base + (off + len))), ?_, ?_, rfl⟩
    · rw [stepTrace_of_decode hdec]
      simp only [Op.toInstr, exec, hrip, hnext', hea, putReg_64, BitVec.setWidth_eq, Except.map, instrLeak,
        stepOp, LeakTpl.eval, List.map]
    · exact (hrep.setReg_upd hdst (.ptrF 7)).setRip _
  | loadRedByte dst =>
    simp only [Op.valid, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hval
    obtain ⟨⟨hdstB, hsp8⟩, hred0⟩ := hval
    have hdst := okR_of_okRB hdstB
    have hrsp : s.regs 4 = BitVec.ofNat 64 (c.F + 8) := by rw [hrep.rsp, hsp8]
    have hea : (ea s (BitVec.ofNat 64 (base + (off + len))) ⟨some 4, none, 0, 2 ^ 64 - 1, false, false⟩).toNat = c.F + 7 :=
      ea_stack_minus1 hFb _ hrsp
    have hacc : s.mem.accessible (c.F + 7) 1 false = true := by
      rw [accessible_congr hrep.regions]
      exact accessible_mono _ (accessible_read_of_write _ hS.fr) (by omega) (by omega)
    have hload : Janus.Amd64.load s.mem (c.F + 7) 1 = .ok (s.mem.readLE (c.F + 7) 1) := by
      simp [Janus.Amd64.load, hacc]
    have hred := hrep.redVal hred0
    have hval8 : ((BitVec.ofNat 8 (s.mem.readLE (c.F + 7) 1)).setWidth 32).setWidth 64 = st.redByte.eval c := by
      rw [← hred]
      apply BitVec.eq_of_toNat_eq
      have hlt := readLE_lt s.mem (c.F + 7) 1
      simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (by simpa using hlt : s.mem.readLE (c.F + 7) 1 < 256)]
      rw [Nat.mod_eq_of_lt (by omega : s.mem.readLE (c.F + 7) 1 < 2 ^ 32)]
    refine ⟨(s.setReg dst (st.redByte.eval c)).setRip (BitVec.ofNat 64 (base + (off + len))), ?_, ?_, rfl⟩
    · rw [stepTrace_of_decode hdec]
      simp only [Op.toInstr, exec, hrip, hnext', readLoc, hea, hload, putReg_32, Bool.false_eq_true, ↓reduceIte, hval8,
        Except.map, instrLeak, locMem, stepOp, LeakTpl.eval, AddrBase.eval, List.map]
    · exact (hrep.setReg_upd hdst st.redByte).setRip _

/-! ## Multi-step soundness: `runSym` → `StepsTrace` -/

theorem runSym_sound {c : Ctx} {ret : Nat} (hS : Setup c.F c.A c.B c.m0) (hret : OutCode ret)
    {stop : Nat} :
    ∀ fuel off st stEnd tr s,
      runSym stop fuel off st = some (stEnd, tr) →
      Rep c st s →
      s.rip = BitVec.ofNat 64 (base + off) →
      ∃ k s', StepsTrace (program.withExit ret) s k (tr.map (LeakTpl.eval c.F c.A c.B)) s' ∧
        Rep c stEnd s' ∧
        s'.rip = BitVec.ofNat 64 (base + stop) := by
  intro fuel
  induction fuel with
  | zero =>
    intro off st stEnd tr s hrun hrep hrip
    unfold runSym at hrun
    split at hrun
    · rename_i heq
      cases hrun
      have hoff : off = stop := by simpa using heq
      subst hoff
      exact ⟨0, s, .refl s, hrep, hrip⟩
    · cases hrun
  | succ fuel ih =>
    intro off st stEnd tr s hrun hrep hrip
    unfold runSym at hrun
    split at hrun
    · rename_i heq
      cases hrun
      have hoff : off = stop := by simpa using heq
      subst hoff
      exact ⟨0, s, .refl s, hrep, hrip⟩
    · split at hrun
      · rename_i hoff
        cases hdec : decode (window off) with
        | none => simp only [hdec] at hrun; cases hrun
        | some decP =>
          rcases decP with ⟨i, len⟩
          simp only [hdec] at hrun
          split at hrun
          · rename_i hlen
            cases hrec : recognize st i with
            | none => simp only [hrec] at hrun; cases hrun
            | some op =>
              simp only [hrec] at hrun
              split at hrun
              · rename_i hchk
                simp only [Bool.and_eq_true, beq_iff_eq] at hchk
                obtain ⟨hval, hti⟩ := hchk
                cases hrest : runSym stop fuel (off + len) (stepOp off st op).1 with
                | none => simp only [hrest] at hrun; cases hrun
                | some restP =>
                  rcases restP with ⟨stFin, trRest⟩
                  simp only [hrest] at hrun
                  cases hrun
                  rw [← hti] at hdec
                  obtain ⟨s₁, hst1, hrep1, hrip1⟩ :=
                    op_step_sound hS hoff hlen hdec hval hrep hrip
                  obtain ⟨k2, s2, hst2, hrep2, hrip2⟩ :=
                    ih (off + len) (stepOp off st op).1 stEnd trRest s₁ hrest hrep1 hrip1
                  refine ⟨k2 + 1, s2, ?_, hrep2, hrip2⟩
                  have hne : s.rip.toNat ≠ (program.withExit ret).exitAddr := by
                    rw [hrip]; exact rip_ne_exit hret hoff
                  have hfetch : (program.withExit ret).fetch s.rip.toNat = some (window off) := by
                    have hbase : base + codeLen < 2 ^ 64 := by decide
                    rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : base + off < 2 ^ 64)]
                    exact fetch_withExit hoff
                  exact .step hne (stubAt_none ret _) hfetch hst1 hst2
              · cases hrun
          · cases hrun
      · cases hrun

end SlhDsaRustCrypto
