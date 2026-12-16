/-
Soundness of the abstract interpreter (\`runA\`) against the Janus x86-64 semantics.
-/
import KeccakX86.Machine

namespace KeccakX86
open Janus.Amd64
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The concrete facts an abstract run is interpreted against. -/
structure Ctx where
  /-- Address of frame slot 0 (the lowest of the 31 eight-byte slots). -/
  F : Nat
  /-- Address of the caller's 25-lane buffer. -/
  P : Nat
  /-- Memory at the start of the segment. -/
  m0 : Memory
  /-- Values of the expression variables. -/
  env : Nat → W
  /-- Address read by the round-constant load (meaningful only when \`cfg.rcOn\`). -/
  ra : Nat

structure WF (cfg : Cfg) (c : Ctx) : Prop where
  fr : c.m0.accessible c.F 248 true = true
  bu : c.m0.accessible c.P 200 true = true
  disj : c.F + 248 ≤ c.P ∨ c.P + 200 ≤ c.F
  pv : c.env cfg.pv = BitVec.ofNat 64 c.P
  rc : cfg.rcOn = true → ((c.env cfg.rcv).toNat + cfg.rcDisp) % 2 ^ 64 = c.ra ∧
    c.m0.accessible c.ra 8 false = true ∧ (c.ra + 8 ≤ c.F ∨ c.F + 248 ≤ c.ra) ∧
    (c.ra + 8 ≤ c.P ∨ c.P + 200 ≤ c.ra) ∧ c.env cfg.rcVar = BitVec.ofNat 64 (c.m0.readLE c.ra 8)

def inFB (c : Ctx) (a : Nat) : Prop := (c.F ≤ a ∧ a < c.F + 248) ∨ (c.P ≤ a ∧ a < c.P + 200)

/-- The concrete state \`s\` represents the abstract state \`A\`. -/
structure Rep (c : Ctx) (A : Abs) (s : State) : Prop where
  reg : ∀ r, okR r → s.regs r = (A.R r).eval c.env
  rsp : s.regs 4 = BitVec.ofNat 64 (c.F + 8 * A.sp)
  sp : A.sp ≤ 31
  slot : ∀ j, j < 31 → BitVec.ofNat 64 (s.mem.readLE (c.F + 8 * j) 8) = (A.S j).eval c.env
  buf : ∀ i, i < 25 → BitVec.ofNat 64 (s.mem.readLE (c.P + 8 * i) 8) = (A.B i).eval c.env
  out : ∀ a, ¬ inFB c a → s.mem.bytes a = c.m0.bytes a
  regions : s.mem.regions = c.m0.regions

theorem WF.bound {cfg : Cfg} {c : Ctx} (h : WF cfg c) : c.F + 248 ≤ 2 ^ 48 ∧ c.P + 200 ≤ 2 ^ 48 :=
  ⟨accessible_bound _ h.fr, accessible_bound _ h.bu⟩

theorem Rep.congr {c : Ctx} {A : Abs} {s t : State} (h : Rep c A s) (hr : t.regs = s.regs)
    (hm : t.mem = s.mem) : Rep c A t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨by rw [hr]; exact h1, by rw [hr]; exact h2, h3, by rw [hm]; exact h4, by rw [hm]; exact h5,
    by rw [hm]; exact h6, by rw [hm]; exact h7⟩

theorem Rep.setReg {c : Ctx} {A : Abs} {s : State} (h : Rep c A s) {r : Nat} (hr : okR r) (e : E) :
    Rep c { A with R := upd A.R r e } (s.setReg r (e.eval c.env)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun r' hr' => ?_, ?_, h3, h4, h5, h6, h7⟩
  · simp only [State.setReg, upd]; split
    · rfl
    · exact h1 r' hr'
  · simp only [State.setReg]; rw [ite_eq_right (show (4:Nat) ≠ r by have := hr.2; omega)]; exact h2

theorem readLE8_ofNat_toNat (m : Memory) (a : Nat) :
    (BitVec.ofNat 64 (m.readLE a 8)).toNat = m.readLE a 8 := by
  have := readLE_lt m a 8
  simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by simpa using this)

/-! ## Cells -/

def Cell.addr (c : Ctx) : Cell → Nat
  | .slot j => c.F + 8 * j
  | .buf i => c.P + 8 * i
  | .rc => c.ra

def Cell.ok (cfg : Cfg) : Cell → Prop
  | .slot j => j < 31
  | .buf i => i < 25
  | .rc => cfg.rcOn = true

theorem slot_arith (F sp d : Nat) (hF : F + 248 ≤ 2 ^ 48) (hsp : sp ≤ 31)
    (h8 : (8 * sp + d) % 2 ^ 64 % 8 = 0) (h31 : (8 * sp + d) % 2 ^ 64 / 8 < 31) :
    ((F + 8 * sp) % 2 ^ 64 + d % 2 ^ 64) % 2 ^ 64 = F + 8 * ((8 * sp + d) % 2 ^ 64 / 8) := by
  have e1 : (8 * sp + d) % 2 ^ 64 = (8 * sp + d % 2 ^ 64) % 2 ^ 64 := by
    omega
  rw [e1] at h8 h31 ⊢
  rw [Nat.mod_eq_of_lt (a := F + 8 * sp) (by omega)]
  have := Nat.mod_lt d (show 0 < 2 ^ 64 by decide)
  generalize d % 2 ^ 64 = d' at *
  omega

theorem ea_base (s : State) (next : W64) (r sc d : Nat) :
    (ea s next ⟨some r, none, sc, d, false, false⟩).toNat = ((s.regs r).toNat + d) % 2 ^ 64 := by
  simp [ea, eaOff]

theorem cellOf_spec {cfg : Cfg} {c : Ctx} {A : Abs} {s : State} {a : Addr} {cl : Cell} (next : W64)
    (hw : WF cfg c) (hr : Rep c A s) (h : cellOf cfg A a = some cl) :
    (ea s next a).toNat = cl.addr c ∧ cl.ok cfg := by
  obtain ⟨hb1, hb2⟩ := hw.bound
  obtain ⟨base, index, scale, disp, rip, fs⟩ := a
  unfold cellOf at h
  split at h
  · rename_i hc
    obtain ⟨hrip, hfs, hidx⟩ := hc
    simp only at hrip hfs hidx
    subst hrip hfs hidx
    cases base with
    | none => cases h
    | some r =>
      dsimp only at h
      rw [ea_base]
      split at h
      · subst r
        split at h
        · rename_i hk
          cases h
          refine ⟨?_, hk.2⟩
          rw [hr.rsp]; simp only [Cell.addr, BitVec.toNat_ofNat]
          have := slot_arith _ _ _ hb1 hr.sp hk.1 hk.2
          rw [← this, Nat.add_mod (_ % _), Nat.mod_mod, ← Nat.add_mod]
        · cases h
      · rename_i hr4
        split at h
        · rename_i hr16
          split at h
          · rename_i v hv
            have hreg := hr.reg r ⟨hr16, hr4⟩
            rw [hv] at hreg
            simp only [E.eval] at hreg
            split at h
            · rename_i hk
              cases h
              obtain ⟨hpv, hd8, hd25⟩ := hk
              subst hpv
              refine ⟨?_, hd25⟩
              rw [hreg, hw.pv]; simp only [Cell.addr, BitVec.toNat_ofNat]
              omega
            · split at h
              · rename_i hk
                cases h
                obtain ⟨hon, hv', hd⟩ := hk
                subst hv'; subst hd
                refine ⟨?_, hon⟩
                obtain ⟨hra, -⟩ := hw.rc hon
                rw [hreg]; simp only [Cell.addr, BitVec.toNat_ofNat]
                rw [← hra]
              · cases h
          · cases h
        · cases h
  · cases h


theorem ofNat_readLE_writeLE (m : Memory) (a : Nat) (v : W) :
    BitVec.ofNat 64 ((m.writeLE a 8 v.toNat).readLE a 8) = v := by
  rw [readLE_writeLE_self, Nat.mod_eq_of_lt (by have := v.isLt; simpa using this)]
  simp

theorem Rep.read {cfg : Cfg} {c : Ctx} {A : Abs} {s : State} {cl : Cell} (hw : WF cfg c)
    (hr : Rep c A s) (hok : cl.ok cfg) :
    s.mem.accessible (cl.addr c) 8 false = true ∧
    BitVec.ofNat 64 (s.mem.readLE (cl.addr c) 8) = (readCell cfg A cl).eval c.env := by
  rw [accessible_congr hr.regions]
  cases cl with
  | slot j =>
    simp only [Cell.ok] at hok
    exact ⟨accessible_weaken _ (accessible_mono _ hw.fr (by simp [Cell.addr]) (by simp [Cell.addr]; omega)),
      hr.slot j hok⟩
  | buf i =>
    simp only [Cell.ok] at hok
    exact ⟨accessible_weaken _ (accessible_mono _ hw.bu (by simp [Cell.addr]) (by simp [Cell.addr]; omega)),
      hr.buf i hok⟩
  | rc =>
    obtain ⟨-, hacc, hF, hP, hv⟩ := hw.rc hok
    refine ⟨hacc, ?_⟩
    simp only [Cell.addr, readCell, E.eval]
    rw [hv]; congr 1
    apply readLE_congr
    intro i hi
    apply hr.out
    unfold inFB; omega

theorem Rep.write {cfg : Cfg} {c : Ctx} {A A' : Abs} {s : State} {cl : Cell} {e : E}
    (hw : WF cfg c) (hr : Rep c A s) (hok : cl.ok cfg) (h : writeCell A e cl = some A') :
    s.mem.accessible (cl.addr c) 8 true = true ∧
    Rep c A' { s with mem := s.mem.writeLE (cl.addr c) 8 (e.eval c.env).toNat } := by
  obtain ⟨hb1, hb2⟩ := hw.bound
  have hd := hw.disj
  rw [accessible_congr hr.regions]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
  cases cl with
  | slot j =>
    simp only [Cell.ok] at hok
    simp only [writeCell, Option.some.injEq] at h; subst h
    refine ⟨accessible_mono _ hw.fr (by simp [Cell.addr]) (by simp [Cell.addr]; omega),
      h1, h2, h3, fun j' hj' => ?_, fun i hi => ?_, fun a ha => ?_, h7⟩
    · simp only [upd, Cell.addr]
      split
      · subst j'; exact ofNat_readLE_writeLE _ _ _
      · rw [readLE_writeLE_of_disjoint _ _ (by omega)]; exact h4 j' hj'
    · simp only [Cell.addr]; rw [readLE_writeLE_of_disjoint _ _ (by omega)]; exact h5 i hi
    · simp only [Cell.addr]; unfold inFB at ha
      rw [bytes_writeLE_outside _ (v := _) (by omega)]; exact h6 a (by unfold inFB; omega)
  | buf i =>
    simp only [Cell.ok] at hok
    simp only [writeCell, Option.some.injEq] at h; subst h
    refine ⟨accessible_mono _ hw.bu (by simp [Cell.addr]) (by simp [Cell.addr]; omega),
      h1, h2, h3, fun j hj => ?_, fun i' hi' => ?_, fun a ha => ?_, h7⟩
    · simp only [Cell.addr]; rw [readLE_writeLE_of_disjoint _ _ (by omega)]; exact h4 j hj
    · simp only [upd, Cell.addr]
      split
      · subst i'; exact ofNat_readLE_writeLE _ _ _
      · rw [readLE_writeLE_of_disjoint _ _ (by omega)]; exact h5 i' hi'
    · simp only [Cell.addr]; unfold inFB at ha
      rw [bytes_writeLE_outside _ (v := _) (by omega)]; exact h6 a (by unfold inFB; omega)
  | rc => simp [writeCell] at h


theorem Rep.setSP {c : Ctx} {A : Abs} {s : State} (h : Rep c A s) {k : Nat} (hk : k ≤ 31) :
    Rep c { A with sp := k } (s.setReg 4 (BitVec.ofNat 64 (c.F + 8 * k))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨fun r hr => ?_, ?_, hk, h4, h5, h6, h7⟩
  · simp only [State.setReg]; rw [ite_eq_right (show r ≠ 4 from hr.2)]; exact h1 r hr
  · simp [State.setReg]

theorem rsp_sub {c : Ctx} {A : Abs} {s : State} (hb : c.F + 248 ≤ 2 ^ 48) (hr : Rep c A s)
    {k : Nat} (hk : k ≤ A.sp) :
    s.regs 4 - BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (c.F + 8 * (A.sp - k)) := by
  rw [hr.rsp]; have := hr.sp
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem rsp_add {c : Ctx} {A : Abs} {s : State} (hb : c.F + 248 ≤ 2 ^ 48) (hr : Rep c A s)
    {k : Nat} (hk : A.sp + k ≤ 31) :
    s.regs 4 + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (c.F + 8 * (A.sp + k)) := by
  rw [hr.rsp]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem rsp_toNat {c : Ctx} {A : Abs} {s : State} (hb : c.F + 248 ≤ 2 ^ 48) (hr : Rep c A s) :
    (s.regs 4).toNat = c.F + 8 * A.sp := by
  rw [hr.rsp]; have := hr.sp; simp only [BitVec.toNat_ofNat]; omega

theorem aexec_sound {cfg : Cfg} {c : Ctx} {A A' : Abs} {s : State} {op : Op} (hw : WF cfg c)
    (hr : Rep c A s) (h : aexec cfg A op = some A') (len : Nat) :
    ∃ s', exec op.toInstr len s = .ok s' ∧ Rep c A' s' ∧
      s'.rip = BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) := by
  have hb := hw.bound.1
  cases op with
  | push r =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      cases h
      have hsl : (Cell.slot (A.sp - 1)).ok cfg := by simp only [Cell.ok]; have := hr.sp; omega
      obtain ⟨hacc, hr1⟩ := hr.write (e := A.R r) hw hsl rfl
      have ha : (s.regs 4 - 8).toNat = (Cell.slot (A.sp - 1)).addr c := by
        have := rsp_sub hb hr (k := 1) hc.2
        simp only [Nat.mul_one] at this
        rw [show (8 : W64) = BitVec.ofNat 64 8 from rfl, this]
        have := hr.sp
        simp only [Cell.addr, BitVec.toNat_ofNat]; omega
      have hsp := rsp_sub hb hr (k := 1) hc.2
      simp only [Nat.mul_one] at hsp
      simp only [Op.toInstr, exec, readSrc, readLoc, State.getReg, BitVec.setWidth_eq, push64,
          store, ha, accessible_weaken _ hacc, hacc, ite_true, hr.reg r hc.1]
      refine ⟨_, rfl, ?_, rfl⟩
      · have := hr1.setSP (k := A.sp - 1) (by have := hr.sp; omega)
        refine this.congr ?_ rfl
        simp only [State.setRip, State.setReg]
        rw [show (8 : W64) = BitVec.ofNat 64 8 from rfl, hsp]
    · cases h
  | pop r =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      cases h
      have hsl : (Cell.slot A.sp).ok cfg := hc.2
      obtain ⟨hacc, hv⟩ := hr.read hw hsl
      have ha : (s.regs 4).toNat = (Cell.slot A.sp).addr c := rsp_toNat hb hr
      have hsp := rsp_add hb hr (k := 1) (by omega)
      simp only [Nat.mul_one] at hsp
      simp only [Op.toInstr, exec, load, ha, hacc, ite_true]
      refine ⟨_, rfl, ?_, rfl⟩
      have h1 := (hr.setSP (k := A.sp + 1) (by omega)).setReg hc.1 (A.S A.sp)
      refine h1.congr ?_ rfl
      simp only [State.setRip, State.setReg, readCell] at hv ⊢
      rw [show (8 : W64) = BitVec.ofNat 64 8 from rfl, hsp, hv]
    · cases h
  | movRR d r =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      cases h
      simp only [Op.toInstr, exec, readSrc, readLoc, writeLoc, State.getReg, State.putReg,
        BitVec.setWidth_eq, true_or, ite_true]
      refine ⟨_, rfl, ?_, rfl⟩
      refine (hr.setReg hc.1 (A.R r)).congr ?_ rfl
      simp only [State.setRip, State.setReg, hr.reg r hc.2]
    · cases h
  | movRI d k =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      cases h
      simp only [Op.toInstr, exec, readSrc, writeLoc, State.putReg, BitVec.setWidth_eq, true_or,
        ite_true]
      refine ⟨_, rfl, ?_, rfl⟩
      exact (hr.setReg hc (.lit k)).congr rfl rfl
    · cases h
  | xorRR d r =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      cases h
      simp only [Op.toInstr, exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.getReg,
        State.putReg, BitVec.setWidth_eq, true_or, ite_true]
      refine ⟨_, rfl, ?_, rfl⟩
      refine (hr.setReg hc.1 (.xor (A.R d) (A.R r))).congr ?_ rfl
      simp only [State.setRip, State.setFlags, State.setReg, hr.reg r hc.2, hr.reg d hc.1, E.eval]
    · cases h
  | andRR d r =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      cases h
      simp only [Op.toInstr, exec, execAlu, readSrc, readLoc, readLocRW, writeLoc, State.getReg,
        State.putReg, BitVec.setWidth_eq, true_or, ite_true]
      refine ⟨_, rfl, ?_, rfl⟩
      refine (hr.setReg hc.1 (.and (A.R d) (A.R r))).congr ?_ rfl
      simp only [State.setRip, State.setFlags, State.setReg, hr.reg r hc.2, hr.reg d hc.1, E.eval]
    · cases h
  | notR d =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      cases h
      simp only [Op.toInstr, exec, execUnary, readLocRW, writeLoc, State.getReg,
        State.putReg, BitVec.setWidth_eq, true_or, ite_true]
      refine ⟨_, rfl, ?_, rfl⟩
      refine (hr.setReg hc (.not (A.R d))).congr ?_ rfl
      simp only [State.setRip, State.setFlags, State.setReg, hr.reg d hc, E.eval]
    · cases h
  | rolRI d k =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      cases h
      have hk : (BitVec.ofNat 8 k).toNat % 64 = k % 256 % 64 := by simp
      have hk0 : ¬ (k % 256 % 64 = 0) := hc.2
      simp only [Op.toInstr, exec, execShift, readSrc, readLocRW, writeLoc, State.getReg,
        State.putReg, BitVec.setWidth_eq, true_or, ite_true, hk, hk0, ite_false, Nat.mod_mod]
      refine ⟨_, rfl, ?_, rfl⟩
      refine (hr.setReg hc.1 (.rol (A.R d) (k % 256 % 64))).congr ?_ rfl
      simp only [State.setRip, State.setFlags, State.setReg, hr.reg d hc.1, E.eval]
    · cases h
  | subSP k =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      cases h
      have hsp := rsp_sub hb hr (k := k / 8) hc.2
      rw [show 8 * (k / 8) = k by omega] at hsp
      simp only [Op.toInstr, exec, execAlu, readSrc, readLocRW, writeLoc, State.getReg,
        State.putReg, BitVec.setWidth_eq, true_or, ite_true, subFlags_false_fst, hsp]
      refine ⟨_, rfl, ?_, rfl⟩
      exact (hr.setSP (k := A.sp - k / 8) (by have := hr.sp; omega)).congr rfl rfl
    · cases h
  | addSP k =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      cases h
      have hsp := rsp_add hb hr (k := k / 8) hc.2
      rw [show 8 * (k / 8) = k by omega] at hsp
      simp only [Op.toInstr, exec, execAlu, readSrc, readLocRW, writeLoc, State.getReg,
        State.putReg, BitVec.setWidth_eq, true_or, ite_true, addFlags_false_fst, hsp]
      refine ⟨_, rfl, ?_, rfl⟩
      exact (hr.setSP (k := A.sp + k / 8) hc.2).congr rfl rfl
    · cases h
  | nop =>
    simp only [aexec, Option.some.injEq] at h
    subst h
    simp only [Op.toInstr, exec]
    refine ⟨_, rfl, ?_, rfl⟩
    exact hr.congr rfl rfl
  | movRM d a =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      cases hcl : cellOf cfg A a with
      | none => simp [hcl] at h
      | some cl =>
        simp only [hcl, Option.map_some, Option.some.injEq] at h
        subst h
        have hok := (cellOf_spec (s := s) 0 hw hr hcl).2
        have hea' : ∀ nx, (ea s nx a).toNat = cl.addr c := fun nx => (cellOf_spec nx hw hr hcl).1
        obtain ⟨hacc, hv⟩ := hr.read hw hok
        simp only [Op.toInstr, exec, readSrc, readLoc, hea', Nat.reduceDiv, load, hacc, ite_true,
          writeLoc, State.putReg, BitVec.setWidth_eq, true_or]
        refine ⟨_, rfl, ?_, rfl⟩
        refine (hr.setReg hc (readCell cfg A cl)).congr ?_ rfl
        simp only [State.setRip, State.setReg, hv]
    · cases h
  | xorRM d a =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      cases hcl : cellOf cfg A a with
      | none => simp [hcl] at h
      | some cl =>
        simp only [hcl, Option.map_some, Option.some.injEq] at h
        subst h
        have hea' : ∀ nx, (ea s nx a).toNat = cl.addr c := fun nx => (cellOf_spec nx hw hr hcl).1
        have hok := (cellOf_spec (s := s) 0 hw hr hcl).2
        obtain ⟨hacc, hv⟩ := hr.read hw hok
        simp only [Op.toInstr, exec, execAlu, readSrc, readLoc, readLocRW, hea', Nat.reduceDiv,
          load, hacc, ite_true, writeLoc, State.getReg, State.putReg, BitVec.setWidth_eq, true_or]
        refine ⟨_, rfl, ?_, rfl⟩
        refine (hr.setReg hc (.xor (A.R d) (readCell cfg A cl))).congr ?_ rfl
        simp only [State.setRip, State.setFlags, State.setReg, hv, hr.reg d hc, E.eval]
    · cases h
  | movMR a r =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      cases hcl : cellOf cfg A a with
      | none => simp [hcl] at h
      | some cl =>
        simp only [hcl, Option.bind_some] at h
        have hea' : ∀ nx, (ea s nx a).toNat = cl.addr c := fun nx => (cellOf_spec nx hw hr hcl).1
        have hok := (cellOf_spec (s := s) 0 hw hr hcl).2
        obtain ⟨hacc, hr1⟩ := hr.write hw hok h
        simp only [Op.toInstr, exec, readSrc, readLoc, State.getReg, BitVec.setWidth_eq,
          writeLoc, hea', Nat.reduceDiv, store, accessible_weaken _ hacc, hacc, ite_true,
          hr.reg r hc]
        exact ⟨_, rfl, hr1.congr rfl rfl, rfl⟩
    · cases h
  | xorMR a r =>
    simp only [aexec] at h
    split at h
    · rename_i hc
      cases hcl : cellOf cfg A a with
      | none => simp [hcl] at h
      | some cl =>
        simp only [hcl, Option.bind_some] at h
        have hea' : ∀ nx, (ea s nx a).toNat = cl.addr c := fun nx => (cellOf_spec nx hw hr hcl).1
        have hok := (cellOf_spec (s := s) 0 hw hr hcl).2
        obtain ⟨hacc, hr1⟩ := hr.write hw hok h
        obtain ⟨-, hv⟩ := hr.read hw hok
        simp only [Op.toInstr, exec, execAlu, readSrc, readLoc, readLocRW, State.getReg,
          BitVec.setWidth_eq, writeLoc, hea', Nat.reduceDiv, store, loadRW,
          accessible_weaken _ hacc, hacc, ite_true, hr.reg r hc]
        refine ⟨_, rfl, hr1.congr rfl ?_, rfl⟩
        simp only [State.setRip, State.setFlags, hv, E.eval]
    · cases h


/-! ## Runs -/

set_option maxRecDepth 20000 in
theorem code_length : code.length = codeLen := by rfl

/-- A return address outside the function's code. -/
def OutCode (ret : Nat) : Prop := ret < base ∨ base + codeLen ≤ ret

theorem fetch_at (ret pc : Nat) (h : pc < codeLen) :
    (program.withExit ret).fetch (base + pc) = some (window pc) := by
  rw [Program.fetch_withExit, Program.fetch_eq]
  simp only [program]
  rw [Program.fetchIn_cons_hit (by simp) (by simp only [code_length]; omega)]
  simp [window]

theorem stubAt_none (ret pc : Nat) : (program.withExit ret).stubAt pc = none := by
  rw [Program.stubAt_withExit, Program.stubAt_eq]; rfl

theorem rip_toNat {pc : Nat} (h : pc < codeLen) : (BitVec.ofNat 64 (base + pc)).toNat = base + pc := by
  simp only [BitVec.toNat_ofNat]; unfold base codeLen at *; omega

theorem runA_sound {cfg : Cfg} {c : Ctx} {stop ret : Nat} (hw : WF cfg c) (hret : OutCode ret) :
    ∀ fuel pc A A' s, runA cfg stop fuel pc A = some A' → Rep c A s →
      s.rip = BitVec.ofNat 64 (base + pc) →
      ∃ k s', Program.Steps (program.withExit ret) s k s' ∧ Rep c A' s' ∧
        s'.rip = BitVec.ofNat 64 (base + stop) := by
  intro fuel
  induction fuel with
  | zero => intro pc A A' s h; simp [runA] at h
  | succ fuel ih =>
    intro pc A A' s h hr hrip
    unfold runA at h
    split at h
    · rename_i hpc
      cases h; subst hpc
      exact ⟨0, s, .refl s, hr, hrip⟩
    · split at h
      · rename_i hlt
        split at h
        · rename_i i len hdec
          split at h
          · rename_i op hop
            split at h
            · rename_i heq
              split at h
              · rename_i A1 hA1
                subst heq
                obtain ⟨s1, hex, hr1, hrip1⟩ := aexec_sound hw hr hA1 len
                have hst : Janus.Amd64.step (window pc) s = .ok s1 := by
                  rw [step_of_decode hdec]; exact hex
                have hrip1' : s1.rip = BitVec.ofNat 64 (base + (pc + len)) := by
                  rw [hrip1, hrip, rip_toNat hlt]
                  apply BitVec.eq_of_toNat_eq
                  simp only [BitVec.toNat_ofNat, Nat.mod_mod, Nat.add_assoc]
                obtain ⟨k, s', hs, hr', hrip'⟩ := ih (pc + len) A1 A' s1 h hr1 hrip1'
                refine ⟨k + 1, s', .step ?_ (stubAt_none ret _) ?_ hst hs, hr', hrip'⟩
                · rw [hrip, rip_toNat hlt, Program.exitAddr_withExit]; unfold OutCode at hret; omega
                · rw [hrip, rip_toNat hlt]; exact fetch_at ret pc hlt
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h

end KeccakX86


