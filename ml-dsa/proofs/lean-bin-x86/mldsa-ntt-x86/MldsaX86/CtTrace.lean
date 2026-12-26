/-
Binary-level constant-time leakage trace model and non-interference proofs over Janus Amd64.

Extends Janus Amd64 step execution with an architectural side-channel leakage trace recording:
1. the instruction pointer (rip) sequence,
2. every memory read and write address + width,
3. every shift/rotate count operand, and
4. every branch target / conditional branch decision.

Proves binary-level constant-time non-interference for all 6 compiled RustCrypto ML-DSA ELF kernels:
- butterfly_ct_trace (mldsa_butterfly)
- high_bits_44_ct_trace, high_bits_6587_ct_trace, high_bits_ct_trace
- use_hint_44_ct_trace, use_hint_6587_ct_trace, use_hint_ct_trace
- mod_plus_minus_ct_trace (mldsa_mod_plus_minus)
-/
import MldsaX86.Main
import MldsaX86.HighBits
import MldsaX86.UseHint
import MldsaX86.ModPlusMinus

namespace MldsaX86
open Janus.Amd64
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Architectural leakage trace model over Janus Amd64 -/

/-- A single architectural memory access observed on the address bus. -/
inductive MemAccess where
  | read (addr size : Nat)
  | write (addr size : Nat)
deriving Repr, DecidableEq, Inhabited

/-- Architectural side-channel observation emitted by one executed x86-64 instruction. -/
structure StepObs where
  rip : Nat
  mem : List MemAccess
  shiftCount : Option Nat
  branchTarget : Option Nat
deriving Repr, DecidableEq, Inhabited

def locReadMem (s : State) (next : W64) (w : Nat) : Loc → List MemAccess
  | .mem a => [.read (ea s next a).toNat (w / 8)]
  | _ => []

def locWriteMem (s : State) (next : W64) (w : Nat) : Loc → List MemAccess
  | .mem a => [.write (ea s next a).toNat (w / 8)]
  | _ => []

def srcReadMem (s : State) (next : W64) (w : Nat) : Src → List MemAccess
  | .loc l => locReadMem s next w l
  | .imm _ => []

/-- Architectural leakage observation of executing instruction i of length len from state s. -/
def instrObs (s : State) (len : Nat) (i : Instr) : StepObs :=
  let pc := s.rip.toNat
  let next := BitVec.ofNat 64 ((pc + len) % 2 ^ 64)
  match i with
  | .alu .cmp w dst src =>
    { rip := pc, mem := srcReadMem s next w src ++ locReadMem s next w dst,
      shiftCount := none, branchTarget := none }
  | .alu _ w dst src =>
    { rip := pc, mem := srcReadMem s next w src ++ locReadMem s next w dst ++ locWriteMem s next w dst,
      shiftCount := none, branchTarget := none }
  | .test w a b =>
    { rip := pc, mem := srcReadMem s next w b ++ locReadMem s next w a,
      shiftCount := none, branchTarget := none }
  | .mov w dst src =>
    { rip := pc, mem := srcReadMem s next w src ++ locWriteMem s next w dst,
      shiftCount := none, branchTarget := none }
  | .movx _ _ sw _ src =>
    { rip := pc, mem := locReadMem s next sw src,
      shiftCount := none, branchTarget := none }
  | .lea _ _ _ =>
    { rip := pc, mem := [], shiftCount := none, branchTarget := none }
  | .unary _ w dst =>
    { rip := pc, mem := locReadMem s next w dst ++ locWriteMem s next w dst,
      shiftCount := none, branchTarget := none }
  | .imul w _ a b =>
    { rip := pc, mem := locReadMem s next w a ++ srcReadMem s next w b,
      shiftCount := none, branchTarget := none }
  | .shift _ w dst count =>
    let cntVal := match count with
      | .imm v => v % (if w = 64 then 64 else 32)
      | .loc (.reg r) => (s.getReg 8 r).toNat % (if w = 64 then 64 else 32)
      | _ => 0
    { rip := pc, mem := srcReadMem s next 8 count ++ locReadMem s next w dst ++ locWriteMem s next w dst,
      shiftCount := some cntVal, branchTarget := none }
  | .setcc _ dst =>
    { rip := pc, mem := locWriteMem s next 8 dst, shiftCount := none, branchTarget := none }
  | .cmov _ w _ src =>
    { rip := pc, mem := locReadMem s next w src, shiftCount := none, branchTarget := none }
  | .jcc cc rel =>
    let taken := match condition cc s.flags with | some true => true | _ => false
    let tgt := if taken then (next.toNat + rel) % 2 ^ 64 else next.toNat
    { rip := pc, mem := [], shiftCount := none, branchTarget := some tgt }
  | .jmp rel =>
    { rip := pc, mem := [], shiftCount := none, branchTarget := some ((next.toNat + rel) % 2 ^ 64) }
  | .ret _ =>
    let sp := (s.regs 4).toNat
    { rip := pc, mem := [.read sp 8], shiftCount := none,
      branchTarget := some (s.mem.readLE sp 8) }
  | _ =>
    { rip := pc, mem := [], shiftCount := none, branchTarget := none }

/-- Instrumented Janus Amd64 execution returning both the architectural leakage trace and final state. -/
def traceRun (p : Program) : Nat → State → Except Fault (List StepObs × State)
  | 0, _ => .error .outOfFuel
  | n + 1, s =>
    if s.rip.toNat = p.exitAddr then .ok ([], s) else
    match p.stubAt s.rip.toNat with
    | some _ => .ok ([], s)
    | none =>
      match p.fetch s.rip.toNat with
      | none => .error (.noCode s.rip.toNat)
      | some w =>
        match decode w with
        | none => .error (.undecodable s.rip.toNat w)
        | some (i, len) =>
          match exec i len s with
          | .error e => .error e
          | .ok s' =>
            match traceRun p n s' with
            | .error e => .error e
            | .ok (tr, sf) => .ok (instrObs s len i :: tr, sf)

/-- Exact soundness link: whenever p.run returns .ok (.returned sf), traceRun terminates with sf. -/
theorem traceRun_sound {p : Program} {n : Nat} {s sf : State}
    (h : p.run n s = .ok (.returned sf)) :
    ∃ tr, traceRun p n s = .ok (tr, sf) := by
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    rw [Program.run_succ] at h
    unfold traceRun
    by_cases hx : s.rip.toNat = p.exitAddr
    · simp only [hx, ite_true] at h ⊢
      injection h with ho; injection ho with hs; subst hs
      exact ⟨[], rfl⟩
    · simp only [hx, ite_false] at h ⊢
      cases hst : p.stubAt s.rip.toNat with
      | some st => simp [hst] at h
      | none =>
        simp only [hst] at h ⊢
        cases hf : p.fetch s.rip.toNat with
        | none => simp [hf] at h
        | some w =>
          simp only [hf] at h ⊢
          unfold Janus.Amd64.step at h
          cases hd : decode w with
          | none => simp [hd, Except.bind] at h
          | some il =>
            rcases il with ⟨i, len⟩
            simp only [hd] at h ⊢
            cases he : exec i len s with
            | error e => simp [he, Except.bind] at h
            | ok s' =>
              simp only [he, Except.bind] at h ⊢
              obtain ⟨tr, htr⟩ := ih h
              rw [htr]
              exact ⟨instrObs s len i :: tr, rfl⟩

/-! ## Generic straight-line trace extraction & CT classification -/

private theorem trace_step_of_run {n b off len : Nat} {w : List Nat} {i : Instr} {s sf : State}
    (hbpos : 0 < b) (hb : b + off < 2 ^ 64)
    (hfetch : program.fetch (b + off) = some w)
    (hdec : decode w = some (i, len))
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hrun : program.run (n + 1) s = .ok (.returned sf)) :
    ∃ s' tr,
      exec i len s = .ok s' ∧
      program.run n s' = .ok (.returned sf) ∧
      traceRun program (n + 1) s = .ok (instrObs s len i :: tr, sf) ∧
      traceRun program n s' = .ok (tr, sf) := by
  have hpc : s.rip.toNat = b + off := by rw [hrip]; exact rip_toNat_gen hb
  have hx : b + off ≠ program.exitAddr := by simp only [program]; omega
  rw [Program.run_succ] at hrun
  simp only [hpc, hx, ite_false, stub_none, hfetch, Janus.Amd64.step, hdec] at hrun
  cases he : exec i len s with
  | error e => simp [he, Except.bind] at hrun
  | ok s' =>
    simp only [he, Except.bind] at hrun
    obtain ⟨tr, htr⟩ := traceRun_sound hrun
    refine ⟨s', tr, rfl, hrun, ?_, htr⟩
    unfold traceRun
    simp only [hpc, hx, ite_false, stub_none, hfetch, hdec, he, htr]

private def instrWritesReg (i : Instr) (r : Nat) : Bool :=
  match i with
  | .alu .cmp _ _ _ => false
  | .alu _ _ (.reg d) _ => d == r
  | .alu _ _ (.high d) _ => d == r
  | .alu _ _ (.mem _) _ => false
  | .test _ _ _ => false
  | .mov _ (.reg d) _ => d == r
  | .mov _ (.high d) _ => d == r
  | .mov _ (.mem _) _ => false
  | .movx _ _ _ d _ => d == r
  | .lea _ d _ => d == r
  | .unary _ _ (.reg d) => d == r
  | .unary _ _ (.high d) => d == r
  | .unary _ _ (.mem _) => false
  | .imul _ d _ _ => d == r
  | .shift _ _ (.reg d) _ => d == r
  | .shift _ _ (.high d) _ => d == r
  | .shift _ _ (.mem _) _ => false
  | .setcc _ (.reg d) => d == r
  | .setcc _ (.high d) => d == r
  | .setcc _ (.mem _) => false
  | .cmov _ _ d _ => d == r
  | _ => true

private theorem putReg_regs_ne (s : State) (w d r : Nat) (v : BitVec w) (hne : d ≠ r) :
    (s.putReg w d v).regs r = s.regs r := by
  simp only [State.putReg, State.setReg]
  split <;> simp [Ne.symm hne]

@[simp] private theorem putReg_mem (s : State) (w d : Nat) (v : BitVec w) :
    (s.putReg w d v).mem = s.mem := by
  simp only [State.putReg, State.setReg]; split <;> rfl

/-- Public-address constant-time instruction classifier:
every instruction accepted by isPublicCT has:
- no conditional or indirect branch,
- immediate shift counts only,
- memory accesses ONLY at fixed public offsets from rcx (P + 0, P + 4) or rsp red-zone (SP - 1, SP - 2). -/
private def isPublicAddrP (allowP : Bool) (a : Addr) : Bool :=
  allowP && a.index == none && a.scale == 0 && !a.rip && !a.fs &&
  a.base == some 1 && (a.disp == 0 || a.disp == 4)

private def isPublicAddr (allowP : Bool) (a : Addr) : Bool :=
  a.index == none && a.scale == 0 && !a.rip && !a.fs &&
  ((allowP && a.base == some 1 && (a.disp == 0 || a.disp == 4)) ||
   (a.base == some 4 && (a.disp == 0xffffffffffffffff || a.disp == 0xfffffffffffffffe)))

private theorem isPublicAddr_of_P {allowP : Bool} {a : Addr} (h : isPublicAddrP allowP a = true) :
    isPublicAddr allowP a = true := by
  rcases a with ⟨base, idx, sc, disp, rip, fs⟩
  simp only [isPublicAddrP, isPublicAddr, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, Or.inl ⟨⟨h1, h6⟩, h7⟩⟩

private def isPublicCT (allowP : Bool) : Instr → Bool
  | .alu _ _ (.reg _) (.imm _) => true
  | .alu _ _ (.reg _) (.loc (.reg _)) => true
  | .test _ (.reg _) (.imm _) => true
  | .test _ (.reg _) (.loc (.reg _)) => true
  | .mov _ (.reg _) (.imm _) => true
  | .mov _ (.reg _) (.loc (.reg _)) => true
  | .mov 32 (.mem a) (.loc (.reg _)) => isPublicAddrP allowP a
  | .mov 8 (.mem a) (.imm _) => isPublicAddr allowP a
  | .movx _ _ _ _ (.reg _) => true
  | .movx _ _ 8 _ (.mem a) => isPublicAddr allowP a
  | .lea _ _ _ => true
  | .unary _ _ (.reg _) => true
  | .imul _ _ (.reg _) (.imm _) => true
  | .imul _ _ (.reg _) (.loc (.reg _)) => true
  | .shift _ _ (.reg _) (.imm _) => true
  | .setcc _ (.mem a) => isPublicAddr allowP a
  | .cmov _ _ _ (.reg _) => true
  | _ => false

/-- Compute the exact public address (from P or SP) for a validated public Addr. -/
private def evalPublicAddr (P SP : Nat) (a : Addr) : Nat :=
  if a.base == some 1 then P + a.disp
  else if a.disp == 0xffffffffffffffff then SP - 1
  else SP - 2

private theorem ea_public_eq {s : State} {next : W64} {allowP : Bool} {P SP : Nat} {a : Addr}
    (ha : isPublicAddr allowP a = true)
    (hP : allowP = true → s.regs 1 = BitVec.ofNat 64 P)
    (hSP : s.regs 4 = BitVec.ofNat 64 SP)
    (hPb : allowP = true → P + 8 ≤ 2 ^ 48)
    (hSPge : 2 ≤ SP) (hSPb : SP + 8 ≤ 2 ^ 48) :
    (ea s next a).toNat = evalPublicAddr P SP a := by
  rcases a with ⟨base, idx, sc, disp, rip, fs⟩
  simp only [isPublicAddr, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at ha
  obtain ⟨⟨⟨⟨rfl, rfl⟩, hrip⟩, hfs⟩, hcase⟩ := ha
  simp only [ea, eaOff, hfs, hrip, Bool.false_eq_true, ite_false]
  rcases hcase with ⟨⟨hallow, rfl⟩, hdisp⟩ | ⟨rfl, hdisp⟩
  · have hPeq := hP hallow
    have hPbd := hPb hallow
    have hPmod : (BitVec.ofNat 64 P).toNat = P := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    simp only [evalPublicAddr, beq_self_eq_true, ite_true, hPeq]
    rcases hdisp with rfl | rfl
    · change (BitVec.ofNat 64 P + 0#64 + 0#64).toNat = P + 0
      rw [BitVec.add_zero, BitVec.add_zero, hPmod, Nat.add_zero]
    · change (BitVec.ofNat 64 P + 0#64 + BitVec.ofNat 64 4).toNat = P + 4
      rw [BitVec.add_zero, BitVec.toNat_add, hPmod, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
  · simp only [evalPublicAddr, hSP, show (some 4 == some 1) = false from rfl, ite_false]
    rcases hdisp with rfl | rfl
    · simp only [beq_self_eq_true, ite_true]
      change (BitVec.ofNat 64 SP + 0#64 + BitVec.ofNat 64 0xffffffffffffffff).toNat = SP - 1
      rw [BitVec.add_zero]; exact sp_add_neg1 hSPge (by omega)
    · simp only [show (0xfffffffffffffffe == 0xffffffffffffffff) = false from rfl, ite_false]
      change (BitVec.ofNat 64 SP + 0#64 + BitVec.ofNat 64 0xfffffffffffffffe).toNat = SP - 2
      rw [BitVec.add_zero]; exact sp_add_neg2 hSPge (by omega)

/-- Static public-only observation for any isPublicCT instruction (depends ONLY on pc, P, SP, i). -/
private def staticPublicObs (pc P SP : Nat) : Instr → StepObs
  | .shift _ w _ (.imm v) =>
    { rip := pc, mem := [], shiftCount := some (v % (if w = 64 then 64 else 32)), branchTarget := none }
  | .mov w (.mem a) _ =>
    { rip := pc, mem := [.write (evalPublicAddr P SP a) (w / 8)], shiftCount := none, branchTarget := none }
  | .movx _ _ sw _ (.mem a) =>
    { rip := pc, mem := [.read (evalPublicAddr P SP a) (sw / 8)], shiftCount := none, branchTarget := none }
  | .setcc _ (.mem a) =>
    { rip := pc, mem := [.write (evalPublicAddr P SP a) 1], shiftCount := none, branchTarget := none }
  | _ =>
    { rip := pc, mem := [], shiftCount := none, branchTarget := none }

private theorem instrObs_eq_staticPublic {s : State} {b off len P SP : Nat} {allowP : Bool} {i : Instr}
    (hb : b + off < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hP : allowP = true → s.regs 1 = BitVec.ofNat 64 P)
    (hSP : s.regs 4 = BitVec.ofNat 64 SP)
    (hPb : allowP = true → P + 8 ≤ 2 ^ 48)
    (hSPge : 2 ≤ SP) (hSPb : SP + 8 ≤ 2 ^ 48)
    (hct : isPublicCT allowP i = true) :
    instrObs s len i = staticPublicObs (b + off) P SP i := by
  have hpc : s.rip.toNat = b + off := by rw [hrip]; exact rip_toNat_gen hb
  cases i with
  | alu op w dst src =>
    cases op <;> cases dst <;> cases src <;> simp [isPublicCT] at hct
    all_goals try (rename_i l; cases l <;> simp [isPublicCT] at hct)
    all_goals simp [instrObs, staticPublicObs, hpc, locReadMem, locWriteMem, srcReadMem]
  | test w a bsrc =>
    cases a <;> cases bsrc <;> simp [isPublicCT] at hct
    all_goals try (rename_i l; cases l <;> simp [isPublicCT] at hct)
    all_goals simp [instrObs, staticPublicObs, hpc, locReadMem, srcReadMem]
  | mov w dst src =>
    cases dst with
    | reg d =>
      cases src with
      | imm v => simp [instrObs, staticPublicObs, hpc, locWriteMem, srcReadMem]
      | loc l => cases l <;> simp [isPublicCT] at hct; simp [instrObs, staticPublicObs, hpc, locReadMem, locWriteMem, srcReadMem]
    | high _ => simp [isPublicCT] at hct
    | mem a =>
      cases src with
      | imm v =>
        by_cases hw : w = 8
        · subst hw
          have hea := ea_public_eq (next := BitVec.ofNat 64 ((b + off + len) % 2 ^ 64)) hct hP hSP hPb hSPge hSPb
          simp [instrObs, staticPublicObs, hpc, locWriteMem, srcReadMem, hea]
        · unfold isPublicCT at hct; split at hct <;> simp_all
      | loc l =>
        cases l with
        | reg r =>
          by_cases hw : w = 32
          · subst hw
            have hea := ea_public_eq (next := BitVec.ofNat 64 ((b + off + len) % 2 ^ 64)) (isPublicAddr_of_P hct) hP hSP hPb hSPge hSPb
            simp [instrObs, staticPublicObs, hpc, locReadMem, locWriteMem, srcReadMem, hea]
          · unfold isPublicCT at hct; split at hct <;> simp_all
        | _ => simp [isPublicCT] at hct
  | movx signed dw sw dst src =>
    cases src with
    | reg r => simp [instrObs, staticPublicObs, hpc, locReadMem]
    | high _ => simp [isPublicCT] at hct
    | mem a =>
      by_cases hsw : sw = 8
      · subst hsw
        have hea := ea_public_eq (next := BitVec.ofNat 64 ((b + off + len) % 2 ^ 64)) hct hP hSP hPb hSPge hSPb
        simp [instrObs, staticPublicObs, hpc, locReadMem, hea]
      · unfold isPublicCT at hct; split at hct <;> simp_all
  | lea _ _ _ => simp [instrObs, staticPublicObs, hpc]
  | unary _ _ dst =>
    cases dst <;> simp [isPublicCT] at hct
    simp [instrObs, staticPublicObs, hpc, locReadMem, locWriteMem]
  | imul _ _ a bsrc =>
    cases a <;> cases bsrc <;> simp [isPublicCT] at hct
    all_goals try (rename_i l; cases l <;> simp [isPublicCT] at hct)
    all_goals simp [instrObs, staticPublicObs, hpc, locReadMem, srcReadMem]
  | shift _ _ dst cnt =>
    cases dst <;> cases cnt <;> simp [isPublicCT] at hct
    simp [instrObs, staticPublicObs, hpc, locReadMem, locWriteMem, srcReadMem]
  | setcc _ dst =>
    cases dst <;> simp [isPublicCT] at hct
    rename_i a
    have hea := ea_public_eq (next := BitVec.ofNat 64 ((b + off + len) % 2 ^ 64)) hct hP hSP hPb hSPge hSPb
    simp [instrObs, staticPublicObs, hpc, locWriteMem, hea]
  | cmov _ _ _ src =>
    cases src <;> simp [isPublicCT] at hct
    simp [instrObs, staticPublicObs, hpc, locReadMem]
  | _ => simp [isPublicCT] at hct

/-- Every isPublicCT instruction advances rip to b + (off + len), preserves non-target registers,
and preserves the return address at [SP, SP + 8). -/
private theorem exec_publicCT_step {s s' : State} {b off len P SP : Nat} {allowP : Bool} {i : Instr}
    (hb : b + (off + len) < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hP : allowP = true → s.regs 1 = BitVec.ofNat 64 P)
    (hSP : s.regs 4 = BitVec.ofNat 64 SP)
    (hPb : allowP = true → P + 8 ≤ 2 ^ 48)
    (hdisj : allowP = true → (P + 8 ≤ SP ∨ SP + 8 ≤ P))
    (hSPge : 2 ≤ SP) (hSPb : SP + 8 ≤ 2 ^ 48)
    (hra : s.mem.readLE SP 8 = 0)
    (hct : isPublicCT allowP i = true)
    (he : exec i len s = .ok s') :
    s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧
    (∀ r, instrWritesReg i r = false → s'.regs r = s.regs r) ∧
    s'.mem.readLE SP 8 = 0 := by
  have hpc : s.rip.toNat = b + off := by rw [hrip]; exact rip_toNat_gen (by omega)
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (b + (off + len)) := by
    rw [hpc, Nat.add_assoc, Nat.mod_eq_of_lt hb]
  have hstore_ra : ∀ (a : Addr) (sz v : Nat) (m : Memory),
      isPublicAddr allowP a = true → (sz = 1 ∨ (allowP = true ∧ a.base = some 1 ∧ sz = 4)) →
      store s.mem (ea s (BitVec.ofNat 64 (b + (off + len))) a).toNat sz v = .ok m →
      m.readLE SP 8 = 0 := by
    intro a sz v m ha hsz hst
    have hea := ea_public_eq (next := BitVec.ofNat 64 (b + (off + len))) ha hP hSP hPb hSPge hSPb
    rw [hea] at hst
    simp only [store] at hst
    split at hst
    · split at hst
      · have hm := Except.ok.inj hst; subst hm
        apply Eq.trans (readLE_writeLE_of_disjoint _ _ _) hra
        rcases a with ⟨base, idx, sc, disp, rip, fs⟩
        simp only [isPublicAddr, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ha
        rcases ha.2 with ⟨⟨hallow, rfl⟩, hdisp⟩ | ⟨rfl, hdisp⟩
        · have hd := hdisj hallow
          simp only [evalPublicAddr, beq_self_eq_true, ite_true]
          rcases hdisp with rfl | rfl <;> rcases hsz with rfl | ⟨_, _, rfl⟩ <;> omega
        · simp only [evalPublicAddr, show (some 4 == some 1) = false from rfl, Bool.false_eq_true, ite_false]
          rcases hsz with rfl | ⟨_, hne, _⟩
          · rcases hdisp with rfl | rfl
            · simp only [beq_self_eq_true, ite_true]; omega
            · simp only [show (0xfffffffffffffffe == 0xffffffffffffffff) = false from rfl, Bool.false_eq_true, ite_false]; omega
          · cases hne
      · cases hst
    · cases hst
  cases i with
  | alu op w dst src =>
    cases dst <;> simp [isPublicCT] at hct
    rename_i d
    simp only [exec, execAlu, hnext] at he
    split at he; · cases he
    split at he; · cases he
    split at he; · cases he
    split at he
    · injection he with hs; subst hs; exact ⟨rfl, fun _ _ => rfl, hra⟩
    · rename_i hnc
      simp only [writeLoc] at he; injection he with hs; subst hs
      refine ⟨rfl, fun r hr => ?_, by simp [State.setRip, State.setFlags, hra]⟩
      simp only [State.setRip, State.setFlags]
      apply putReg_regs_ne
      cases op <;> (try exact absurd rfl hnc) <;> simp [instrWritesReg] at hr <;> exact hr
  | test w a bsrc =>
    cases a <;> simp [isPublicCT] at hct
    simp only [exec, readLoc, hnext] at he
    split at he; · cases he
    injection he with hs; subst hs
    exact ⟨rfl, fun _ _ => rfl, hra⟩
  | mov w dst src =>
    cases dst with
    | reg d =>
      simp only [exec, hnext] at he
      split at he; · cases he
      simp only [writeLoc] at he; injection he with hs; subst hs
      refine ⟨rfl, fun r hr => ?_, by simp [State.setRip, hra]⟩
      simp only [instrWritesReg, beq_eq_false_iff_ne] at hr
      simp only [State.setRip]; exact putReg_regs_ne s w d r _ hr
    | high _ => simp [isPublicCT] at hct
    | mem a =>
      simp only [exec, writeLoc, hnext] at he
      split at he; · cases he
      split at he
      · rename_i hst
        injection he with hs; subst hs
        split at hst
        · rename_i m hm
          have hseq := Except.ok.inj hst; subst hseq
          refine ⟨rfl, fun _ _ => rfl, ?_⟩
          cases src with
          | imm _ =>
            by_cases hw : w = 8
            · subst hw; exact hstore_ra a 1 _ m hct (Or.inl rfl) hm
            · unfold isPublicCT at hct; split at hct <;> simp_all
          | loc l =>
            cases l with
            | reg _ =>
              by_cases hw : w = 32
              · subst hw
                have hp := hct
                rcases a with ⟨base, idx, sc, disp, rip, fs⟩
                simp only [isPublicCT, isPublicAddrP, Bool.and_eq_true, beq_iff_eq] at hp
                obtain ⟨⟨⟨⟨⟨⟨hallow, _⟩, _⟩, _⟩, _⟩, rfl⟩, _⟩ := hp
                exact hstore_ra _ 4 _ m (isPublicAddr_of_P hct) (Or.inr ⟨hallow, rfl, rfl⟩) hm
              · unfold isPublicCT at hct; split at hct <;> simp_all
            | _ => simp [isPublicCT] at hct
        · cases hst
      · cases he
  | movx signed dw sw dst src =>
    simp only [exec, hnext] at he
    split at he; · cases he
    injection he with hs; subst hs
    refine ⟨rfl, fun r hr => ?_, by simp [State.setRip, hra]⟩
    simp only [instrWritesReg, beq_eq_false_iff_ne] at hr
    simp only [State.setRip]; exact putReg_regs_ne s dw dst r _ hr
  | lea w dst a =>
    simp only [exec, hnext] at he
    injection he with hs; subst hs
    refine ⟨rfl, fun r hr => ?_, by simp [State.setRip, hra]⟩
    simp only [instrWritesReg, beq_eq_false_iff_ne] at hr
    simp only [State.setRip]; exact putReg_regs_ne s w dst r _ hr
  | unary op w dst =>
    cases dst <;> simp [isPublicCT] at hct
    rename_i d
    simp only [exec, execUnary, readLocRW, writeLoc, hnext] at he
    injection he with hs; subst hs
    refine ⟨rfl, fun r hr => ?_, by simp [State.setRip, State.setFlags, hra]⟩
    simp only [instrWritesReg, beq_eq_false_iff_ne] at hr
    simp only [State.setRip, State.setFlags]; exact putReg_regs_ne s w d r _ hr
  | imul w dst a bsrc =>
    cases a <;> simp [isPublicCT] at hct
    simp only [exec, execImul, readLoc, hnext] at he
    split at he; · cases he
    injection he with hs; subst hs
    refine ⟨rfl, fun r hr => ?_, by simp [State.setRip, State.setFlags, hra]⟩
    simp only [instrWritesReg, beq_eq_false_iff_ne] at hr
    simp only [State.setRip, State.setFlags]; exact putReg_regs_ne s w dst r _ hr
  | shift op w dst count =>
    cases dst <;> simp [isPublicCT] at hct
    rename_i d
    simp only [exec, execShift, hnext] at he
    split at he; · cases he
    simp only [readLocRW, writeLoc] at he
    by_cases hw64 : w = 64 <;> simp only [hw64, ite_true, ite_false] at he <;>
      (split at he <;>
       (injection he with hs; subst hs;
        refine ⟨rfl, fun r hr => ?_, by simp [State.setRip, State.setFlags, hra]⟩;
        simp only [instrWritesReg, beq_eq_false_iff_ne] at hr;
        simp only [State.setRip, State.setFlags]; exact putReg_regs_ne s w d r _ hr))
  | setcc cc dst =>
    cases dst <;> simp [isPublicCT] at hct
    rename_i a
    simp only [exec, writeLoc, hnext] at he
    split at he; · cases he
    split at he
    · rename_i hst
      injection he with hs; subst hs
      split at hst
      · rename_i m hm
        have hseq := Except.ok.inj hst; subst hseq
        exact ⟨rfl, fun _ _ => rfl, hstore_ra a 1 _ m hct (Or.inl rfl) hm⟩
      · cases hst
    · cases he
  | cmov cc w dst src =>
    cases src <;> simp [isPublicCT] at hct
    simp only [exec, readLoc, hnext] at he
    split at he; · cases he
    injection he with hs; subst hs
    refine ⟨rfl, fun r hr => ?_, by simp [State.setRip, hra]⟩
    simp only [instrWritesReg, beq_eq_false_iff_ne] at hr
    simp only [State.setRip]; exact putReg_regs_ne s w dst r _ hr
  | _ => simp [isPublicCT] at hct

/-! ## Unified static trace walker & all 6 headline CT non-interference theorems -/

def walkPublicTrace (allowP : Bool) (b : Nat) (code : List Nat) (P SP : Nat) :
    Nat → Nat → Option (List StepObs)
  | 0, _ => none
  | fuel + 1, off =>
    match decode ((code.drop off).take 15) with
    | some (.ret 0, 1) =>
      some [{ rip := b + off, mem := [.read SP 8], shiftCount := none, branchTarget := some 0 }]
    | some (i, len) =>
      if isPublicCT allowP i && !instrWritesReg i 4 && (!allowP || !instrWritesReg i 1) then
        match walkPublicTrace allowP b code P SP fuel (off + len) with
        | some rest => some (staticPublicObs (b + off) P SP i :: rest)
        | none => none
      else none
    | none => none

private theorem trace_ret_exit {b off SP : Nat} {w : List Nat} {s sf : State}
    (hbpos : 0 < b) (hb : b + off < 2 ^ 64)
    (hfetch : program.fetch (b + off) = some w)
    (hdec : decode w = some (.ret 0, 1))
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hSP : s.regs 4 = BitVec.ofNat 64 SP)
    (hSPbound : SP < 2 ^ 64)
    (hra : s.mem.readLE SP 8 = 0)
    (hrun : program.run 2 s = .ok (.returned sf)) :
    traceRun program 2 s = .ok ([{ rip := b + off, mem := [.read SP 8], shiftCount := none, branchTarget := some 0 }], sf) := by
  obtain ⟨s', tr, he, hrun1, htr2, htr1⟩ := trace_step_of_run hbpos hb hfetch hdec hrip hrun
  have hSPmod : (s.regs 4).toNat = SP := by rw [hSP, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hSPbound
  have hobs : instrObs s 1 (.ret 0) = { rip := b + off, mem := [.read SP 8], shiftCount := none, branchTarget := some 0 } := by
    simp only [instrObs, hrip, rip_toNat_gen hb, hSPmod, hra]
  have hs'rip : s'.rip.toNat = 0 := by
    simp only [exec, hSPmod] at he
    cases hl : load s.mem SP 8 with
    | error e => simp [hl] at he
    | ok v =>
      simp only [hl, branchTo] at he
      have hv : v = 0 := by
        simp only [load] at hl; split at hl
        · injection hl with h; rw [← h, hra]
        · cases hl
      subst hv
      have hlt : (BitVec.ofNat 64 0).toNat < 2 ^ 47 := by
        rw [show (BitVec.ofNat 64 0).toNat = 0 from rfl]; exact Nat.two_pow_pos 47
      simp only [hlt, ite_true] at he
      injection he with hs; subst hs; simp [State.setRip]
  have htr1_eq : tr = [] := by
    unfold traceRun at htr1
    simp only [hs'rip, program, ite_true] at htr1
    exact (congrArg Prod.fst (Except.ok.inj htr1)).symm
  rw [htr2, hobs, htr1_eq]

theorem walkPublicTrace_sound {allowP : Bool} {b P SP : Nat} {code : List Nat}
    (hbpos : 0 < b) (hb : b + code.length < 2 ^ 64)
    (hfetch : ∀ off, off < code.length → program.fetch (b + off) = some ((code.drop off).take 15))
    (hPb : allowP = true → P + 8 ≤ 2 ^ 48)
    (hdisj : allowP = true → (P + 8 ≤ SP ∨ SP + 8 ≤ P))
    (hSPge : 2 ≤ SP) (hSPb : SP + 8 ≤ 2 ^ 48)
    (fuel off : Nat) (tr : List StepObs)
    (hwalk : walkPublicTrace allowP b code P SP fuel off = some tr)
    (hoff : off < code.length)
    (s sf : State)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hP : allowP = true → s.regs 1 = BitVec.ofNat 64 P)
    (hSP : s.regs 4 = BitVec.ofNat 64 SP)
    (hra : s.mem.readLE SP 8 = 0)
    (hrun : program.run (tr.length + 1) s = .ok (.returned sf)) :
    traceRun program (tr.length + 1) s = .ok (tr, sf) := by
  induction fuel generalizing off tr s with
  | zero => simp [walkPublicTrace] at hwalk
  | succ fuel ih =>
    unfold walkPublicTrace at hwalk
    cases hdec : decode ((code.drop off).take 15) with
    | none => simp [hdec] at hwalk
    | some il =>
      rcases il with ⟨i, len⟩
      simp only [hdec] at hwalk
      by_cases hret : i = .ret 0 ∧ len = 1
      · rcases hret with ⟨rfl, rfl⟩
        simp only [] at hwalk
        injection hwalk with htr; subst htr
        exact trace_ret_exit hbpos (by omega) (hfetch off hoff) hdec hrip hSP (by omega) hra hrun
      · have hne : ¬ (i = .ret 0 ∧ len = 1) := hret
        have hstep : (if isPublicCT allowP i && !instrWritesReg i 4 && (!allowP || !instrWritesReg i 1) then
            match walkPublicTrace allowP b code P SP fuel (off + len) with
            | some rest => some (staticPublicObs (b + off) P SP i :: rest)
            | none => none
          else none) = some tr := by
          cases i with
          | ret pop =>
            cases pop with
            | zero =>
              cases len with
              | zero => exact hwalk
              | succ l' => cases l' with
                | zero => exact absurd ⟨rfl, rfl⟩ hne
                | succ _ => exact hwalk
            | succ _ => exact hwalk
          | _ => exact hwalk
        split at hstep
        · rename_i hcond
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hcond
          obtain ⟨⟨hct, hnw4⟩, hnw1⟩ := hcond
          cases hw : walkPublicTrace allowP b code P SP fuel (off + len) with
          | none => simp [hw] at hstep
          | some rest =>
            simp only [hw] at hstep; injection hstep with htr; subst htr
            have hnext_lt : off + len < code.length :=
              Nat.lt_of_not_ge fun hge => by
                have hdrop : code.drop (off + len) = [] := List.drop_eq_nil_of_le hge
                cases fuel with
                | zero => simp [walkPublicTrace] at hw
                | succ f' =>
                  unfold walkPublicTrace at hw; rw [hdrop] at hw
                  have : decode (([] : List Nat).take 15) = none := by decide
                  rw [this] at hw; cases hw
            obtain ⟨s', tr', he, hrun', htr_s, htr_s'⟩ :=
              trace_step_of_run hbpos (by omega) (hfetch off hoff) hdec hrip hrun
            obtain ⟨hrip', hregs', hra'⟩ :=
              exec_publicCT_step (by omega) hrip hP hSP hPb hdisj hSPge hSPb hra hct he
            have hP' : allowP = true → s'.regs 1 = BitVec.ofNat 64 P := fun ha => by
              rcases hnw1 with hfl | h1
              · simp [ha] at hfl
              · rw [hregs' 1 h1, hP ha]
            have hSP' : s'.regs 4 = BitVec.ofNat 64 SP := by rw [hregs' 4 hnw4, hSP]
            have hrec := ih (off + len) rest hw hnext_lt s' hrip' hP' hSP' hra' hrun'
            simp only [List.length_cons] at htr_s'
            rw [hrec] at htr_s'
            have h1 : rest = tr' := congrArg Prod.fst (Except.ok.inj htr_s')
            rw [htr_s, ← h1, instrObs_eq_staticPublic (by omega) hrip hP hSP hPb hSPge hSPb hct]
        · simp at hstep

private theorem walk_butterfly (P SP : Nat) :
    ∃ tr, walkPublicTrace true base_butterfly code_butterfly P SP 30 0 = some tr ∧ tr.length = 19 := ⟨_, rfl, rfl⟩

private theorem walk_highBits44 (SP : Nat) :
    ∃ tr, walkPublicTrace false base_highBits44 code_highBits44 0 SP 20 0 = some tr ∧ tr.length = 10 := ⟨_, rfl, rfl⟩

private theorem walk_highBits6587 (SP : Nat) :
    ∃ tr, walkPublicTrace false base_highBits6587 code_highBits6587 0 SP 20 0 = some tr ∧ tr.length = 9 := ⟨_, rfl, rfl⟩

private theorem walk_useHint44 (SP : Nat) :
    ∃ tr, walkPublicTrace false base_useHint44 code_useHint44 0 SP 40 0 = some tr ∧ tr.length = 27 := ⟨_, rfl, rfl⟩

private theorem walk_useHint6587 (SP : Nat) :
    ∃ tr, walkPublicTrace false base_useHint6587 code_useHint6587 0 SP 40 0 = some tr ∧ tr.length = 26 := ⟨_, rfl, rfl⟩

private theorem walk_modPlusMinus (SP : Nat) :
    ∃ tr, walkPublicTrace false base_modPlusMinus code_modPlusMinus 0 SP 30 0 = some tr ∧ tr.length = 18 := ⟨_, rfl, rfl⟩

/-- 1. Headline CT non-interference theorem for mldsa_butterfly. -/
theorem butterfly_ct_trace (s0 s0' : State) (u1 v1 z1 u2 v2 z2 : BitVec 32) (P SP : Nat)
    (hSPge : 2 ≤ SP)
    (hrip1 : s0.rip = BitVec.ofNat 64 base_butterfly)
    (hu1 : (s0.regs 7).truncate 32 = u1) (hv1 : (s0.regs 6).truncate 32 = v1) (hz1 : (s0.regs 2).truncate 32 = z1)
    (hP1 : s0.regs 1 = BitVec.ofNat 64 P) (hSP1 : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPacc1 : s0.mem.accessible P 8 true = true) (hSPacc1 : s0.mem.accessible SP 8 false = true)
    (hdisj : P + 8 ≤ SP ∨ SP + 8 ≤ P) (hra1 : s0.mem.readLE SP 8 = 0)
    (hrip2 : s0'.rip = BitVec.ofNat 64 base_butterfly)
    (hu2 : (s0'.regs 7).truncate 32 = u2) (hv2 : (s0'.regs 6).truncate 32 = v2) (hz2 : (s0'.regs 2).truncate 32 = z2)
    (hP2 : s0'.regs 1 = BitVec.ofNat 64 P) (hSP2 : s0'.regs 4 = BitVec.ofNat 64 SP)
    (hPacc2 : s0'.mem.accessible P 8 true = true) (hSPacc2 : s0'.mem.accessible SP 8 false = true)
    (hra2 : s0'.mem.readLE SP 8 = 0) :
    ∃ tr s1 s1', traceRun program 20 s0 = .ok (tr, s1) ∧ traceRun program 20 s0' = .ok (tr, s1') := by
  obtain ⟨s1, hrun1, _⟩ := mldsa_butterfly_correct s0 u1 v1 z1 P SP hrip1 hu1 hv1 hz1 hP1 hSP1 hPacc1 hSPacc1 hdisj hra1
  obtain ⟨s1', hrun2, _⟩ := mldsa_butterfly_correct s0' u2 v2 z2 P SP hrip2 hu2 hv2 hz2 hP2 hSP2 hPacc2 hSPacc2 hdisj hra2
  obtain ⟨tr, hwalk, hlen⟩ := walk_butterfly P SP
  have hPb := accessible_bound _ hPacc1
  have hSPb := accessible_bound _ hSPacc1
  have h1 := walkPublicTrace_sound (by decide) (by decide) (fun o ho => fetch_butterfly ho)
    (fun _ => hPb) (fun _ => hdisj) hSPge hSPb 30 0 tr hwalk (by decide)
    s0 s1 (by simpa using hrip1) (fun _ => hP1) hSP1 hra1 (by rw [hlen]; exact hrun1)
  have h2 := walkPublicTrace_sound (by decide) (by decide) (fun o ho => fetch_butterfly ho)
    (fun _ => hPb) (fun _ => hdisj) hSPge hSPb 30 0 tr hwalk (by decide)
    s0' s1' (by simpa using hrip2) (fun _ => hP2) hSP2 hra2 (by rw [hlen]; exact hrun2)
  rw [hlen] at h1 h2; exact ⟨tr, s1, s1', h1, h2⟩

/-- 2. Headline CT non-interference theorem for mldsa_high_bits_44. -/
theorem high_bits_44_ct_trace (s0 s0' : State) (x1 x2 : BitVec 32) (SP : Nat)
    (hSPge : 2 ≤ SP)
    (hrip1 : s0.rip = BitVec.ofNat 64 base_highBits44)
    (hx1 : (s0.regs 7).truncate 32 = x1) (hSP1 : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPacc1 : s0.mem.accessible SP 8 false = true) (hra1 : s0.mem.readLE SP 8 = 0)
    (hrip2 : s0'.rip = BitVec.ofNat 64 base_highBits44)
    (hx2 : (s0'.regs 7).truncate 32 = x2) (hSP2 : s0'.regs 4 = BitVec.ofNat 64 SP)
    (hSPacc2 : s0'.mem.accessible SP 8 false = true) (hra2 : s0'.mem.readLE SP 8 = 0) :
    ∃ tr s1 s1', traceRun program 11 s0 = .ok (tr, s1) ∧ traceRun program 11 s0' = .ok (tr, s1') := by
  obtain ⟨s1, hrun1, _⟩ := mldsa_high_bits_44_correct s0 x1 SP hrip1 hx1 hSP1 hSPacc1 hra1
  obtain ⟨s1', hrun2, _⟩ := mldsa_high_bits_44_correct s0' x2 SP hrip2 hx2 hSP2 hSPacc2 hra2
  obtain ⟨tr, hwalk, hlen⟩ := walk_highBits44 SP
  have hSPb := accessible_bound _ hSPacc1
  have h1 := walkPublicTrace_sound (by decide) (by decide) (fun o ho => fetch_highBits44 ho)
    (by simp) (by simp) hSPge hSPb 20 0 tr hwalk (by decide)
    s0 s1 (by simpa using hrip1) (by simp) hSP1 hra1 (by rw [hlen]; exact hrun1)
  have h2 := walkPublicTrace_sound (by decide) (by decide) (fun o ho => fetch_highBits44 ho)
    (by simp) (by simp) hSPge hSPb 20 0 tr hwalk (by decide)
    s0' s1' (by simpa using hrip2) (by simp) hSP2 hra2 (by rw [hlen]; exact hrun2)
  rw [hlen] at h1 h2; exact ⟨tr, s1, s1', h1, h2⟩

/-- 3. Headline CT non-interference theorem for mldsa_high_bits_6587. -/
theorem high_bits_6587_ct_trace (s0 s0' : State) (x1 x2 : BitVec 32) (SP : Nat)
    (hSPge : 2 ≤ SP)
    (hrip1 : s0.rip = BitVec.ofNat 64 base_highBits6587)
    (hx1 : (s0.regs 7).truncate 32 = x1) (hSP1 : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPacc1 : s0.mem.accessible SP 8 false = true) (hra1 : s0.mem.readLE SP 8 = 0)
    (hrip2 : s0'.rip = BitVec.ofNat 64 base_highBits6587)
    (hx2 : (s0'.regs 7).truncate 32 = x2) (hSP2 : s0'.regs 4 = BitVec.ofNat 64 SP)
    (hSPacc2 : s0'.mem.accessible SP 8 false = true) (hra2 : s0'.mem.readLE SP 8 = 0) :
    ∃ tr s1 s1', traceRun program 10 s0 = .ok (tr, s1) ∧ traceRun program 10 s0' = .ok (tr, s1') := by
  obtain ⟨s1, hrun1, _⟩ := mldsa_high_bits_6587_correct s0 x1 SP hrip1 hx1 hSP1 hSPacc1 hra1
  obtain ⟨s1', hrun2, _⟩ := mldsa_high_bits_6587_correct s0' x2 SP hrip2 hx2 hSP2 hSPacc2 hra2
  obtain ⟨tr, hwalk, hlen⟩ := walk_highBits6587 SP
  have hSPb := accessible_bound _ hSPacc1
  have h1 := walkPublicTrace_sound (by decide) (by decide) (fun o ho => fetch_highBits6587 ho)
    (by simp) (by simp) hSPge hSPb 20 0 tr hwalk (by decide)
    s0 s1 (by simpa using hrip1) (by simp) hSP1 hra1 (by rw [hlen]; exact hrun1)
  have h2 := walkPublicTrace_sound (by decide) (by decide) (fun o ho => fetch_highBits6587 ho)
    (by simp) (by simp) hSPge hSPb 20 0 tr hwalk (by decide)
    s0' s1' (by simpa using hrip2) (by simp) hSP2 hra2 (by rw [hlen]; exact hrun2)
  rw [hlen] at h1 h2; exact ⟨tr, s1, s1', h1, h2⟩

/-- Combined headline CT non-interference theorem for both HighBits kernels. -/
theorem high_bits_ct_trace :
    (∀ s0 s0' x1 x2 SP, 2 ≤ SP →
      s0.rip = BitVec.ofNat 64 base_highBits44 → (s0.regs 7).truncate 32 = x1 →
      s0.regs 4 = BitVec.ofNat 64 SP → s0.mem.accessible SP 8 false = true → s0.mem.readLE SP 8 = 0 →
      s0'.rip = BitVec.ofNat 64 base_highBits44 → (s0'.regs 7).truncate 32 = x2 →
      s0'.regs 4 = BitVec.ofNat 64 SP → s0'.mem.accessible SP 8 false = true → s0'.mem.readLE SP 8 = 0 →
      ∃ tr s1 s1', traceRun program 11 s0 = .ok (tr, s1) ∧ traceRun program 11 s0' = .ok (tr, s1')) ∧
    (∀ s0 s0' x1 x2 SP, 2 ≤ SP →
      s0.rip = BitVec.ofNat 64 base_highBits6587 → (s0.regs 7).truncate 32 = x1 →
      s0.regs 4 = BitVec.ofNat 64 SP → s0.mem.accessible SP 8 false = true → s0.mem.readLE SP 8 = 0 →
      s0'.rip = BitVec.ofNat 64 base_highBits6587 → (s0'.regs 7).truncate 32 = x2 →
      s0'.regs 4 = BitVec.ofNat 64 SP → s0'.mem.accessible SP 8 false = true → s0'.mem.readLE SP 8 = 0 →
      ∃ tr s1 s1', traceRun program 10 s0 = .ok (tr, s1) ∧ traceRun program 10 s0' = .ok (tr, s1')) :=
  ⟨high_bits_44_ct_trace, high_bits_6587_ct_trace⟩

/-- 4. Headline CT non-interference theorem for mldsa_use_hint_44. -/
theorem use_hint_44_ct_trace (s0 s0' : State) (h1 r1 h2 r2 : BitVec 32) (SP : Nat)
    (hSPge : 2 ≤ SP)
    (hrip1 : s0.rip = BitVec.ofNat 64 base_useHint44)
    (hh1 : (s0.regs 7).truncate 32 = h1) (hr1 : (s0.regs 6).truncate 32 = r1)
    (hSP1 : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPacc1 : s0.mem.accessible SP 8 false = true) (hra1 : s0.mem.readLE SP 8 = 0)
    (hrip2 : s0'.rip = BitVec.ofNat 64 base_useHint44)
    (hh2 : (s0'.regs 7).truncate 32 = h2) (hr2 : (s0'.regs 6).truncate 32 = r2)
    (hSP2 : s0'.regs 4 = BitVec.ofNat 64 SP)
    (hSPacc2 : s0'.mem.accessible SP 8 false = true) (hra2 : s0'.mem.readLE SP 8 = 0) :
    ∃ tr s1 s1', traceRun program 28 s0 = .ok (tr, s1) ∧ traceRun program 28 s0' = .ok (tr, s1') := by
  obtain ⟨s1, hrun1, _⟩ := mldsa_use_hint_44_correct s0 h1 r1 SP hrip1 hh1 hr1 hSP1 hSPacc1 hra1
  obtain ⟨s1', hrun2, _⟩ := mldsa_use_hint_44_correct s0' h2 r2 SP hrip2 hh2 hr2 hSP2 hSPacc2 hra2
  obtain ⟨tr, hwalk, hlen⟩ := walk_useHint44 SP
  have hSPb := accessible_bound _ hSPacc1
  have ht1 := walkPublicTrace_sound (by decide) (by decide) (fun o ho => fetch_useHint44 ho)
    (by simp) (by simp) hSPge hSPb 40 0 tr hwalk (by decide)
    s0 s1 (by simpa using hrip1) (by simp) hSP1 hra1 (by rw [hlen]; exact hrun1)
  have ht2 := walkPublicTrace_sound (by decide) (by decide) (fun o ho => fetch_useHint44 ho)
    (by simp) (by simp) hSPge hSPb 40 0 tr hwalk (by decide)
    s0' s1' (by simpa using hrip2) (by simp) hSP2 hra2 (by rw [hlen]; exact hrun2)
  rw [hlen] at ht1 ht2; exact ⟨tr, s1, s1', ht1, ht2⟩

/-- 5. Headline CT non-interference theorem for mldsa_use_hint_6587. -/
theorem use_hint_6587_ct_trace (s0 s0' : State) (h1 r1 h2 r2 : BitVec 32) (SP : Nat)
    (hSPge : 2 ≤ SP)
    (hrip1 : s0.rip = BitVec.ofNat 64 base_useHint6587)
    (hh1 : (s0.regs 7).truncate 32 = h1) (hr1 : (s0.regs 6).truncate 32 = r1)
    (hSP1 : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSPacc1 : s0.mem.accessible SP 8 false = true) (hra1 : s0.mem.readLE SP 8 = 0)
    (hrip2 : s0'.rip = BitVec.ofNat 64 base_useHint6587)
    (hh2 : (s0'.regs 7).truncate 32 = h2) (hr2 : (s0'.regs 6).truncate 32 = r2)
    (hSP2 : s0'.regs 4 = BitVec.ofNat 64 SP)
    (hSPacc2 : s0'.mem.accessible SP 8 false = true) (hra2 : s0'.mem.readLE SP 8 = 0) :
    ∃ tr s1 s1', traceRun program 27 s0 = .ok (tr, s1) ∧ traceRun program 27 s0' = .ok (tr, s1') := by
  obtain ⟨s1, hrun1, _⟩ := mldsa_use_hint_6587_correct s0 h1 r1 SP hrip1 hh1 hr1 hSP1 hSPacc1 hra1
  obtain ⟨s1', hrun2, _⟩ := mldsa_use_hint_6587_correct s0' h2 r2 SP hrip2 hh2 hr2 hSP2 hSPacc2 hra2
  obtain ⟨tr, hwalk, hlen⟩ := walk_useHint6587 SP
  have hSPb := accessible_bound _ hSPacc1
  have ht1 := walkPublicTrace_sound (by decide) (by decide) (fun o ho => fetch_useHint6587 ho)
    (by simp) (by simp) hSPge hSPb 40 0 tr hwalk (by decide)
    s0 s1 (by simpa using hrip1) (by simp) hSP1 hra1 (by rw [hlen]; exact hrun1)
  have ht2 := walkPublicTrace_sound (by decide) (by decide) (fun o ho => fetch_useHint6587 ho)
    (by simp) (by simp) hSPge hSPb 40 0 tr hwalk (by decide)
    s0' s1' (by simpa using hrip2) (by simp) hSP2 hra2 (by rw [hlen]; exact hrun2)
  rw [hlen] at ht1 ht2; exact ⟨tr, s1, s1', ht1, ht2⟩

/-- Combined headline CT non-interference theorem for both UseHint kernels. -/
theorem use_hint_ct_trace :
    (∀ s0 s0' h1 r1 h2 r2 SP, 2 ≤ SP →
      s0.rip = BitVec.ofNat 64 base_useHint44 → (s0.regs 7).truncate 32 = h1 →
      (s0.regs 6).truncate 32 = r1 → s0.regs 4 = BitVec.ofNat 64 SP →
      s0.mem.accessible SP 8 false = true → s0.mem.readLE SP 8 = 0 →
      s0'.rip = BitVec.ofNat 64 base_useHint44 → (s0'.regs 7).truncate 32 = h2 →
      (s0'.regs 6).truncate 32 = r2 → s0'.regs 4 = BitVec.ofNat 64 SP →
      s0'.mem.accessible SP 8 false = true → s0'.mem.readLE SP 8 = 0 →
      ∃ tr s1 s1', traceRun program 28 s0 = .ok (tr, s1) ∧ traceRun program 28 s0' = .ok (tr, s1')) ∧
    (∀ s0 s0' h1 r1 h2 r2 SP, 2 ≤ SP →
      s0.rip = BitVec.ofNat 64 base_useHint6587 → (s0.regs 7).truncate 32 = h1 →
      (s0.regs 6).truncate 32 = r1 → s0.regs 4 = BitVec.ofNat 64 SP →
      s0.mem.accessible SP 8 false = true → s0.mem.readLE SP 8 = 0 →
      s0'.rip = BitVec.ofNat 64 base_useHint6587 → (s0'.regs 7).truncate 32 = h2 →
      (s0'.regs 6).truncate 32 = r2 → s0'.regs 4 = BitVec.ofNat 64 SP →
      s0'.mem.accessible SP 8 false = true → s0'.mem.readLE SP 8 = 0 →
      ∃ tr s1 s1', traceRun program 27 s0 = .ok (tr, s1) ∧ traceRun program 27 s0' = .ok (tr, s1')) :=
  ⟨use_hint_44_ct_trace, use_hint_6587_ct_trace⟩

/-- 6. Headline CT non-interference theorem for mldsa_mod_plus_minus. -/
theorem mod_plus_minus_ct_trace (s0 s0' : State) (x1 x2 : BitVec 32) (SP : Nat)
    (hSPge : 2 ≤ SP)
    (hrip1 : s0.rip = BitVec.ofNat 64 base_modPlusMinus)
    (hx1 : (s0.regs 7).truncate 32 = x1) (hSP1 : s0.regs 4 = BitVec.ofNat 64 SP)
    (hRZ1 : s0.mem.accessible (SP - 2) 2 true = true)
    (hSPacc1 : s0.mem.accessible SP 8 false = true) (hra1 : s0.mem.readLE SP 8 = 0)
    (hrip2 : s0'.rip = BitVec.ofNat 64 base_modPlusMinus)
    (hx2 : (s0'.regs 7).truncate 32 = x2) (hSP2 : s0'.regs 4 = BitVec.ofNat 64 SP)
    (hRZ2 : s0'.mem.accessible (SP - 2) 2 true = true)
    (hSPacc2 : s0'.mem.accessible SP 8 false = true) (hra2 : s0'.mem.readLE SP 8 = 0) :
    ∃ tr s1 s1', traceRun program 19 s0 = .ok (tr, s1) ∧ traceRun program 19 s0' = .ok (tr, s1') := by
  obtain ⟨s1, hrun1, _⟩ := mldsa_mod_plus_minus_correct s0 x1 SP hrip1 hx1 hSP1 hSPge hRZ1 hSPacc1 hra1
  obtain ⟨s1', hrun2, _⟩ := mldsa_mod_plus_minus_correct s0' x2 SP hrip2 hx2 hSP2 hSPge hRZ2 hSPacc2 hra2
  obtain ⟨tr, hwalk, hlen⟩ := walk_modPlusMinus SP
  have hSPb := accessible_bound _ hSPacc1
  have h1 := walkPublicTrace_sound (by decide) (by decide) (fun o ho => fetch_modPlusMinus ho)
    (by simp) (by simp) hSPge hSPb 30 0 tr hwalk (by decide)
    s0 s1 (by simpa using hrip1) (by simp) hSP1 hra1 (by rw [hlen]; exact hrun1)
  have h2 := walkPublicTrace_sound (by decide) (by decide) (fun o ho => fetch_modPlusMinus ho)
    (by simp) (by simp) hSPge hSPb 30 0 tr hwalk (by decide)
    s0' s1' (by simpa using hrip2) (by simp) hSP2 hra2 (by rw [hlen]; exact hrun2)
  rw [hlen] at h1 h2; exact ⟨tr, s1, s1', h1, h2⟩

end MldsaX86

