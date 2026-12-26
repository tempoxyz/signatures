/-
Item 2: Binary-level constant-time non-interference proofs for all 3 compiled AWS-LC ML-DSA
x86-64 ELF kernels (`awslc_mldsa_butterfly`, `awslc_mldsa_high_bits_44`, `awslc_mldsa_high_bits_6587`),
over Janus Amd64 using `MldsaX86.traceRun`.

Proves that for any two pairs of secret inputs, executing each compiled GCC x86-64 ELF kernel
produces the exact same architectural side-channel trace (instruction pointer sequence, memory
read/write addresses and widths, shift counts, and branch targets).
-/
import AwslcMldsaX86.Proofs
import MldsaX86.CtTrace

namespace AwslcMldsaX86
open Janus.Amd64
open Janus.Arm64.Memory
open MldsaX86

private def awsPublicAddr (allowP : Bool) (a : Addr) : Bool :=
  a.index == none && a.scale == 0 && !a.rip && !a.fs &&
  (allowP && a.base == some 1 && (a.disp == 0 || a.disp == 4))

private def awsPublicCT (allowP : Bool) : Instr → Bool
  | .alu _ _ (.reg _) (.imm _) => true
  | .alu _ _ (.reg _) (.loc (.reg _)) => true
  | .mov _ (.reg _) (.imm _) => true
  | .mov _ (.reg _) (.loc (.reg _)) => true
  | .mov 32 (.mem a) (.loc (.reg _)) => awsPublicAddr allowP a
  | .movx _ _ _ _ (.reg _) => true
  | .lea _ _ _ => true
  | .unary _ _ (.reg _) => true
  | .imul _ _ (.reg _) (.imm _) => true
  | .imul _ _ (.reg _) (.loc (.reg _)) => true
  | .shift _ _ (.reg _) (.imm _) => true
  | _ => false

private def awsWritesReg (i : Instr) (r : Nat) : Bool :=
  match i with
  | .alu .cmp _ _ _ => false
  | .alu _ _ (.reg d) _ => d == r
  | .mov _ (.reg d) _ => d == r
  | .movx _ _ _ d _ => d == r
  | .lea _ d _ => d == r
  | .unary _ _ (.reg d) => d == r
  | .imul _ d _ _ => d == r
  | .shift _ _ (.reg d) _ => d == r
  | _ => false

private def awsStaticObs (pc P : Nat) : Instr → StepObs
  | .shift _ w _ (.imm v) =>
    { rip := pc, mem := [], shiftCount := some (v % (if w = 64 then 64 else 32)), branchTarget := none }
  | .mov w (.mem a) _ =>
    { rip := pc, mem := [.write (P + a.disp) (w / 8)], shiftCount := none, branchTarget := none }
  | _ =>
    { rip := pc, mem := [], shiftCount := none, branchTarget := none }

private def isRet0 (i : Instr) (len : Nat) : Bool :=
  match i, len with
  | .ret 0, 1 => true
  | _, _ => false

/-- Purely static CT checker (independent of `P, SP`): returns instruction count if every
instruction up to `ret 0` is straight-line public-only CT. -/
def awsCheckPublicCT (allowP : Bool) (code : List Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, off =>
    match decode ((code.drop off).take 15) with
    | none => none
    | some (i, len) =>
      if isRet0 i len then some 1
      else if awsPublicCT allowP i && !awsWritesReg i 4 && (!allowP || !awsWritesReg i 1) then
        (awsCheckPublicCT allowP code fuel (off + len)).map (· + 1)
      else none

/-- Static public-only trace walker for compiled AWS-LC ML-DSA ELF segments. -/
def awsWalkPublicTrace (allowP : Bool) (b : Nat) (code : List Nat) (P SP : Nat) :
    Nat → Nat → Option (List StepObs)
  | 0, _ => none
  | fuel + 1, off =>
    match decode ((code.drop off).take 15) with
    | none => none
    | some (i, len) =>
      if isRet0 i len then
        some [{ rip := b + off, mem := [.read SP 8], shiftCount := none, branchTarget := some 0 }]
      else if awsPublicCT allowP i && !awsWritesReg i 4 && (!allowP || !awsWritesReg i 1) then
        (awsWalkPublicTrace allowP b code P SP fuel (off + len)).map (awsStaticObs (b + off) P i :: ·)
      else none

private theorem awsWalk_of_check {allowP : Bool} {b P SP : Nat} {code : List Nat} :
    ∀ fuel off k, awsCheckPublicCT allowP code fuel off = some k →
      ∃ tr, awsWalkPublicTrace allowP b code P SP fuel off = some tr ∧ tr.length = k
  | 0, _, _, h => by cases h
  | fuel + 1, off, k, h => by
    unfold awsCheckPublicCT at h
    unfold awsWalkPublicTrace
    cases hd : decode ((code.drop off).take 15) with
    | none => rw [hd] at h; cases h
    | some il =>
      rw [hd] at h
      rcases il with ⟨i, len⟩
      dsimp only at h ⊢
      by_cases hret : isRet0 i len = true
      · simp only [hret, ite_true] at h ⊢
        injection h with hk; subst hk
        exact ⟨_, rfl, rfl⟩
      · simp only [hret, Bool.false_eq_true, ite_false] at h ⊢
        by_cases hct : (awsPublicCT allowP i && !awsWritesReg i 4 && (!allowP || !awsWritesReg i 1)) = true
        · simp only [hct, ite_true] at h ⊢
          cases hc : awsCheckPublicCT allowP code fuel (off + len) with
          | none => rw [hc] at h; cases h
          | some k' =>
            rw [hc] at h; injection h with hk; subst hk
            obtain ⟨rest, hrest, hlen⟩ := awsWalk_of_check fuel (off + len) k' hc
            rw [hrest]
            exact ⟨awsStaticObs (b + off) P i :: rest, rfl, by simp [hlen]⟩
        · simp only [hct] at h; cases h

private theorem aws_ea_eq {s : State} {next : W64} {allowP : Bool} {P : Nat} {a : Addr}
    (ha : awsPublicAddr allowP a = true)
    (hP : allowP = true → s.regs 1 = BitVec.ofNat 64 P)
    (hPb : allowP = true → P + 8 ≤ 2 ^ 48) :
    (ea s next a).toNat = P + a.disp := by
  rcases a with ⟨base, idx, sc, disp, rip, fs⟩
  simp only [awsPublicAddr, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at ha
  obtain ⟨⟨⟨⟨rfl, rfl⟩, hrip⟩, hfs⟩, ⟨⟨hallow, rfl⟩, hdisp⟩⟩ := ha
  have hPeq := hP hallow
  have hPbd := hPb hallow
  have hPmod : (BitVec.ofNat 64 P).toNat = P := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  simp only [ea, eaOff, hfs, hrip, Bool.false_eq_true, ite_false, hPeq]
  rcases hdisp with rfl | rfl
  · change (BitVec.ofNat 64 P + 0#64 + 0#64).toNat = P + 0
    rw [BitVec.add_zero, BitVec.add_zero, hPmod, Nat.add_zero]
  · change (BitVec.ofNat 64 P + 0#64 + BitVec.ofNat 64 4).toNat = P + 4
    rw [BitVec.add_zero, BitVec.toNat_add, hPmod, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)

private theorem aws_instrObs_eq {s : State} {b off len P : Nat} {allowP : Bool} {i : Instr}
    (hb : b + off < 2 ^ 64) (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hP : allowP = true → s.regs 1 = BitVec.ofNat 64 P)
    (hPb : allowP = true → P + 8 ≤ 2 ^ 48)
    (hct : awsPublicCT allowP i = true) :
    instrObs s len i = awsStaticObs (b + off) P i := by
  have hpc : s.rip.toNat = b + off := by rw [hrip, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hb
  cases i with
  | alu op w dst src =>
    cases op <;> cases dst <;> cases src <;> simp [awsPublicCT] at hct
    all_goals try (rename_i l; cases l <;> simp [awsPublicCT] at hct)
    all_goals simp [instrObs, awsStaticObs, hpc, locReadMem, locWriteMem, srcReadMem]
  | mov w dst src =>
    cases dst with
    | reg _ =>
      cases src with
      | loc l =>
        cases l <;> simp [awsPublicCT] at hct
        simp [instrObs, awsStaticObs, hpc, locReadMem, locWriteMem, srcReadMem]
      | imm _ =>
        simp [instrObs, awsStaticObs, hpc, locWriteMem, srcReadMem]
    | mem a =>
      cases src with
      | loc l =>
        cases l with
        | reg r =>
          by_cases hw32 : w = 32
          · subst hw32
            simp only [awsPublicCT] at hct
            have hea := aws_ea_eq (next := BitVec.ofNat 64 ((b + off + len) % 2 ^ 64)) hct hP hPb
            simp [instrObs, awsStaticObs, hpc, locReadMem, locWriteMem, srcReadMem, hea]
          · simp [awsPublicCT, hw32] at hct
        | mem _ => simp [awsPublicCT] at hct
        | high _ => simp [awsPublicCT] at hct
      | imm _ => simp [awsPublicCT] at hct
    | high _ => simp [awsPublicCT] at hct
  | movx _ _ _ _ src =>
    cases src <;> simp [awsPublicCT] at hct
    simp [instrObs, awsStaticObs, hpc, locReadMem]
  | lea _ _ _ => simp [instrObs, awsStaticObs, hpc]
  | unary _ _ dst =>
    cases dst <;> simp [awsPublicCT] at hct
    simp [instrObs, awsStaticObs, hpc, locReadMem, locWriteMem]
  | imul _ _ a bsrc =>
    cases a <;> cases bsrc <;> simp [awsPublicCT] at hct
    all_goals try (rename_i l; cases l <;> simp [awsPublicCT] at hct)
    all_goals simp [instrObs, awsStaticObs, hpc, locReadMem, srcReadMem]
  | shift _ _ dst cnt =>
    cases dst <;> cases cnt <;> simp [awsPublicCT] at hct
    simp [instrObs, awsStaticObs, hpc, locReadMem, locWriteMem, srcReadMem]
  | _ => simp [awsPublicCT] at hct

private theorem putReg_regs_ne (s : State) (w d r : Nat) (v : BitVec w) (hne : d ≠ r) :
    (s.putReg w d v).regs r = s.regs r := by
  by_cases hw : w = 64 ∨ w = 32 <;> simp [State.putReg, State.setReg, hw, hne.symm]

private theorem aws_exec_step {s s' : State} {b off len P SP : Nat} {allowP : Bool} {i : Instr}
    (hb : b + (off + len) < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hP : allowP = true → s.regs 1 = BitVec.ofNat 64 P)
    (hPb : allowP = true → P + 8 ≤ 2 ^ 48)
    (hdisj : allowP = true → (P + 8 ≤ SP ∨ SP + 8 ≤ P))
    (hra : s.mem.readLE SP 8 = 0)
    (hct : awsPublicCT allowP i = true)
    (he : exec i len s = .ok s') :
    s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧
    (∀ r, awsWritesReg i r = false → s'.regs r = s.regs r) ∧
    s'.mem.readLE SP 8 = 0 := by
  have hpc : s.rip.toNat = b + off := by rw [hrip, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (b + (off + len)) := by
    rw [hpc, Nat.add_assoc, Nat.mod_eq_of_lt hb]
  cases i with
  | alu op w dst src =>
    cases dst <;> simp [awsPublicCT] at hct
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
      cases op <;> (try exact absurd rfl hnc) <;> simp [awsWritesReg] at hr <;> exact hr
  | mov w dst src =>
    cases dst with
    | reg d =>
      simp only [exec, hnext] at he
      split at he; · cases he
      simp only [writeLoc] at he; injection he with hs; subst hs
      refine ⟨rfl, fun r hr => ?_, by simp [State.setRip, hra]⟩
      simp only [awsWritesReg, beq_eq_false_iff_ne] at hr
      simp only [State.setRip]; exact putReg_regs_ne s w d r _ hr
    | mem a =>
      cases src with
      | loc l =>
        cases l with
        | reg r =>
          by_cases hw32 : w = 32
          · subst hw32
            simp only [awsPublicCT] at hct
            have ha := hct
            simp only [exec, readSrc, readLoc, writeLoc, hnext] at he
            split at he
            · rename_i hst
              injection he with hs; subst hs
              split at hst
              · rename_i m hm
                have hseq := Except.ok.inj hst; subst hseq
                have hea := aws_ea_eq (next := BitVec.ofNat 64 (b + (off + len))) ha hP hPb
                rw [hea] at hm
                simp only [store] at hm
                split at hm
                · split at hm
                  · have hm' := Except.ok.inj hm; subst hm'
                    refine ⟨rfl, fun _ _ => rfl, ?_⟩
                    simp only [State.setRip]
                    apply Eq.trans (readLE_writeLE_of_disjoint _ _ _) hra
                    rcases a with ⟨base, idx, sc, disp, rip, fs⟩
                    simp only [awsPublicAddr, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ha
                    have hd := hdisj ha.2.1.1
                    rcases ha.2.2 with rfl | rfl <;> (dsimp only; omega)
                  · cases hm
                · cases hm
              · cases hst
            · cases he
          · simp [awsPublicCT, hw32] at hct
        | mem _ => simp [awsPublicCT] at hct
        | high _ => simp [awsPublicCT] at hct
      | imm _ => simp [awsPublicCT] at hct
    | high _ => simp [awsPublicCT] at hct
  | movx _ dw _ dst _ =>
    simp only [exec, hnext] at he
    split at he; · cases he
    injection he with hs; subst hs
    refine ⟨rfl, fun r hr => ?_, by simp [State.setRip, hra]⟩
    simp only [awsWritesReg, beq_eq_false_iff_ne] at hr
    simp only [State.setRip]; exact putReg_regs_ne s dw dst r _ hr
  | lea w dst _ =>
    simp only [exec, hnext] at he
    injection he with hs; subst hs
    refine ⟨rfl, fun r hr => ?_, by simp [State.setRip, hra]⟩
    simp only [awsWritesReg, beq_eq_false_iff_ne] at hr
    simp only [State.setRip]; exact putReg_regs_ne s w dst r _ hr
  | unary _ w dst =>
    cases dst <;> simp [awsPublicCT] at hct
    rename_i d
    simp only [exec, execUnary, readLocRW, writeLoc, hnext] at he
    injection he with hs; subst hs
    refine ⟨rfl, fun r hr => ?_, by simp [State.setRip, State.setFlags, hra]⟩
    simp only [awsWritesReg, beq_eq_false_iff_ne] at hr
    simp only [State.setRip, State.setFlags]; exact putReg_regs_ne s w d r _ hr
  | imul w dst a _ =>
    cases a <;> simp [awsPublicCT] at hct
    simp only [exec, execImul, readLoc, hnext] at he
    split at he; · cases he
    injection he with hs; subst hs
    refine ⟨rfl, fun r hr => ?_, by simp [State.setRip, State.setFlags, hra]⟩
    simp only [awsWritesReg, beq_eq_false_iff_ne] at hr
    simp only [State.setRip, State.setFlags]; exact putReg_regs_ne s w dst r _ hr
  | shift _ w dst _ =>
    cases dst <;> simp [awsPublicCT] at hct
    rename_i d
    simp only [exec, execShift, hnext] at he
    split at he; · cases he
    simp only [readLocRW, writeLoc] at he
    by_cases hw64 : w = 64 <;> simp only [hw64, ite_true, ite_false] at he <;>
      (split at he <;>
       (injection he with hs; subst hs;
        refine ⟨rfl, fun r hr => ?_, by simp [State.setRip, State.setFlags, hra]⟩;
        simp only [awsWritesReg, beq_eq_false_iff_ne] at hr;
        simp only [State.setRip, State.setFlags]; exact putReg_regs_ne s w d r _ hr))
  | _ => simp [awsPublicCT] at hct

private theorem aws_trace_step {n b off len : Nat} {w : List Nat} {i : Instr} {s sf : State}
    (hb : b + off < 2 ^ 64) (hneq : b + off ≠ 0)
    (hfetch : AwslcMldsaX86.program.fetch (b + off) = some w)
    (hdec : decode w = some (i, len))
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hrun : AwslcMldsaX86.program.run (n + 1) s = .ok (.returned sf)) :
    ∃ s' tr,
      exec i len s = .ok s' ∧
      AwslcMldsaX86.program.run n s' = .ok (.returned sf) ∧
      traceRun AwslcMldsaX86.program (n + 1) s = .ok (instrObs s len i :: tr, sf) ∧
      traceRun AwslcMldsaX86.program n s' = .ok (tr, sf) := by
  have hpc : s.rip.toNat = b + off := by rw [hrip, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hb
  rw [Program.run_succ] at hrun
  have hstub : AwslcMldsaX86.program.stubAt (b + off) = none := rfl
  have hexit : AwslcMldsaX86.program.exitAddr = 0 := rfl
  simp only [hpc, hexit, hneq, ite_false, hstub, hfetch, Janus.Amd64.step, hdec] at hrun
  cases he : exec i len s with
  | error e => simp [he, Except.bind] at hrun
  | ok s' =>
    simp only [he, Except.bind] at hrun
    obtain ⟨tr, htr⟩ := traceRun_sound hrun
    refine ⟨s', tr, rfl, hrun, ?_, htr⟩
    unfold traceRun
    simp only [hpc, hexit, hneq, ite_false, hstub, hfetch, hdec, he, htr]

private theorem isRet0_eq {i : Instr} {len : Nat} (h : isRet0 i len = true) :
    i = .ret 0 ∧ len = 1 := by
  unfold isRet0 at h
  cases i <;> try cases h
  rename_i imm
  cases imm <;> cases len <;> try cases h
  rename_i n; cases n <;> try cases h
  exact ⟨rfl, rfl⟩

private theorem aws_walk_sound {allowP : Bool} {b P SP : Nat} {code : List Nat}
    (hbpos : 0 < b) (hb : b + code.length < 2 ^ 64)
    (hfetch : ∀ off, off < code.length → AwslcMldsaX86.program.fetch (b + off) = some ((code.drop off).take 15))
    (hPb : allowP = true → P + 8 ≤ 2 ^ 48)
    (hdisj : allowP = true → (P + 8 ≤ SP ∨ SP + 8 ≤ P))
    (hSPb : SP + 8 ≤ 2 ^ 48)
    (fuel off : Nat) (tr : List StepObs)
    (hwalk : awsWalkPublicTrace allowP b code P SP fuel off = some tr)
    (hoff : off < code.length)
    (s sf : State)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hP : allowP = true → s.regs 1 = BitVec.ofNat 64 P)
    (hSP : s.regs 4 = BitVec.ofNat 64 SP)
    (hra : s.mem.readLE SP 8 = 0)
    (hrun : AwslcMldsaX86.program.run (tr.length + 1) s = .ok (.returned sf)) :
    traceRun AwslcMldsaX86.program (tr.length + 1) s = .ok (tr, sf) := by
  induction fuel generalizing off tr s with
  | zero => cases hwalk
  | succ fuel ih =>
    unfold awsWalkPublicTrace at hwalk
    cases hdec : decode ((code.drop off).take 15) with
    | none => rw [hdec] at hwalk; cases hwalk
    | some il =>
      rcases il with ⟨i, len⟩
      rw [hdec] at hwalk; dsimp only at hwalk
      by_cases hret : isRet0 i len = true
      · simp only [hret, ite_true] at hwalk
        injection hwalk with htr; subst htr
        obtain ⟨rfl, rfl⟩ := isRet0_eq hret
        obtain ⟨s', tr', he, hrun1, htr2, htr1⟩ :=
          aws_trace_step (by omega) (by omega) (hfetch off hoff) hdec hrip hrun
        have hSPmod : (s.regs 4).toNat = SP := by
          rw [hSP, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
        have hobs : instrObs s 1 (.ret 0) =
            { rip := b + off, mem := [.read SP 8], shiftCount := none, branchTarget := some 0 } := by
          have hpc : s.rip.toNat = b + off := by
            rw [hrip, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          simp only [instrObs, hpc, hSPmod, hra]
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
        have htr1_eq : tr' = [] := by
          simp only [List.length_singleton, traceRun, hs'rip, program, ite_true] at htr1
          exact (congrArg Prod.fst (Except.ok.inj htr1)).symm
        rw [htr2, hobs, htr1_eq]
      · simp only [hret, Bool.false_eq_true, ite_false] at hwalk
        by_cases hcond : (awsPublicCT allowP i && !awsWritesReg i 4 && (!allowP || !awsWritesReg i 1)) = true
        · simp only [hcond, ite_true] at hwalk
          cases hrec : awsWalkPublicTrace allowP b code P SP fuel (off + len) with
          | none => rw [hrec] at hwalk; cases hwalk
          | some rest =>
            rw [hrec] at hwalk
            have htr : awsStaticObs (b + off) P i :: rest = tr := Option.some.inj hwalk
            subst htr
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true] at hcond
            obtain ⟨⟨hct, hnoSP⟩, hnoP⟩ := hcond
            have hlen_le : off + len < code.length := by
              rcases Nat.lt_or_ge (off + len) code.length with hlt | hge
              · exact hlt
              · exfalso
                have hdrop : (code.drop (off + len)).take 15 = [] := by
                  rw [List.drop_eq_nil_of_le hge, List.take_nil]
                cases fuel with
                | zero => cases hrec
                | succ f' =>
                  unfold awsWalkPublicTrace at hrec
                  rw [hdrop, show decode [] = none from rfl] at hrec
                  cases hrec
            obtain ⟨s', tr', he, hrun', htr_s, htr_s'⟩ :=
              aws_trace_step (by omega) (by omega) (hfetch off hoff) hdec hrip hrun
            obtain ⟨hrip', hregs', hra'⟩ :=
              aws_exec_step (by omega) hrip hP hPb hdisj hra hct he
            have hobs := aws_instrObs_eq (len := len) (by omega) hrip hP hPb hct
            have hP' : allowP = true → s'.regs 1 = BitVec.ofNat 64 P := fun ha => by
              have h1 : awsWritesReg i 1 = false := by cases hnoP with | inl h => simp [ha] at h | inr h => exact h
              rw [hregs' 1 h1, hP ha]
            have hSP' : s'.regs 4 = BitVec.ofNat 64 SP := by rw [hregs' 4 hnoSP, hSP]
            have hih := ih (off + len) rest hrec hlen_le s' hrip' hP' hSP' hra' hrun'
            simp only [List.length_cons] at htr_s'
            rw [htr_s', Except.ok.injEq, Prod.mk.injEq] at hih
            rw [htr_s, hobs, hih.1]
        · simp only [hcond, Bool.false_eq_true, ite_false] at hwalk; cases hwalk

private theorem awslc_bf_check : awsCheckPublicCT true code_butterfly 20 0 = some 17 := rfl
private theorem awslc_hb44_check : awsCheckPublicCT false code_highBits44 15 0 = some 11 := rfl
private theorem awslc_hb6587_check : awsCheckPublicCT false code_highBits6587 12 0 = some 8 := rfl

private theorem fetch_bf (off : Nat) (h : off < code_butterfly.length) :
    AwslcMldsaX86.program.fetch (base_butterfly + off) = some ((code_butterfly.drop off).take 15) :=
  fetch_butterfly h

private theorem fetch_hb44 (off : Nat) (h : off < code_highBits44.length) :
    AwslcMldsaX86.program.fetch (base_highBits44 + off) = some ((code_highBits44.drop off).take 15) :=
  fetch_highBits44 h

private theorem fetch_hb6587 (off : Nat) (h : off < code_highBits6587.length) :
    AwslcMldsaX86.program.fetch (base_highBits6587 + off) = some ((code_highBits6587.drop off).take 15) :=
  fetch_highBits6587 h

/-- **Binary CT non-interference: AWS-LC ML-DSA NTT Butterfly** (`awslc_mldsa_butterfly`, 17 insns). -/
theorem awslc_butterfly_ct_trace
    (s1 s2 : State) (u1 v1 z1 u2 v2 z2 : BitVec 32) (P SP : Nat)
    (hPb : P + 8 ≤ 2 ^ 48) (hSPb : SP + 8 ≤ 2 ^ 48) (hdisj : P + 8 ≤ SP ∨ SP + 8 ≤ P)
    (hrip1 : s1.rip = BitVec.ofNat 64 base_butterfly)
    (hu1 : (s1.regs 7).truncate 32 = u1) (hv1 : (s1.regs 6).truncate 32 = v1)
    (hz1 : (s1.regs 2).truncate 32 = z1) (hP1 : s1.regs 1 = BitVec.ofNat 64 P)
    (hSP1 : s1.regs 4 = BitVec.ofNat 64 SP)
    (hPacc1 : s1.mem.accessible P 8 true = true) (hSPacc1 : s1.mem.accessible SP 8 false = true)
    (hra1 : s1.mem.readLE SP 8 = 0)
    (hrip2 : s2.rip = BitVec.ofNat 64 base_butterfly)
    (hu2 : (s2.regs 7).truncate 32 = u2) (hv2 : (s2.regs 6).truncate 32 = v2)
    (hz2 : (s2.regs 2).truncate 32 = z2) (hP2 : s2.regs 1 = BitVec.ofNat 64 P)
    (hSP2 : s2.regs 4 = BitVec.ofNat 64 SP)
    (hPacc2 : s2.mem.accessible P 8 true = true) (hSPacc2 : s2.mem.accessible SP 8 false = true)
    (hra2 : s2.mem.readLE SP 8 = 0) :
    ∃ tr sf1 sf2,
      traceRun AwslcMldsaX86.program 18 s1 = .ok (tr, sf1) ∧
      traceRun AwslcMldsaX86.program 18 s2 = .ok (tr, sf2) := by
  obtain ⟨sf1, hrun1, _, _, _, _, _, _⟩ :=
    awslc_butterfly_correct s1 u1 v1 z1 P SP hrip1 hu1 hv1 hz1 hP1 hSP1 hPacc1 hSPacc1 hdisj hra1
  obtain ⟨sf2, hrun2, _, _, _, _, _, _⟩ :=
    awslc_butterfly_correct s2 u2 v2 z2 P SP hrip2 hu2 hv2 hz2 hP2 hSP2 hPacc2 hSPacc2 hdisj hra2
  obtain ⟨tr, hwalk, hlen⟩ := awsWalk_of_check (b := base_butterfly) (P := P) (SP := SP) 20 0 17 awslc_bf_check
  have h18 : tr.length + 1 = 18 := by omega
  refine ⟨tr, sf1, sf2, ?_, ?_⟩
  · rw [← h18] at hrun1 ⊢
    exact aws_walk_sound (by decide) (by decide) fetch_bf (fun _ => hPb) (fun _ => hdisj) hSPb
      20 0 tr hwalk (by decide) s1 sf1 hrip1 (fun _ => hP1) hSP1 hra1 hrun1
  · rw [← h18] at hrun2 ⊢
    exact aws_walk_sound (by decide) (by decide) fetch_bf (fun _ => hPb) (fun _ => hdisj) hSPb
      20 0 tr hwalk (by decide) s2 sf2 hrip2 (fun _ => hP2) hSP2 hra2 hrun2

/-- **Binary CT non-interference: AWS-LC ML-DSA-44 HighBits** (`awslc_mldsa_high_bits_44`, 11 insns). -/
theorem awslc_high_bits_44_ct_trace
    (s1 s2 : State) (x1 x2 : BitVec 32) (SP : Nat) (hSPb : SP + 8 ≤ 2 ^ 48)
    (hrip1 : s1.rip = BitVec.ofNat 64 base_highBits44) (hx1 : (s1.regs 7).truncate 32 = x1)
    (hSP1 : s1.regs 4 = BitVec.ofNat 64 SP) (hSPacc1 : s1.mem.accessible SP 8 false = true)
    (hra1 : s1.mem.readLE SP 8 = 0)
    (hrip2 : s2.rip = BitVec.ofNat 64 base_highBits44) (hx2 : (s2.regs 7).truncate 32 = x2)
    (hSP2 : s2.regs 4 = BitVec.ofNat 64 SP) (hSPacc2 : s2.mem.accessible SP 8 false = true)
    (hra2 : s2.mem.readLE SP 8 = 0) :
    ∃ tr sf1 sf2,
      traceRun AwslcMldsaX86.program 12 s1 = .ok (tr, sf1) ∧
      traceRun AwslcMldsaX86.program 12 s2 = .ok (tr, sf2) := by
  obtain ⟨sf1, hrun1, _, _, _, _⟩ := awslc_high_bits_44_correct s1 x1 SP hrip1 hx1 hSP1 hSPacc1 hra1
  obtain ⟨sf2, hrun2, _, _, _, _⟩ := awslc_high_bits_44_correct s2 x2 SP hrip2 hx2 hSP2 hSPacc2 hra2
  obtain ⟨tr, hwalk, hlen⟩ := awsWalk_of_check (b := base_highBits44) (P := 0) (SP := SP) 15 0 11 awslc_hb44_check
  have h12 : tr.length + 1 = 12 := by omega
  refine ⟨tr, sf1, sf2, ?_, ?_⟩
  · rw [← h12] at hrun1 ⊢
    exact aws_walk_sound (by decide) (by decide) fetch_hb44 (fun h => by cases h) (fun h => by cases h) hSPb
      15 0 tr hwalk (by decide) s1 sf1 hrip1 (fun h => by cases h) hSP1 hra1 hrun1
  · rw [← h12] at hrun2 ⊢
    exact aws_walk_sound (by decide) (by decide) fetch_hb44 (fun h => by cases h) (fun h => by cases h) hSPb
      15 0 tr hwalk (by decide) s2 sf2 hrip2 (fun h => by cases h) hSP2 hra2 hrun2

/-- **Binary CT non-interference: AWS-LC ML-DSA-65/87 HighBits** (`awslc_mldsa_high_bits_6587`, 8 insns). -/
theorem awslc_high_bits_6587_ct_trace
    (s1 s2 : State) (x1 x2 : BitVec 32) (SP : Nat) (hSPb : SP + 8 ≤ 2 ^ 48)
    (hrip1 : s1.rip = BitVec.ofNat 64 base_highBits6587) (hx1 : (s1.regs 7).truncate 32 = x1)
    (hSP1 : s1.regs 4 = BitVec.ofNat 64 SP) (hSPacc1 : s1.mem.accessible SP 8 false = true)
    (hra1 : s1.mem.readLE SP 8 = 0)
    (hrip2 : s2.rip = BitVec.ofNat 64 base_highBits6587) (hx2 : (s2.regs 7).truncate 32 = x2)
    (hSP2 : s2.regs 4 = BitVec.ofNat 64 SP) (hSPacc2 : s2.mem.accessible SP 8 false = true)
    (hra2 : s2.mem.readLE SP 8 = 0) :
    ∃ tr sf1 sf2,
      traceRun AwslcMldsaX86.program 9 s1 = .ok (tr, sf1) ∧
      traceRun AwslcMldsaX86.program 9 s2 = .ok (tr, sf2) := by
  obtain ⟨sf1, hrun1, _, _, _, _⟩ := awslc_high_bits_6587_correct s1 x1 SP hrip1 hx1 hSP1 hSPacc1 hra1
  obtain ⟨sf2, hrun2, _, _, _, _⟩ := awslc_high_bits_6587_correct s2 x2 SP hrip2 hx2 hSP2 hSPacc2 hra2
  obtain ⟨tr, hwalk, hlen⟩ := awsWalk_of_check (b := base_highBits6587) (P := 0) (SP := SP) 12 0 8 awslc_hb6587_check
  have h9 : tr.length + 1 = 9 := by omega
  refine ⟨tr, sf1, sf2, ?_, ?_⟩
  · rw [← h9] at hrun1 ⊢
    exact aws_walk_sound (by decide) (by decide) fetch_hb6587 (fun h => by cases h) (fun h => by cases h) hSPb
      12 0 tr hwalk (by decide) s1 sf1 hrip1 (fun h => by cases h) hSP1 hra1 hrun1
  · rw [← h9] at hrun2 ⊢
    exact aws_walk_sound (by decide) (by decide) fetch_hb6587 (fun h => by cases h) (fun h => by cases h) hSPb
      12 0 tr hwalk (by decide) s2 sf2 hrip2 (fun h => by cases h) hSP2 hra2 hrun2

end AwslcMldsaX86
