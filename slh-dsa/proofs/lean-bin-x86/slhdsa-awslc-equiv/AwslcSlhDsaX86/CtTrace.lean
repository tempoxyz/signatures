/-
Binary-level constant-time (CT) trace independence for all 4 compiled SLH-DSA ADRS ELF kernels
(both AWS-LC PR #3878 C ELF and RustCrypto slh-dsa ELF) under Janus AMD64 semantics.

Proves that `traceRun` produces the exact same sequence of public microarchitectural
observations (`StepObs`: RIP, memory access addresses/widths, shift counts, branch targets)
for any two executions with identical public output buffer pointer `rdi = P` and stack pointer
`rsp = SP`, regardless of any secret register or memory contents:
  1. `awslc_slhdsa_adrs_wots_ct_trace` (13 instructions, AWS-LC C ELF)
  2. `awslc_slhdsa_adrs_fors_ct_trace` (11 instructions, AWS-LC C ELF)
  3. `rc_slhdsa_adrs_wots_ct_trace`    (13 instructions, RustCrypto ELF)
  4. `rc_slhdsa_adrs_fors_ct_trace`    (11 instructions, RustCrypto ELF)
-/
import AwslcSlhDsaX86.Proofs

namespace AwslcSlhDsaX86
open Janus.Amd64
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Architectural leakage trace model over Janus Amd64 -/

inductive MemAccess where
  | read (addr size : Nat)
  | write (addr size : Nat)
deriving Repr, DecidableEq, Inhabited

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

def instrObs (s : State) (len : Nat) (i : Instr) : StepObs :=
  let pc := s.rip.toNat
  let next := BitVec.ofNat 64 ((pc + len) % 2 ^ 64)
  match i with
  | .mov w dst src =>
    { rip := pc, mem := srcReadMem s next w src ++ locWriteMem s next w dst,
      shiftCount := none, branchTarget := none }
  | .ret _ =>
    let sp := (s.regs 4).toNat
    { rip := pc, mem := [.read sp 8], shiftCount := none,
      branchTarget := some (s.mem.readLE sp 8) }
  | _ =>
    { rip := pc, mem := [], shiftCount := none, branchTarget := none }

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

/-! ## Public CT classification for SLH-DSA ADRS ELF kernels -/

private def isRet0 : Instr → Nat → Bool
  | .ret 0, 1 => true
  | _, _ => false

private def slhPublicAddr (w : Nat) (a : Addr) : Bool :=
  a.base == some 7 && a.index == none && a.scale == 0 && !a.rip && !a.fs &&
  if w == 64 then (a.disp == 0 || a.disp == 8)
  else (a.disp == 0 || a.disp == 4 || a.disp == 16 || a.disp == 20 || a.disp == 24 || a.disp == 28)

private def slhPublicCT : Instr → Bool
  | .bswap 32 r => r != 4 && r != 7
  | .bswap 64 r => r != 4 && r != 7
  | .mov 32 (.mem a) (.loc (.reg _)) => slhPublicAddr 32 a
  | .mov 32 (.mem a) (.imm _) => slhPublicAddr 32 a
  | .mov 64 (.mem a) (.loc (.reg _)) => slhPublicAddr 64 a
  | .mov 64 (.mem a) (.imm _) => slhPublicAddr 64 a
  | _ => false

private def slhStaticObs (pc P : Nat) : Instr → StepObs
  | .bswap _ _ => { rip := pc, mem := [], shiftCount := none, branchTarget := none }
  | .mov w (.mem a) _ => { rip := pc, mem := [.write (P + a.disp) (w / 8)], shiftCount := none, branchTarget := none }
  | _ => { rip := pc, mem := [], shiftCount := none, branchTarget := none }

private def slhCheckPublicCT (code : List Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, off =>
    match decode ((code.drop off).take 15) with
    | none => none
    | some (i, len) =>
      if isRet0 i len then some 1
      else if slhPublicCT i then
        (slhCheckPublicCT code fuel (off + len)).map (· + 1)
      else none

private def slhWalkPublicTrace (b : Nat) (code : List Nat) (P SP : Nat) :
    Nat → Nat → Option (List StepObs)
  | 0, _ => none
  | fuel + 1, off =>
    match decode ((code.drop off).take 15) with
    | none => none
    | some (i, len) =>
      if isRet0 i len then
        some [{ rip := b + off, mem := [.read SP 8], shiftCount := none, branchTarget := some 0 }]
      else if slhPublicCT i then
        (slhWalkPublicTrace b code P SP fuel (off + len)).map (slhStaticObs (b + off) P i :: ·)
      else none

private theorem slhWalk_of_check {b P SP : Nat} {code : List Nat} :
    ∀ fuel off k, slhCheckPublicCT code fuel off = some k →
      ∃ tr, slhWalkPublicTrace b code P SP fuel off = some tr ∧ tr.length = k
  | 0, _, _, h => by cases h
  | fuel + 1, off, k, h => by
    unfold slhCheckPublicCT at h
    unfold slhWalkPublicTrace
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
        by_cases hct : slhPublicCT i = true
        · simp only [hct, ite_true] at h ⊢
          cases hc : slhCheckPublicCT code fuel (off + len) with
          | none => rw [hc] at h; cases h
          | some k' =>
            rw [hc] at h; injection h with hk; subst hk
            obtain ⟨rest, hrest, hlen⟩ := slhWalk_of_check fuel (off + len) k' hc
            rw [hrest]
            exact ⟨slhStaticObs (b + off) P i :: rest, rfl, by simp [hlen]⟩
        · simp only [hct] at h; cases h

private theorem slh_ea_eq {s : State} {next : W64} {w P : Nat} {a : Addr}
    (ha : slhPublicAddr w a = true)
    (hP : s.regs 7 = BitVec.ofNat 64 P)
    (hPb : P + 32 ≤ 2 ^ 48) :
    (ea s next a).toNat = P + a.disp ∧ a.disp + (if w = 64 then 8 else 4) ≤ 32 := by
  rcases a with ⟨base, idx, sc, disp, rip, fs⟩
  by_cases hw : w = 64
  · subst hw
    simp only [slhPublicAddr, beq_self_eq_true, ite_true, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', beq_iff_eq] at ha
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hrip⟩, hfs⟩, hdisp⟩ := ha
    have hlt : P + disp < 2 ^ 64 := by rcases hdisp with h | h <;> omega
    have hle : disp + 8 ≤ 32 := by rcases hdisp with h | h <;> omega
    refine ⟨?_, by simpa using hle⟩
    simp only [ea, eaOff, hrip, hfs, Bool.false_eq_true, ite_false, State.getReg, hP]
    exact addr_add_disp hlt
  · simp only [slhPublicAddr, beq_iff_eq, hw, ite_false, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true'] at ha
    obtain ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hrip⟩, hfs⟩, hdisp⟩ := ha
    have hlt : P + disp < 2 ^ 64 := by rcases hdisp with h | h | h | h | h | h <;> omega
    have hle : disp + 4 ≤ 32 := by rcases hdisp with h | h | h | h | h | h <;> omega
    refine ⟨?_, by simpa [hw] using hle⟩
    simp only [ea, eaOff, hrip, hfs, Bool.false_eq_true, ite_false, State.getReg, hP]
    exact addr_add_disp hlt

private theorem slh_instrObs_eq {s : State} {b off len P : Nat} {i : Instr}
    (hb : b + off < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hP : s.regs 7 = BitVec.ofNat 64 P)
    (hPb : P + 32 ≤ 2 ^ 48)
    (hct : slhPublicCT i = true) :
    instrObs s len i = slhStaticObs (b + off) P i := by
  have hript : s.rip.toNat = b + off := by rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  cases i with
  | bswap w r =>
    simp only [instrObs, slhStaticObs, hript]
  | mov w dst src =>
    cases dst with
    | reg _ => simp [slhPublicCT] at hct
    | high _ => simp [slhPublicCT] at hct
    | mem a =>
      have ha : slhPublicAddr w a = true := by
        cases src with
        | imm _ =>
          by_cases hw32 : w = 32
          · subst hw32; simpa [slhPublicCT] using hct
          · by_cases hw64 : w = 64
            · subst hw64; simpa [slhPublicCT] using hct
            · simp [slhPublicCT, hw32, hw64] at hct
        | loc l =>
          cases l with
          | mem _ => simp [slhPublicCT] at hct
          | high _ => simp [slhPublicCT] at hct
          | reg _ =>
            by_cases hw32 : w = 32
            · subst hw32; simpa [slhPublicCT] using hct
            · by_cases hw64 : w = 64
              · subst hw64; simpa [slhPublicCT] using hct
              · simp [slhPublicCT, hw32, hw64] at hct
      have hea := (slh_ea_eq (next := BitVec.ofNat 64 ((b + off + len) % 2 ^ 64)) ha hP hPb).1
      cases src with
      | imm _ => simp only [instrObs, slhStaticObs, srcReadMem, locWriteMem, hript, hea, List.nil_append]
      | loc l =>
        cases l with
        | mem _ => simp [slhPublicCT] at hct
        | high _ => simp [slhPublicCT] at hct
        | reg _ => simp only [instrObs, slhStaticObs, srcReadMem, locReadMem, locWriteMem, hript, hea, List.nil_append]
  | _ => simp [slhPublicCT] at hct

private theorem slh_exec_step {s s' : State} {b off len P SP : Nat} {i : Instr}
    (hb : b + off + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hP : s.regs 7 = BitVec.ofNat 64 P)
    (hSP : s.regs 4 = BitVec.ofNat 64 SP)
    (hPb : P + 32 ≤ 2 ^ 48)
    (hdisj : P + 32 ≤ SP ∨ SP + 8 ≤ P)
    (hra : readLE s.mem SP 8 = 0)
    (hct : slhPublicCT i = true)
    (he : exec i len s = .ok s') :
    s'.rip = BitVec.ofNat 64 (b + (off + len)) ∧
    s'.regs 7 = BitVec.ofNat 64 P ∧
    s'.regs 4 = BitVec.ofNat 64 SP ∧
    readLE s'.mem SP 8 = 0 := by
  have hript : s.rip.toNat = b + off := by rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnext : BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64) = BitVec.ofNat 64 (b + (off + len)) := by
    rw [hript, Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
  cases i with
  | bswap w r =>
    have hr : r ≠ 4 ∧ r ≠ 7 := by
      by_cases hw32 : w = 32
      · subst hw32; simpa [slhPublicCT, Bool.and_eq_true] using hct
      · by_cases hw64 : w = 64
        · subst hw64; simpa [slhPublicCT, Bool.and_eq_true] using hct
        · simp [slhPublicCT, hw32, hw64] at hct
    have hw : w = 32 ∨ w = 64 := by
      by_cases hw32 : w = 32
      · exact Or.inl hw32
      · by_cases hw64 : w = 64
        · exact Or.inr hw64
        · simp [slhPublicCT, hw32, hw64] at hct
    rcases hw with rfl | rfl
    · simp only [exec, putReg_32, hnext] at he
      injection he with hs; subst hs
      exact ⟨rfl, by simp [State.setRip, State.setReg, hr.2.symm, hP],
        by simp [State.setRip, State.setReg, hr.1.symm, hSP], hra⟩
    · simp only [exec, putReg_64, hnext] at he
      injection he with hs; subst hs
      exact ⟨rfl, by simp [State.setRip, State.setReg, hr.2.symm, hP],
        by simp [State.setRip, State.setReg, hr.1.symm, hSP], hra⟩
  | mov w dst src =>
    cases dst with
    | reg _ => simp [slhPublicCT] at hct
    | high _ => simp [slhPublicCT] at hct
    | mem a =>
      have hw : (w = 32 ∨ w = 64) ∧ slhPublicAddr w a = true := by
        cases src with
        | imm _ =>
          by_cases hw32 : w = 32
          · subst hw32; exact ⟨Or.inl rfl, by simpa [slhPublicCT] using hct⟩
          · by_cases hw64 : w = 64
            · subst hw64; exact ⟨Or.inr rfl, by simpa [slhPublicCT] using hct⟩
            · simp [slhPublicCT, hw32, hw64] at hct
        | loc l =>
          cases l with
          | mem _ => simp [slhPublicCT] at hct
          | high _ => simp [slhPublicCT] at hct
          | reg _ =>
            by_cases hw32 : w = 32
            · subst hw32; exact ⟨Or.inl rfl, by simpa [slhPublicCT] using hct⟩
            · by_cases hw64 : w = 64
              · subst hw64; exact ⟨Or.inr rfl, by simpa [slhPublicCT] using hct⟩
              · simp [slhPublicCT, hw32, hw64] at hct
      obtain ⟨hea, hdisp_le⟩ := slh_ea_eq (next := BitVec.ofNat 64 (b + (off + len))) hw.2 hP hPb
      have hsz : w / 8 = if w = 64 then 8 else 4 := by rcases hw.1 with rfl | rfl <;> rfl
      simp only [exec, hnext, writeLoc, store, hea] at he
      cases hr : readSrc s (BitVec.ofNat 64 (b + (off + len))) w src with
      | error e => rw [hr] at he; cases he
      | ok v =>
        rw [hr] at he
        by_cases ha1 : accessible s.mem (P + a.disp) (w / 8) false = true
        · by_cases ha2 : accessible s.mem (P + a.disp) (w / 8) true = true
          · simp only [ha1, ha2, ite_true, Except.bind] at he
            injection he with hs; subst hs
            refine ⟨rfl, hP, hSP, ?_⟩
            simp only [State.setRip]
            rw [hsz, readLE_writeLE_of_disjoint _ _ (by omega), hra]
          · simp only [ha1, ha2, ite_true, ite_false, Except.bind] at he; cases he
        · simp only [ha1, ite_false, Except.bind] at he; cases he
  | _ => simp [slhPublicCT] at hct

private theorem slh_trace_step {prog : Program} {code : List Nat} {n b off len : Nat} {s sf : State} {i : Instr}
    (hstub : ∀ a, prog.stubAt a = none) (hexit : prog.exitAddr = 0)
    (hpos : 0 < b + off) (hb : b + off < 2 ^ 64)
    (hfetch : prog.fetch (b + off) = some ((code.drop off).take 15))
    (hdec : decode ((code.drop off).take 15) = some (i, len))
    (hrip : s.rip = BitVec.ofNat 64 (b + off))
    (hrun : prog.run (n + 1) s = .ok (.returned sf)) :
    ∃ s' tr', exec i len s = .ok s' ∧
      prog.run n s' = .ok (.returned sf) ∧
      traceRun prog (n + 1) s = .ok (instrObs s len i :: tr', sf) ∧
      traceRun prog n s' = .ok (tr', sf) := by
  have hript : s.rip.toNat = b + off := by rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hne : b + off ≠ prog.exitAddr := by omega
  rw [Program.run_succ] at hrun
  simp only [hript, hne, ite_false, hstub, hfetch] at hrun
  rw [step_of_decode hdec] at hrun
  cases he : exec i len s with
  | error e => rw [he] at hrun; cases hrun
  | ok s' =>
    rw [he] at hrun
    dsimp only [bind, Except.bind] at hrun
    obtain ⟨tr', htr'⟩ := traceRun_sound hrun
    refine ⟨s', tr', rfl, hrun, ?_, htr'⟩
    unfold traceRun
    simp only [hript, hne, ite_false, hstub, hfetch, hdec, he, htr']

private theorem isRet0_eq {i : Instr} {len : Nat} (h : isRet0 i len = true) :
    i = .ret 0 ∧ len = 1 := by
  cases i with
  | ret imm =>
    cases imm with
    | zero =>
      cases len with
      | zero => cases h
      | succ k => cases k with | zero => exact ⟨rfl, rfl⟩ | succ _ => cases h
    | succ _ => cases h
  | _ => cases h

private theorem slh_walk_sound {prog : Program} {b P SP : Nat} {code : List Nat}
    (hstub : ∀ a, prog.stubAt a = none) (hexit : prog.exitAddr = 0)
    (hbpos : 0 < b) (hb : b + code.length < 2 ^ 64)
    (hfetch : ∀ off, off < code.length → prog.fetch (b + off) = some ((code.drop off).take 15))
    (hPb : P + 32 ≤ 2 ^ 48) (hdisj : P + 32 ≤ SP ∨ SP + 8 ≤ P) (hSPb : SP + 8 ≤ 2 ^ 48)
    {sf : State} :
    ∀ fuel off tr, slhWalkPublicTrace b code P SP fuel off = some tr →
      off < code.length →
      ∀ s : State,
        s.rip = BitVec.ofNat 64 (b + off) →
        s.regs 7 = BitVec.ofNat 64 P →
        s.regs 4 = BitVec.ofNat 64 SP →
        readLE s.mem SP 8 = 0 →
        prog.run (tr.length + 1) s = .ok (.returned sf) →
        traceRun prog (tr.length + 1) s = .ok (tr, sf) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; cases h
  | succ fuel ih =>
    intro off tr hwalk hoff s hrip hP hSP hra hrun
    unfold slhWalkPublicTrace at hwalk
    cases hdec : decode ((code.drop off).take 15) with
    | none => rw [hdec] at hwalk; cases hwalk
    | some il =>
      rw [hdec] at hwalk
      rcases il with ⟨i, len⟩
      dsimp only at hwalk
      by_cases hret : isRet0 i len = true
      · simp only [hret, ite_true] at hwalk
        injection hwalk with htr; subst htr
        obtain ⟨rfl, rfl⟩ := isRet0_eq hret
        obtain ⟨s', tr', he, hrun', htr2, htr1⟩ :=
          slh_trace_step hstub hexit (by omega) (by omega) (hfetch off hoff) hdec hrip hrun
        have hobs : instrObs s 1 (.ret 0) =
            { rip := b + off, mem := [.read SP 8], shiftCount := none, branchTarget := some 0 } := by
          have hript : s.rip.toNat = b + off := by
            rw [hrip, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hSPtoNat : (s.regs 4).toNat = SP := by
            rw [hSP, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          simp only [instrObs, hript, hSPtoNat, hra]
        have hs'rip : s'.rip.toNat = 0 := by
          have hSPtoNat : (s.regs 4).toNat = SP := by
            rw [hSP, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          simp only [exec, State.getReg, load, hSPtoNat, hra] at he
          by_cases hacc : accessible s.mem SP 8 false = true
          · have hlt : (BitVec.ofNat 64 0).toNat < 2 ^ 47 := by
              rw [show (BitVec.ofNat 64 0).toNat = 0 from rfl]; exact Nat.two_pow_pos 47
            simp only [hacc, ite_true, Except.bind, hlt] at he
            injection he with hs; subst hs; simp [State.setRip]
          · simp only [hacc, ite_false, Except.bind] at he; cases he
        have htr1_eq : tr' = [] := by
          simp only [List.length_singleton, traceRun, hs'rip, hexit, ite_true] at htr1
          exact (congrArg Prod.fst (Except.ok.inj htr1)).symm
        rw [htr2, hobs, htr1_eq]
      · simp only [hret, Bool.false_eq_true, ite_false] at hwalk
        by_cases hct : slhPublicCT i = true
        · simp only [hct, ite_true] at hwalk
          cases hrec : slhWalkPublicTrace b code P SP fuel (off + len) with
          | none => rw [hrec] at hwalk; cases hwalk
          | some rest =>
            rw [hrec] at hwalk
            have htr : slhStaticObs (b + off) P i :: rest = tr := Option.some.inj hwalk
            subst htr
            have hlen_le : off + len < code.length := by
              rcases Nat.lt_or_ge (off + len) code.length with hlt | hge
              · exact hlt
              · exfalso
                have hdrop : (code.drop (off + len)).take 15 = [] := by
                  rw [List.drop_eq_nil_of_le hge, List.take_nil]
                cases fuel with
                | zero => cases hrec
                | succ f' =>
                  unfold slhWalkPublicTrace at hrec
                  rw [hdrop, show decode [] = none from rfl] at hrec
                  cases hrec
            obtain ⟨s', tr', he, hrun', htr_s, htr_s'⟩ :=
              slh_trace_step hstub hexit (by omega) (by omega) (hfetch off hoff) hdec hrip hrun
            obtain ⟨hrip', hP', hSP', hra'⟩ :=
              slh_exec_step (by omega) hrip hP hSP hPb hdisj hra hct he
            have hobs := slh_instrObs_eq (len := len) (by omega) hrip hP hPb hct
            have hih := ih (off + len) rest hrec hlen_le s' hrip' hP' hSP' hra' hrun'
            simp only [List.length_cons] at htr_s'
            rw [htr_s', Except.ok.injEq, Prod.mk.injEq] at hih
            rw [htr_s, hobs, hih.1]
        · simp only [hct] at hwalk; cases hwalk

private theorem check_aws_wots : slhCheckPublicCT code_aws_wots 15 0 = some 13 := rfl
private theorem check_aws_fors : slhCheckPublicCT code_aws_fors 13 0 = some 11 := rfl
private theorem check_rc_wots  : slhCheckPublicCT code_rc_wots  15 0 = some 13 := rfl
private theorem check_rc_fors  : slhCheckPublicCT code_rc_fors  13 0 = some 11 := rfl

private theorem slh_ct_pair {prog : Program} {b P SP fuel k : Nat} {code : List Nat}
    {s1 s2 sf1 sf2 : State}
    (hstub : ∀ a, prog.stubAt a = none) (hexit : prog.exitAddr = 0)
    (hbpos : 0 < b) (hb : b + code.length < 2 ^ 64)
    (hcode_pos : 0 < code.length)
    (hfetch : ∀ off, off < code.length → prog.fetch (b + off) = some ((code.drop off).take 15))
    (hchk : slhCheckPublicCT code fuel 0 = some k)
    (hPb : P + 32 ≤ 2 ^ 48) (hSPb : SP + 8 ≤ 2 ^ 48) (hdisj : P + 32 ≤ SP ∨ SP + 8 ≤ P)
    (hrip1 : s1.rip = BitVec.ofNat 64 b) (hrip2 : s2.rip = BitVec.ofNat 64 b)
    (hP1 : s1.regs 7 = BitVec.ofNat 64 P) (hP2 : s2.regs 7 = BitVec.ofNat 64 P)
    (hSP1 : s1.regs 4 = BitVec.ofNat 64 SP) (hSP2 : s2.regs 4 = BitVec.ofNat 64 SP)
    (hra1 : readLE s1.mem SP 8 = 0) (hra2 : readLE s2.mem SP 8 = 0)
    (hrun1 : prog.run (k + 1) s1 = .ok (.returned sf1))
    (hrun2 : prog.run (k + 1) s2 = .ok (.returned sf2)) :
    ∃ tr, traceRun prog (k + 1) s1 = .ok (tr, sf1) ∧
          traceRun prog (k + 1) s2 = .ok (tr, sf2) := by
  obtain ⟨tr, hwalk, hlen⟩ := slhWalk_of_check (b := b) (P := P) (SP := SP) fuel 0 k hchk
  subst hlen
  exact ⟨tr,
    slh_walk_sound hstub hexit hbpos hb hfetch hPb hdisj hSPb fuel 0 tr hwalk hcode_pos
      s1 (by simpa using hrip1) hP1 hSP1 hra1 hrun1,
    slh_walk_sound hstub hexit hbpos hb hfetch hPb hdisj hSPb fuel 0 tr hwalk hcode_pos
      s2 (by simpa using hrip2) hP2 hSP2 hra2 hrun2⟩

/-- **1. Binary CT non-interference: AWS-LC SLH-DSA WOTS+ ADRS** (`awslc_slhdsa_adrs_wots`, 13 insns). -/
theorem awslc_slhdsa_adrs_wots_ct_trace
    (s1 s2 sf1 sf2 : State) (P SP : Nat)
    (hPb : P + 32 ≤ 2 ^ 48) (hSPb : SP + 8 ≤ 2 ^ 48) (hdisj : P + 32 ≤ SP ∨ SP + 8 ≤ P)
    (hrip1 : s1.rip = BitVec.ofNat 64 base_aws_wots)
    (hrip2 : s2.rip = BitVec.ofNat 64 base_aws_wots)
    (hP1 : s1.regs 7 = BitVec.ofNat 64 P) (hP2 : s2.regs 7 = BitVec.ofNat 64 P)
    (hSP1 : s1.regs 4 = BitVec.ofNat 64 SP) (hSP2 : s2.regs 4 = BitVec.ofNat 64 SP)
    (hra1 : readLE s1.mem SP 8 = 0) (hra2 : readLE s2.mem SP 8 = 0)
    (hrun1 : awsProgram.run 14 s1 = .ok (.returned sf1))
    (hrun2 : awsProgram.run 14 s2 = .ok (.returned sf2)) :
    ∃ tr, traceRun awsProgram 14 s1 = .ok (tr, sf1) ∧
          traceRun awsProgram 14 s2 = .ok (tr, sf2) :=
  slh_ct_pair aws_stub_none rfl (by decide) (by decide) (by decide)
    (fun _ h => fetch_aws_wots h) check_aws_wots
    hPb hSPb hdisj hrip1 hrip2 hP1 hP2 hSP1 hSP2 hra1 hra2 hrun1 hrun2

/-- **2. Binary CT non-interference: AWS-LC SLH-DSA FORS ADRS** (`awslc_slhdsa_adrs_fors`, 11 insns). -/
theorem awslc_slhdsa_adrs_fors_ct_trace
    (s1 s2 sf1 sf2 : State) (P SP : Nat)
    (hPb : P + 32 ≤ 2 ^ 48) (hSPb : SP + 8 ≤ 2 ^ 48) (hdisj : P + 32 ≤ SP ∨ SP + 8 ≤ P)
    (hrip1 : s1.rip = BitVec.ofNat 64 base_aws_fors)
    (hrip2 : s2.rip = BitVec.ofNat 64 base_aws_fors)
    (hP1 : s1.regs 7 = BitVec.ofNat 64 P) (hP2 : s2.regs 7 = BitVec.ofNat 64 P)
    (hSP1 : s1.regs 4 = BitVec.ofNat 64 SP) (hSP2 : s2.regs 4 = BitVec.ofNat 64 SP)
    (hra1 : readLE s1.mem SP 8 = 0) (hra2 : readLE s2.mem SP 8 = 0)
    (hrun1 : awsProgram.run 12 s1 = .ok (.returned sf1))
    (hrun2 : awsProgram.run 12 s2 = .ok (.returned sf2)) :
    ∃ tr, traceRun awsProgram 12 s1 = .ok (tr, sf1) ∧
          traceRun awsProgram 12 s2 = .ok (tr, sf2) :=
  slh_ct_pair aws_stub_none rfl (by decide) (by decide) (by decide)
    (fun _ h => fetch_aws_fors h) check_aws_fors
    hPb hSPb hdisj hrip1 hrip2 hP1 hP2 hSP1 hSP2 hra1 hra2 hrun1 hrun2

/-- **3. Binary CT non-interference: RustCrypto SLH-DSA WOTS+ ADRS** (`rc_slhdsa_adrs_wots`, 13 insns). -/
theorem rc_slhdsa_adrs_wots_ct_trace
    (s1 s2 sf1 sf2 : State) (P SP : Nat)
    (hPb : P + 32 ≤ 2 ^ 48) (hSPb : SP + 8 ≤ 2 ^ 48) (hdisj : P + 32 ≤ SP ∨ SP + 8 ≤ P)
    (hrip1 : s1.rip = BitVec.ofNat 64 base_rc_wots)
    (hrip2 : s2.rip = BitVec.ofNat 64 base_rc_wots)
    (hP1 : s1.regs 7 = BitVec.ofNat 64 P) (hP2 : s2.regs 7 = BitVec.ofNat 64 P)
    (hSP1 : s1.regs 4 = BitVec.ofNat 64 SP) (hSP2 : s2.regs 4 = BitVec.ofNat 64 SP)
    (hra1 : readLE s1.mem SP 8 = 0) (hra2 : readLE s2.mem SP 8 = 0)
    (hrun1 : rcProgram.run 14 s1 = .ok (.returned sf1))
    (hrun2 : rcProgram.run 14 s2 = .ok (.returned sf2)) :
    ∃ tr, traceRun rcProgram 14 s1 = .ok (tr, sf1) ∧
          traceRun rcProgram 14 s2 = .ok (tr, sf2) :=
  slh_ct_pair rc_stub_none rfl (by decide) (by decide) (by decide)
    (fun _ h => fetch_rc_wots h) check_rc_wots
    hPb hSPb hdisj hrip1 hrip2 hP1 hP2 hSP1 hSP2 hra1 hra2 hrun1 hrun2

/-- **4. Binary CT non-interference: RustCrypto SLH-DSA FORS ADRS** (`rc_slhdsa_adrs_fors`, 11 insns). -/
theorem rc_slhdsa_adrs_fors_ct_trace
    (s1 s2 sf1 sf2 : State) (P SP : Nat)
    (hPb : P + 32 ≤ 2 ^ 48) (hSPb : SP + 8 ≤ 2 ^ 48) (hdisj : P + 32 ≤ SP ∨ SP + 8 ≤ P)
    (hrip1 : s1.rip = BitVec.ofNat 64 base_rc_fors)
    (hrip2 : s2.rip = BitVec.ofNat 64 base_rc_fors)
    (hP1 : s1.regs 7 = BitVec.ofNat 64 P) (hP2 : s2.regs 7 = BitVec.ofNat 64 P)
    (hSP1 : s1.regs 4 = BitVec.ofNat 64 SP) (hSP2 : s2.regs 4 = BitVec.ofNat 64 SP)
    (hra1 : readLE s1.mem SP 8 = 0) (hra2 : readLE s2.mem SP 8 = 0)
    (hrun1 : rcProgram.run 12 s1 = .ok (.returned sf1))
    (hrun2 : rcProgram.run 12 s2 = .ok (.returned sf2)) :
    ∃ tr, traceRun rcProgram 12 s1 = .ok (tr, sf1) ∧
          traceRun rcProgram 12 s2 = .ok (tr, sf2) :=
  slh_ct_pair rc_stub_none rfl (by decide) (by decide) (by decide)
    (fun _ h => fetch_rc_fors h) check_rc_fors
    hPb hSPb hdisj hrip1 hrip2 hP1 hP2 hSP1 hSP2 hra1 hra2 hrun1 hrun2

end AwslcSlhDsaX86
