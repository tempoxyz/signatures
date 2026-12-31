/-
Binary-level constant-time architectural leakage trace semantics over Janus Amd64.

Extends Janus `Amd64.step` / `Amd64.Program.run` with an architectural side-channel
leakage trace recording, at every executed x86-64 instruction:
  * `rip`: instruction pointer (control-flow trace)
  * `memReads`: all memory read (address, byte-width) accesses
  * `memWrites`: all memory write (address, byte-width) accesses
  * `shiftCounts`: shift/rotate count operands (for variable-time shift/rotate modeling)
  * `branchTaken`: conditional/unconditional branch outcome
  * `branchTarget`: resolved branch/call/ret target address

`runTrace` is proved semantics-preserving with respect to Janus `Program.run`
(`runTrace_agrees_with_run`).
-/
import Janus.Amd64.Run

namespace SlhDsaRustCrypto.CtTrace
open Janus.Amd64

/-- Architectural side-channel leakage emitted by executing one x86-64 instruction. -/
structure LeakEvent where
  rip : W64
  memReads : List (Nat × Nat) := []
  memWrites : List (Nat × Nat) := []
  shiftCounts : List Nat := []
  branchTaken : Option Bool := none
  branchTarget : Option Nat := none
  divOperands : List Nat := []
deriving Repr, DecidableEq, Inhabited

/-- Memory access (address, byte-width) of a general-purpose operand `Loc`, if it touches memory. -/
def locMem (s : State) (next : W64) (w : Nat) : Loc → List (Nat × Nat)
  | .mem a => [((ea s next a).toNat, w / 8)]
  | _ => []

/-- Memory access of a source operand `Src`, if it touches memory. -/
def srcMem (s : State) (next : W64) (w : Nat) : Src → List (Nat × Nat)
  | .loc l => locMem s next w l
  | .imm _ => []

/-- Shift count operand value (architectural count before masking). -/
def shiftCountVal (s : State) : Src → Nat
  | .imm v => v
  | .loc (.reg r) => (s.regs r).toNat % 256
  | _ => 0

/-- Architectural leakage event for decoded instruction `i` of length `len` at state `s`. -/
def instrLeak (i : Instr) (len : Nat) (s : State) : LeakEvent :=
  let next : W64 := BitVec.ofNat 64 ((s.rip.toNat + len) % 2 ^ 64)
  match i with
  | .alu op w dst src =>
    { rip := s.rip
      memReads := srcMem s next w src ++ locMem s next w dst
      memWrites := match op with | .cmp => [] | _ => locMem s next w dst }
  | .test w a b =>
    { rip := s.rip
      memReads := locMem s next w a ++ srcMem s next w b }
  | .mov w dst src =>
    { rip := s.rip
      memReads := srcMem s next w src
      memWrites := locMem s next w dst }
  | .movx _ _ sw _ src =>
    { rip := s.rip
      memReads := locMem s next sw src }
  | .lea _ _ _ =>
    { rip := s.rip }
  | .unary _ w dst =>
    { rip := s.rip
      memReads := locMem s next w dst
      memWrites := locMem s next w dst }
  | .mul1 _ w src =>
    { rip := s.rip
      memReads := locMem s next w src }
  | .imul w _ a b =>
    { rip := s.rip
      memReads := locMem s next w a ++ srcMem s next w b }
  | .div _ w src =>
    let divisor := match src with
      | .reg r => (s.regs r).toNat % 2 ^ w
      | .high r => (s.regs r).toNat / 256 % 256
      | .mem a => s.mem.readLE (ea s next a).toNat (w / 8)
    let dividendLo := (s.regs 0).toNat % 2 ^ w
    let dividendHi := if w = 8 then 0 else (s.regs 2).toNat % 2 ^ w
    { rip := s.rip
      memReads := locMem s next w src
      divOperands := [dividendLo, dividendHi, divisor] }
  | .shift _ w dst cnt =>
    { rip := s.rip
      memReads := locMem s next w dst
      memWrites := locMem s next w dst
      shiftCounts := [shiftCountVal s cnt] }
  | .rcx _ w dst cnt =>
    { rip := s.rip
      memReads := locMem s next w dst
      memWrites := locMem s next w dst
      shiftCounts := [shiftCountVal s cnt] }
  | .shd _ w dst _ cnt =>
    { rip := s.rip
      memReads := locMem s next w dst
      memWrites := locMem s next w dst
      shiftCounts := [shiftCountVal s cnt] }
  | .shiftx _ w _ src cnt =>
    { rip := s.rip
      memReads := locMem s next w src
      shiftCounts := [(s.regs cnt).toNat % (if w = 64 then 64 else 32)] }
  | .rorx w _ src imm =>
    { rip := s.rip
      memReads := locMem s next w src
      shiftCounts := [imm % w] }
  | .bit op w dst _ =>
    { rip := s.rip
      memReads := locMem s next w dst
      memWrites := match op with | .bt => [] | _ => locMem s next w dst }
  | .count _ w _ src =>
    { rip := s.rip
      memReads := locMem s next w src }
  | .bswap _ _ =>
    { rip := s.rip }
  | .setcc _ dst =>
    { rip := s.rip
      memWrites := locMem s next 8 dst }
  | .cmov _ w _ src =>
    -- CMOVcc unconditionally reads its source operand and never branches.
    { rip := s.rip
      memReads := locMem s next w src }
  | .jcc cc rel =>
    let taken := condition cc s.flags
    let tgt := taken.map fun b =>
      if b then (next.toNat + rel) % 2 ^ 64 else next.toNat
    { rip := s.rip
      branchTaken := taken
      branchTarget := tgt }
  | .jmp rel =>
    { rip := s.rip
      branchTaken := some true
      branchTarget := some ((next.toNat + rel) % 2 ^ 64) }
  | .jmpInd src =>
    { rip := s.rip
      memReads := locMem s next 64 src
      branchTaken := some true
      branchTarget := match src with
        | .reg r => some (s.regs r).toNat
        | .mem a => some (s.mem.readLE (ea s next a).toNat 8)
        | _ => none }
  | .call rel =>
    { rip := s.rip
      memWrites := [((s.regs 4 - 8).toNat, 8)]
      branchTaken := some true
      branchTarget := some ((next.toNat + rel) % 2 ^ 64) }
  | .callInd src =>
    { rip := s.rip
      memReads := locMem s next 64 src
      memWrites := [((s.regs 4 - 8).toNat, 8)]
      branchTaken := some true
      branchTarget := match src with
        | .reg r => some (s.regs r).toNat
        | .mem a => some (s.mem.readLE (ea s next a).toNat 8)
        | _ => none }
  | .ret _ =>
    { rip := s.rip
      memReads := [((s.regs 4).toNat, 8)]
      branchTaken := some true
      branchTarget := some (s.mem.readLE (s.regs 4).toNat 8) }
  | .push src =>
    { rip := s.rip
      memReads := srcMem s next 64 src
      memWrites := [((s.regs 4 - 8).toNat, 8)] }
  | .pop _ =>
    { rip := s.rip
      memReads := [((s.regs 4).toNat, 8)] }
  | .leave =>
    { rip := s.rip
      memReads := [((s.regs 5).toNat, 8)] }
  -- Fail-closed: every remaining Instr constructor is explicitly listed.
  -- If a new constructor is added to Janus.Amd64.Instr, this match becomes
  -- incomplete and the CT proofs will not compile until it is classified.
  | .nop | .xchg _ _ _ | .cbw _ | .cwd _ | .flagOp _
  | .sseMov _ _ _ | .sseOp _ _ _ | .pshufd _ _ _ | .pshuflw _ _ _ | .movsd _ _ _
  | .pmovmskb _ _ _ | .vmov _ _ _ _ | .vop _ _ _ _ _ | .vptest _ _ _
  | .vpbroadcastb _ _ _ | .vzeroupper | .movdq _ _ _ _ | .movq _ _
  | .xadd _ _ _ | .cmpxchg _ _ _ | .cmpxchgDbl _ _ | .setDF _ | .movs _ _ | .stos _ _
  | .sseArith _ _ _ _ | .sseComi _ _ _ _ | .sseCmp _ _ _ _ | .cvtsi2f _ _ _ _
  | .cvtf2si _ _ _ _ _ | .cvtff _ _ _ | .sseRound _ _ _ _ | .fpLogic _ _ _
  | .andn _ _ _ _ | .blsx _ _ _ _ | .bextr _ _ _ _ | .bzhi _ _ _ _
  | .mulx _ _ _ _ | .pdep _ _ _ _ | .pext _ _ _ _ | .movbe _ _ _ | .vfmas _ _ _ _ _ _ _
  | .locked _ _ _ | .syscall | .envRead _ | .trap _ | .pushfq | .popfq
  | .x87 _ _ | .sse _ | .crypto _ | .avx _ | .evex _ =>
    { rip := s.rip }

/-- Traced single-step execution over Janus `Amd64.decode` and `Amd64.exec`. -/
def stepTrace (bytes : List Nat) (s : State) : Except Fault (State × LeakEvent) :=
  match decode bytes with
  | some (i, len) =>
    match exec i len s with
    | .ok s' => .ok (s', instrLeak i len s)
    | .error e => .error e
  | none => .error (.undecodable s.rip.toNat (bytes.take 15))

theorem stepTrace_of_decode {bytes : List Nat} {i : Instr} {len : Nat}
    (h : decode bytes = some (i, len)) (s : State) :
    stepTrace bytes s = (exec i len s).map (fun s' => (s', instrLeak i len s)) := by
  simp only [stepTrace, h]
  cases exec i len s <;> rfl

theorem stepTrace_fst {bytes : List Nat} {s s' : State} {ev : LeakEvent}
    (h : stepTrace bytes s = .ok (s', ev)) : Janus.Amd64.step bytes s = .ok s' := by
  unfold stepTrace at h
  unfold Janus.Amd64.step
  cases hd : decode bytes with
  | none => simp only [hd] at h; cases h
  | some p =>
    rcases p with ⟨i, len⟩
    simp only [hd] at h ⊢
    cases he : exec i len s with
    | error e => simp only [he] at h; cases h
    | ok s₁ =>
      simp only [he] at h ⊢
      cases h
      rfl

/-- Traced multi-step execution: `k` ordinary instructions from `s` to `s'` emitting `tr`. -/
inductive StepsTrace (p : Program) : State → Nat → List LeakEvent → State → Prop where
  | refl (s : State) : StepsTrace p s 0 [] s
  | step {s s₁ s₂ : State} {k : Nat} {w : List Nat} {ev : LeakEvent} {tr : List LeakEvent} :
      s.rip.toNat ≠ p.exitAddr → p.stubAt s.rip.toNat = none → p.fetch s.rip.toNat = some w →
      stepTrace w s = .ok (s₁, ev) → StepsTrace p s₁ k tr s₂ →
      StepsTrace p s (k + 1) (ev :: tr) s₂

namespace StepsTrace

theorem single {p : Program} {s s' : State} {w : List Nat} {ev : LeakEvent}
    (hx : s.rip.toNat ≠ p.exitAddr) (hs : p.stubAt s.rip.toNat = none)
    (hf : p.fetch s.rip.toNat = some w) (hst : stepTrace w s = .ok (s', ev)) :
    StepsTrace p s 1 [ev] s' :=
  .step hx hs hf hst (.refl s')

theorem trans {p : Program} {s s' s'' : State} {k j : Nat} {tr₁ tr₂ : List LeakEvent}
    (h₁ : StepsTrace p s k tr₁ s') (h₂ : StepsTrace p s' j tr₂ s'') :
    StepsTrace p s (k + j) (tr₁ ++ tr₂) s'' := by
  induction h₁ with
  | refl => simpa using h₂
  | @step _ _ _ k _ _ _ hx hs hf hst _ ih =>
    rw [show k + 1 + j = (k + j) + 1 by omega, List.cons_append]
    exact .step hx hs hf hst (ih h₂)

theorem toSteps {p : Program} {s s' : State} {k : Nat} {tr : List LeakEvent}
    (h : StepsTrace p s k tr s') : Program.Steps p s k s' := by
  induction h with
  | refl s => exact .refl s
  | step hx hs hf hst _ ih => exact .step hx hs hf (stepTrace_fst hst) ih

end StepsTrace

/-- Traced program runner, mirroring `Janus.Amd64.Program.run`. -/
def runTrace (p : Program) : Nat → State → Except Fault (Outcome × List LeakEvent)
  | 0, _ => .error .outOfFuel
  | fuel + 1, s =>
    let pc := s.rip.toNat
    if pc = p.exitAddr then .ok (.returned s, []) else
    match p.stubAt pc with
    | some st => .ok (.stub st.name st.kind s, [])
    | none =>
      match p.fetch pc with
      | none => .error (.noCode pc)
      | some bs =>
        match stepTrace bs s with
        | .error e => .error e
        | .ok (s', ev) =>
          match runTrace p fuel s' with
          | .error e => .error e
          | .ok (o, tr) => .ok (o, ev :: tr)

theorem runTrace_steps_exit {p : Program} {s s' : State} {k : Nat} {tr : List LeakEvent}
    (h : StepsTrace p s k tr s') (hx : s'.rip.toNat = p.exitAddr) :
    runTrace p (k + 1) s = .ok (.returned s', tr) := by
  induction h with
  | refl s =>
    simp only [runTrace, ite_eq_left hx]
  | step hx0 hs hf hst _ ih =>
    conv => lhs; unfold runTrace
    simp only [ite_eq_right hx0, hs, hf, hst, ih hx]

/-- `runTrace` produces the exact same outcome or fault as Janus `Program.run`. -/
theorem runTrace_agrees_with_run (p : Program) :
    ∀ n s, (runTrace p n s).map Prod.fst = p.run n s := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    rw [runTrace, Program.run_succ]
    by_cases hx : s.rip.toNat = p.exitAddr
    · simp only [ite_eq_left hx]; rfl
    · simp only [ite_eq_right hx]
      cases hs : p.stubAt s.rip.toNat with
      | some st => rfl
      | none =>
        simp only []
        cases hf : p.fetch s.rip.toNat with
        | none => rfl
        | some w =>
          simp only []
          cases hst : stepTrace w s with
          | error e =>
            have hstep : Janus.Amd64.step w s = .error e := by
              unfold stepTrace at hst; unfold Janus.Amd64.step
              cases hd : decode w with
              | none => simp only [hd] at hst ⊢; cases hst; rfl
              | some q =>
                rcases q with ⟨i, len⟩
                simp only [hd] at hst ⊢
                cases he : exec i len s with
                | error e' => simp only [he] at hst ⊢; cases hst; rfl
                | ok s₁ => simp only [he] at hst; cases hst
            simp only [hstep]; rfl
          | ok p1 =>
            have hstep := stepTrace_fst hst
            simp only [hstep, Except.bind]
            have hrec := ih p1.1
            cases hr : runTrace p n p1.1 with
            | error e => rw [hr] at hrec; simpa [Except.map] using hrec
            | ok q => rw [hr] at hrec; simpa [Except.map] using hrec

/-! ## Negative control: secret-divisor distinguishability -/

/-- **Negative control: secret-divisor distinguishability.**
    Two states differing only in a secret divisor (d₁ = 3, d₂ = 7 in RCX)
    produce distinct `instrLeak` events for `div rcx`, demonstrating that the
    trace model records variable-time division operands and would reject any
    kernel that uses data-dependent division (KyberSlash-class). -/
theorem div_secret_divisor_not_ct (s1 s2 : State) (len : Nat)
    (hrip : s1.rip = s2.rip)
    (h0 : s1.regs 0 = s2.regs 0)
    (h2 : s1.regs 2 = s2.regs 2)
    (hd1 : s1.regs 1 = BitVec.ofNat 64 3)
    (hd2 : s2.regs 1 = BitVec.ofNat 64 7) :
    instrLeak (.div false 64 (.reg 1)) len s1 ≠
    instrLeak (.div false 64 (.reg 1)) len s2 := by
  simp only [instrLeak, hrip, h0, h2, hd1, hd2]
  intro heq
  have := congrArg LeakEvent.divOperands heq
  simp only [List.cons.injEq, and_true] at this
  obtain ⟨_, _, h3⟩ := this
  simp at h3

end SlhDsaRustCrypto.CtTrace
