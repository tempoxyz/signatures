import Bridge.Sim

/-!
# The state relation between the hand model and the Sail Arm model
-/

open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary

namespace Bridge

/-- The Sail register holding X n (as in the generated 'write_gpr': 0..29 ↦ R0..R29, else R30). -/
def gprReg (n : Nat) : Register :=
  match n with
  | 0 => R0 | 1 => R1 | 2 => R2 | 3 => R3 | 4 => R4 | 5 => R5 | 6 => R6 | 7 => R7 | 8 => R8
  | 9 => R9 | 10 => R10 | 11 => R11 | 12 => R12 | 13 => R13 | 14 => R14 | 15 => R15 | 16 => R16
  | 17 => R17 | 18 => R18 | 19 => R19 | 20 => R20 | 21 => R21 | 22 => R22 | 23 => R23 | 24 => R24
  | 25 => R25 | 26 => R26 | 27 => R27 | 28 => R28 | 29 => R29 | _ => R30

/-- 'X n' as stored in the Sail register file (same layout as the generated 'read_gpr'). -/
def gprVal (st : St) (n : Nat) : Option (BitVec 64) :=
  match n with
  | 0 => st.regs.get? R0
  | 1 => st.regs.get? R1
  | 2 => st.regs.get? R2
  | 3 => st.regs.get? R3
  | 4 => st.regs.get? R4
  | 5 => st.regs.get? R5
  | 6 => st.regs.get? R6
  | 7 => st.regs.get? R7
  | 8 => st.regs.get? R8
  | 9 => st.regs.get? R9
  | 10 => st.regs.get? R10
  | 11 => st.regs.get? R11
  | 12 => st.regs.get? R12
  | 13 => st.regs.get? R13
  | 14 => st.regs.get? R14
  | 15 => st.regs.get? R15
  | 16 => st.regs.get? R16
  | 17 => st.regs.get? R17
  | 18 => st.regs.get? R18
  | 19 => st.regs.get? R19
  | 20 => st.regs.get? R20
  | 21 => st.regs.get? R21
  | 22 => st.regs.get? R22
  | 23 => st.regs.get? R23
  | 24 => st.regs.get? R24
  | 25 => st.regs.get? R25
  | 26 => st.regs.get? R26
  | 27 => st.regs.get? R27
  | 28 => st.regs.get? R28
  | 29 => st.regs.get? R29
  | _ => st.regs.get? R30

/-- Hand state 's' and Sail state 'st' agree on everything the hand model sees (except memory),
and 'st' is in the fixed EL0 / SP_EL0 configuration. -/
structure Rel (s : S) (st : St) : Prop where
  r : ∀ i, i < 31 → gprVal st i = some (s.r i)
  sp : st.regs.get? SP_EL0 = some s.sp
  pc : st.regs.get? _PC = some s.pc
  ps : ∃ ps : ProcState, st.regs.get? PSTATE = some ps ∧ ps.N = setFlag s.n ∧ ps.Z = setFlag s.z ∧
    ps.C = setFlag s.c ∧ ps.V = setFlag s.v ∧ ps.SP = 0#1 ∧ ps.EL = 0#2
  see : ∃ v, st.regs.get? SEE = some v
  bt : ∃ v, st.regs.get? __BranchTaken = some v

/-- One-step simulation for the instruction word 'w': the hand model decodes 'w' and, from any
pair of related states, the hand 'exec' and the Sail 'bridge_step w' both succeed and end in
related states; neither touches memory and the hand model leaves the vector registers alone. -/
def StepSim (w : BitVec 32) : Prop :=
  ∀ (s : S) (st : St), Rel s st → ∃ s' st',
    ((decode w).bind fun i => exec i s) = some s' ∧
    (bridge_step w).run st = .ok () st' ∧ Rel s' st' ∧
    s'.mem = s.mem ∧ s'.q = s.q ∧ st'.mem = st.mem

end Bridge
