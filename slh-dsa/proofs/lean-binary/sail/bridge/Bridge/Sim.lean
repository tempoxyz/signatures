import Armv9Bridge
import RpqBinary.Model

/-!
# Hand model <-> Sail Arm model: configuration, state relation and single-step runner

'load' writes a hand-model state 'RpqBinary.S' into a Sail state that has already been put
into the fixed execution configuration 'config' (see README.md).  'runStep' runs the Sail
'bridge_step' on one opcode; Sail memory is filled lazily from the hand model's initial
memory: a missing byte raises 'OutOfMemoryRange a', which we answer by inserting the hand
byte at 'a' and re-running the step from the start.
-/

open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register

namespace Bridge

abbrev St := Sail.ConcurrencyInterfaceV1.SequentialState Armv9Bridge.RegisterType trivialChoiceSource

/-- Features this configuration implements (everything else is off). -/
def features : List Feature :=
  [.FEAT_AA64EL0, .FEAT_AA64EL1, .FEAT_AA64EL2, .FEAT_AA64EL3,
   .FEAT_EL0, .FEAT_EL1, .FEAT_EL2, .FEAT_EL3, .FEAT_FP, .FEAT_AdvSIMD]

def featureVec : Vector Bool 259 :=
  features.foldl (fun v f => v.set! (num_of_Feature f).toNat true) (Vector.replicate 259 false)

def bit (i : Nat) : BitVec 64 := 1#64 <<< i

/-- The fixed system configuration (README.md lists every field). -/
def config : SailM Unit := do
  initialize_registers ()
  sail_model_init ()
  writeReg FeatureImpl featureVec
  let ps ← readReg PSTATE
  writeReg PSTATE { ps with EL := 0#2, nRW := 0#1, SP := 0#1, SM := 0#1, ZA := 0#1,
                            BTYPE := 0#2, SS := 0#1, IL := 0#1, D := 1#1, A := 1#1, I := 1#1, F := 1#1,
                            TCO := 0#1, PAN := 0#1, UAO := 0#1, DIT := 0#1, PM := 0#1 }
  -- SCR_EL3: NS (bit 0) = 1, RW (bit 10) = 1: Non-secure, EL2/EL1 are AArch64.
  writeReg SCR_EL3 (bit 0 ||| bit 10)
  -- HCR_EL2: RW (bit 31) = 1, everything else 0 (no TGE, no E2H, no traps).
  writeReg HCR_EL2 (bit 31)
  -- SCTLR_EL1: SA0 (bit 4) = 1; A (bit 1), E0E (bit 24), M (bit 0) = 0.
  writeReg SCTLR_EL1 (bit 4)
  -- CPACR_EL1.FPEN (bits 21:20) = 0b11: no FP/AdvSIMD trap at EL0/EL1.
  writeReg CPACR_EL1 (bit 20 ||| bit 21)
  writeReg CPTR_EL2 0#64
  writeReg CPTR_EL3 0#64
  writeReg TCR_EL1 0#64
  writeReg TCR_EL2 0#64
  writeReg TCR_EL3 0#64
  writeReg MDCCSR_EL0 0#64

def fmtErr : Sail.Error exception → String
  | .User (.Error_ImplementationDefined s) => s!"ImplementationDefined({s})"
  | .User (.Error_See s) => s!"See({s})"
  | .User _ => "User exception"
  | .OutOfMemoryRange a => s!"OutOfMemoryRange({a})"
  | .Assertion s => s!"Assertion({s})"
  | .Unreachable => "Unreachable"
  | .Exit => "Exit"
  | .InfiniteNondeterminisim => "InfiniteNondeterminism"

def runM (m : SailM α) (st : St) : Except String (α × St) :=
  match m.run st with
  | .ok a st' => .ok (a, st')
  | .error e _ => .error (fmtErr e)

def configured : Except String St :=
  (runM config default).map (·.2)

def setFlag (b : Bool) : BitVec 1 := if b then 1#1 else 0#1

/-- Write the hand-visible registers into Sail (memory is filled lazily). -/
def load (s : RpqBinary.S) : SailM Unit := do
  for i in List.range 31 do
    write_gpr i (s.r i)
  writeReg SP_EL0 s.sp
  writeReg _PC s.pc
  let ps ← readReg PSTATE
  writeReg PSTATE { ps with N := setFlag s.n, Z := setFlag s.z, C := setFlag s.c, V := setFlag s.v }
  let z ← readReg _Z
  let z := (List.range 32).foldl (fun z i => z.set! i ((s.q i).setWidth 2048)) z
  writeReg _Z z

/-- Everything the hand model can see, except memory. -/
structure Obs where
  r : List (BitVec 64)
  sp : BitVec 64
  pc : BitVec 64
  nzcv : Bool × Bool × Bool × Bool
  q : List (BitVec 128)
  deriving BEq, Repr

def observe : SailM Obs := do
  let mut r := []
  for i in List.range 31 do
    r := r ++ [← read_gpr i]
  let ps ← readReg PSTATE
  let z ← readReg _Z
  pure { r, sp := ← readReg SP_EL0, pc := ← readReg _PC,
         nzcv := (ps.N == 1#1, ps.Z == 1#1, ps.C == 1#1, ps.V == 1#1),
         q := (List.range 32).map (fun i => (z[i]!).setWidth 128) }

def observeHand (s : RpqBinary.S) : Obs :=
  { r := (List.range 31).map s.r, sp := s.sp, pc := s.pc, nzcv := (s.n, s.z, s.c, s.v),
    q := (List.range 32).map s.q }

/-- One Sail step: '.error msg' when Sail threw (a fault in this configuration), else the
observation, the final Sail state and the byte addresses filled from hand memory. -/
def runStep (base : St) (s : RpqBinary.S) (w : BitVec 32) (fuel : Nat := 512) :
    Except String (Obs × St × List Nat) := Id.run do
  let mut st0 := base
  let mut filled : List Nat := []
  match runM (load s) st0 with
  | .error e => return .error s!"load: {e}"
  | .ok (_, st) => st0 := st
  for _ in List.range fuel do
    match (do bridge_step w; observe).run st0 with
    | .ok o st' => return .ok (o, st', filled)
    | .error (.OutOfMemoryRange a) _ =>
        st0 := { st0 with mem := st0.mem.insert a (s.mem (BitVec.ofNat 64 a)) }
        filled := a :: filled
    | .error e _ => return .error (fmtErr e)
  return .error "fuel exhausted filling memory"

end Bridge
