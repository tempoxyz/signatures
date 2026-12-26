import Spec.ArmSignReject
import Parallel.CacheAllocationHistory

namespace CacheopsRust.cache.parallelSign.AppleAllocator

inductive Op where
  | branch (dest : Nat)
  | saveSize | cmpAlignSize | ccmpAlign17 | carryBranch (dest : Nat) | restoreSize
  deriving DecidableEq

def target (pc imm bits : Nat) :=
  (((pc : Int)+4*Spec.ArmSignReject.signed imm bits) % (2^64 : Int)).toNat

/-- Decode the register transfers and unsigned condition codes on the
    default allocator's small-alignment path directly from Arm words. -/
def decode (pc w : Nat) : Option Op :=
  if w / 2^26 = 5 then some (.branch (target pc (w%2^26) 26))
  else if w = 0xaa0003e2 then some .saveSize
  else if w = 0xeb00003f then some .cmpAlignSize
  else if w = 0xfa519822 then some .ccmpAlign17
  else if w &&& 0xff00001f = 0x54000002 then some (.carryBranch (target pc ((w/32)%2^19) 19))
  else if w = 0xaa0203e0 then some .restoreSize
  else none

structure State where
  pc : Nat
  x0 : BitVec 64
  x1 : BitVec 64
  x2 : BitVec 64
  lr : BitVec 64
  carry : Bool
  zero : Bool

def execute (i : Op) (s : State) : State :=
  match i with
  | .branch dest => {s with pc:=dest}
  | .saveSize => {s with pc:=s.pc+4,x2:=s.x0}
  | .cmpAlignSize => {s with pc:=s.pc+4,carry:=decide (s.x0.toNat≤s.x1.toNat),zero:=s.x0==s.x1}
  | .ccmpAlign17 =>
    if !s.carry || s.zero then
      {s with pc:=s.pc+4,carry:=decide (17≤s.x1.toNat),zero:=decide (s.x1.toNat=17)}
    else {s with pc:=s.pc+4,carry:=true,zero:=false}
  | .carryBranch dest => {s with pc:=if s.carry then dest else s.pc+4}
  | .restoreSize => {s with pc:=s.pc+4,x0:=s.x2}

def run (fetch : Nat → Option Op) : Nat → State → Option State
  | 0,s => some s
  | n+1,s => do run fetch n (execute (← fetch s.pc) s)

/-- The extracted words determine all instructions fetched on a cell
    reservation. The branch for large alignments is decoded as well. -/
structure AllocationPath (fetch : Nat → Option Op) (entry body malloc other : Nat) : Prop where
  shim : fetch entry=some (.branch body)
  save : fetch body=some .saveSize
  cmp : fetch (body+4)=some .cmpAlignSize
  cond : fetch (body+8)=some .ccmpAlign17
  choose : fetch (body+12)=some (.carryBranch other)
  restore : fetch (body+16)=some .restoreSize
  call : fetch (body+20)=some (.branch malloc)

theorem calls_malloc (path : AllocationPath fetch entry body malloc other) (s : State) (start : s.pc=entry)
    (size : s.x1.toNat≤s.x0.toNat) (small : s.x1.toNat<17) :
    ∃ endState, run fetch 7 s=some endState ∧ endState.pc=malloc ∧ endState.x0=s.x0 ∧ endState.lr=s.lr := by
  have belowOrEqual : s.x1.toNat < s.x0.toNat ∨ s.x0=s.x1 := by
    rcases Nat.lt_or_eq_of_le size with lt|eq
    · exact .inl lt
    · exact .inr (BitVec.eq_of_toNat_eq eq.symm)
  have noCarry : ¬17≤s.x1.toNat := by omega
  simp [run,start,path.shim,execute,path.save,path.cmp,path.cond,path.choose,path.restore,path.call,
    Nat.add_assoc,noCarry,belowOrEqual]

theorem calls_free (shim : fetch entry=some (.branch body)) (call : fetch body=some (.branch free))
    (s : State) (start : s.pc=entry) :
    ∃ endState, run fetch 2 s=some endState ∧ endState.pc=free ∧ endState.x0=s.x0 ∧ endState.lr=s.lr := by
  simp [run,execute,start,shim,call]

/-- Feed the cell constructor's positive request to the linked shim. -/
theorem cell_malloc (path : AllocationPath fetch entry body malloc other) (s : State) (start : s.pc=entry)
    (positive : 0<count) (layout : stride=payload+align) (alignment : align=4 ∨ align=8)
    (size : s.x0.toNat=count*stride) (abiAlign : s.x1.toNat=align) :
    ∃ endState, run fetch 7 s=some endState ∧ endState.pc=malloc ∧
      endState.x0.toNat=count*stride ∧ endState.lr=s.lr := by
  have bounded := Nat.mul_le_mul_right stride positive
  simp only [Nat.one_mul] at bounded
  obtain ⟨last,ran,atMalloc,arg,lr⟩ := calls_malloc path s start (by omega) (by omega)
  exact ⟨last,ran,atMalloc,arg ▸ size,lr⟩

theorem reservation_malloc {site ops array count bytes}
    (r : CompiledReservation 64 site ops array count bytes)
    (path : AllocationPath fetch entry body malloc other) (s : State) (start : s.pc=entry)
    (positive : 0<count) (size : s.x0.toNat=(count*array.stride)%(2^64)) (align : s.x1.toNat=r.align) :
    ∃ t, run fetch 7 s=some t ∧ t.pc=malloc ∧ t.x0.toNat=count*array.stride ∧ t.lr=s.lr := by
  obtain ⟨stride,limit,_⟩ := r.vector.positive positive
  rw [checked_request limit stride] at size
  exact cell_malloc path s start positive r.stride r.alignment size align

end CacheopsRust.cache.parallelSign.AppleAllocator
