/-
Sanity check, not proof: run the arm64-semantics ISA model on the pinned `permute` words
and compare with the FIPS 202 reference. Catches a wrong address, a wrong table, or an
unsupported instruction before any symbolic work.
-/
import KeccakBin.Ref
import KeccakBin.Code

namespace KeccakBin.Concrete
open Arm64 KeccakBin.Code KeccakBin.Ref

def stateBase : BitVec 64 := 0x10000#64
def stackTop  : BitVec 64 := 0x80000#64
def retAddr   : BitVec 64 := 0xdead0000#64

def leBytes (v : BitVec 64) : List (BitVec 8) :=
  (List.range 8).map fun i => v.extractLsb' (8 * i) 8

def rcBytes : Array (BitVec 8) := (rc.flatMap leBytes).toArray

/-- Code `r-x` at `permuteBase`, RC table `r--` at `rcBase`, everything else `rw-`
    (initial lanes at `stateBase`, zero elsewhere). -/
def mem0 (lanes : Lanes) : Memory :=
  let code := permuteProg.code.toArray
  let st := (lanes.flatMap leBytes).toArray
  ⟨fun a =>
    let ci := (a - permuteBase).toNat
    let ri := (a - rcBase).toNat
    let si := (a - stateBase).toNat
    if h : ci < code.size then some (some Perm.rx, code[ci])
    else if h : ri < rcBytes.size then some (some Perm.ro, rcBytes[ri])
    else if h : si < st.size then some (some Perm.rw, st[si])
    else some (some Perm.rw, 0#8)⟩

def run (lanes : Lanes) : State :=
  let s0 := ((({} : State).setMem (mem0 lanes)).writeReg64 .x0 stateBase
    |>.writeReg64 .lr retAddr)
  ProofLib.execUntilPC 20000 permuteProg retAddr { s0 with pc := permuteBase, sp := stackTop, status := .Running }

def readLanes (s : State) : Lanes :=
  (List.range 25).map fun i => s.mem.read64 (stateBase + BitVec.ofNat 64 (8 * i))

def ex1 : Lanes := (List.range 25).map fun i => BitVec.ofNat 64 (0x0123456789abcdef * (i + 1) + i)

#guard (run zeroState).pc == retAddr
#guard (run zeroState).status == .Running
#guard readLanes (run zeroState) == keccakF zeroState
#guard readLanes (run ex1) == keccakF ex1
#guard readLanes (run (keccakF ex1)) == keccakF (keccakF ex1)

end KeccakBin.Concrete
