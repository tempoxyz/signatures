import Harness.Sha2.BvBits
import Harness.Sha2.Chain16Blk

open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Chain16

open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

theorem hz1 (b : BitVec 8) : BitVec.setWidth 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by
  bv_lanes

theorem hz2 (b : BitVec 8) : BitVec.setWidth 64 (BitVec.zeroExtend 32 b) = BitVec.zeroExtend 64 b := by
  bv_lanes

theorem hw64 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    (BitVec.zeroExtend 64 x2 <<< 16 ||| BitVec.zeroExtend 64 x3 <<< 24 |||
      (BitVec.zeroExtend 64 x0 ||| BitVec.zeroExtend 64 x1 <<< 8) |||
      BitVec.setWidth 64 (x7 ++ x6 ++ x5 ++ x4) <<< 32) = x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0 := by
  bv_lanes

theorem h5c (x16 x17 x18 x19 : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (x19 ++ x18 ++ x17 ++ x16) &&& 65535#64) = 0#16 ++ x17 ++ x16 := by
  bv_lanes

theorem rvw (w : BitVec 32) :
    (0#32 ||| (w >>> 0 &&& 255#32) <<< 24 ||| (w >>> 8 &&& 255#32) <<< 16 ||| (w >>> 16 &&& 255#32) <<< 8 |||
      (w >>> 24 &&& 255#32) <<< 0) = w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8 := by
  bv_lanes

theorem c60 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : BitVec 8) :
    BitVec.truncate 64 (((BitVec.extractLsb' 96 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 0 8 ++ (BitVec.extractLsb' 96 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 8 8 ++ (BitVec.extractLsb' 96 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 16 8 ++ (BitVec.extractLsb' 96 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 24 8) ++ ((BitVec.extractLsb' 64 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 0 8 ++ (BitVec.extractLsb' 64 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 8 8 ++ (BitVec.extractLsb' 64 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 16 8 ++ (BitVec.extractLsb' 64 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 24 8) ++ ((BitVec.extractLsb' 32 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 0 8 ++ (BitVec.extractLsb' 32 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 8 8 ++ (BitVec.extractLsb' 32 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 16 8 ++ (BitVec.extractLsb' 32 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 24 8) ++ ((BitVec.extractLsb' 0 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 0 8 ++ (BitVec.extractLsb' 0 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 8 8 ++ (BitVec.extractLsb' 0 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 16 8 ++ (BitVec.extractLsb' 0 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 24 8)) = (x4 ++ x5 ++ x6 ++ x7) ++ (x0 ++ x1 ++ x2 ++ x3) := by
  bv_lanes

theorem c68 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : BitVec 8) :
    BitVec.extractLsb' 64 64 (((BitVec.extractLsb' 96 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 0 8 ++ (BitVec.extractLsb' 96 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 8 8 ++ (BitVec.extractLsb' 96 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 16 8 ++ (BitVec.extractLsb' 96 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 24 8) ++ ((BitVec.extractLsb' 64 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 0 8 ++ (BitVec.extractLsb' 64 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 8 8 ++ (BitVec.extractLsb' 64 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 16 8 ++ (BitVec.extractLsb' 64 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 24 8) ++ ((BitVec.extractLsb' 32 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 0 8 ++ (BitVec.extractLsb' 32 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 8 8 ++ (BitVec.extractLsb' 32 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 16 8 ++ (BitVec.extractLsb' 32 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 24 8) ++ ((BitVec.extractLsb' 0 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 0 8 ++ (BitVec.extractLsb' 0 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 8 8 ++ (BitVec.extractLsb' 0 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 16 8 ++ (BitVec.extractLsb' 0 32 (x15 ++ x14 ++ x13 ++ x12 ++ x11 ++ x10 ++ x9 ++ x8 ++ (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 24 8)) = (x12 ++ x13 ++ x14 ++ x15) ++ (x8 ++ x9 ++ x10 ++ x11) := by
  bv_lanes

theorem cv8 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 8) :
    0#64 ++ ((BitVec.extractLsb' 32 32 (BitVec.setWidth 128 (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 0 8 ++ (BitVec.extractLsb' 32 32 (BitVec.setWidth 128 (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 8 8 ++ (BitVec.extractLsb' 32 32 (BitVec.setWidth 128 (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 16 8 ++ (BitVec.extractLsb' 32 32 (BitVec.setWidth 128 (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 24 8) ++ ((BitVec.extractLsb' 0 32 (BitVec.setWidth 128 (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 0 8 ++ (BitVec.extractLsb' 0 32 (BitVec.setWidth 128 (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 8 8 ++ (BitVec.extractLsb' 0 32 (BitVec.setWidth 128 (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 16 8 ++ (BitVec.extractLsb' 0 32 (BitVec.setWidth 128 (x7 ++ x6 ++ x5 ++ x4 ++ x3 ++ x2 ++ x1 ++ x0))).extractLsb' 24 8) =
      0#64 ++ (x4 ++ x5 ++ x6 ++ x7) ++ (x0 ++ x1 ++ x2 ++ x3) := by
  bv_lanes

theorem tr_app (y z : BitVec 32) : BitVec.truncate 64 (0#64 ++ y ++ z) = y ++ z := by
  bv_lanes

/-- Registers kept, and the callee-saved vector registers other than `v8`. -/
def KeepRegs8 (rs : List (BitVec 5)) (s0 s : State) : Prop :=
  (∀ r ∈ rs, s.readReg64 (.gpr r) = s0.readReg64 (.gpr r)) ∧
  (calleeSavedVRegs s).2 = (calleeSavedVRegs s0).2

theorem KeepRegsV.to8 {rs : List (BitVec 5)} {a b : State} (h : KeepRegsV rs a b) : KeepRegs8 rs a b :=
  ⟨h.1, by rw [h.2.2]⟩

set_option maxHeartbeats 16000000 in
theorem lhead (s : State) (sp0 bp iv c3 c5 a : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 : BitVec 8)
    (t0 ew e8c j5c : BitVec 32) (j20 j28 j60 j68 j70 j78 ja0 ja8 jb0 jb8 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218748#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = sp0)
    (hx11 : s.readReg64 (.gpr 11#5) = bp) (hx1 : s.readReg64 (.gpr 1#5) = iv)
    (hx3 : s.readReg64 (.gpr 3#5) = c3) (hx5 : s.readReg64 (.gpr 5#5) = c5) (ha : bp + iv <<< 6 = a)
    (hne : ew.ule t0 = false)
    (hk : ∀ (s' : State) (y0 y1 y2 y3 : BitVec 64), s'.pc = 0x2189d4#64 → s'.status = .Running →
      s'.spAligned = true → s'.sp = sp0 →
      s'.readReg64 (.gpr 22#5) = BitVec.setWidth 64 t0 →
      s'.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (0#16 ++ b23 ++ b22) →
      s'.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (b27 ++ b26 ++ b25 ++ b24) →
      s'.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (b31 ++ b30 ++ b29 ++ b28) →
      s'.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (b35 ++ b34 ++ b33 ++ b32) →
      s'.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (b39 ++ b38 ++ b37 ++ b36) →
      BitVec.truncate 64 (s'.readVReg128 8#5) = (b60 ++ b61 ++ b62 ++ b63) ++ (b56 ++ b57 ++ b58 ++ b59) →
      KeepRegs8 [20#5, 23#5, 24#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((c3 + iv <<< 2) ↦₃₂ᵣ t0) ∗ ((c5 + iv <<< 2) ↦₃₂ᵣ ew) ∗ ((sp0 + 0x8c#64) ↦₃₂ ew) ∗
         ((sp0 + 0x20#64) ↦₆₄ a) ∗ ((sp0 + 0x28#64) ↦₆₄ iv) ∗ ((sp0 + 0x5c#64) ↦₃₂ (0#16 ++ b17 ++ b16)) ∗
         ((sp0 + 0x60#64) ↦₆₄ ((b44 ++ b45 ++ b46 ++ b47) ++ (b40 ++ b41 ++ b42 ++ b43))) ∗
         ((sp0 + 0x68#64) ↦₆₄ ((b52 ++ b53 ++ b54 ++ b55) ++ (b48 ++ b49 ++ b50 ++ b51))) ∗
         ((sp0 + 0x70#64) ↦₆₄ ((b4 ++ b5 ++ b6 ++ b7) ++ (b0 ++ b1 ++ b2 ++ b3))) ∗
         ((sp0 + 0x78#64) ↦₆₄ ((b12 ++ b13 ++ b14 ++ b15) ++ (b8 ++ b9 ++ b10 ++ b11))) ∗
         ((sp0 + 0xa0#64) ↦₆₄ y0) ∗ ((sp0 + 0xa8#64) ↦₆₄ y1) ∗ ((sp0 + 0xb0#64) ↦₆₄ y2) ∗ ((sp0 + 0xb8#64) ↦₆₄ y3) ∗
         ((a + 0#64) ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗ ((a + 3#64) ↦₈ b3) ∗ ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗ ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7) ∗ ((a + 8#64) ↦₈ b8) ∗ ((a + 9#64) ↦₈ b9) ∗ ((a + 10#64) ↦₈ b10) ∗ ((a + 11#64) ↦₈ b11) ∗ ((a + 12#64) ↦₈ b12) ∗ ((a + 13#64) ↦₈ b13) ∗ ((a + 14#64) ↦₈ b14) ∗ ((a + 15#64) ↦₈ b15) ∗ ((a + 16#64) ↦₈ b16) ∗ ((a + 17#64) ↦₈ b17) ∗ ((a + 18#64) ↦₈ b18) ∗ ((a + 19#64) ↦₈ b19) ∗ ((a + 20#64) ↦₈ b20) ∗ ((a + 21#64) ↦₈ b21) ∗ ((a + 22#64) ↦₈ b22) ∗ ((a + 23#64) ↦₈ b23) ∗ ((a + 24#64) ↦₈ b24) ∗ ((a + 25#64) ↦₈ b25) ∗ ((a + 26#64) ↦₈ b26) ∗ ((a + 27#64) ↦₈ b27) ∗ ((a + 28#64) ↦₈ b28) ∗ ((a + 29#64) ↦₈ b29) ∗ ((a + 30#64) ↦₈ b30) ∗ ((a + 31#64) ↦₈ b31) ∗ ((a + 32#64) ↦₈ b32) ∗ ((a + 33#64) ↦₈ b33) ∗ ((a + 34#64) ↦₈ b34) ∗ ((a + 35#64) ↦₈ b35) ∗ ((a + 36#64) ↦₈ b36) ∗ ((a + 37#64) ↦₈ b37) ∗ ((a + 38#64) ↦₈ b38) ∗ ((a + 39#64) ↦₈ b39) ∗ ((a + 40#64) ↦₈ b40) ∗ ((a + 41#64) ↦₈ b41) ∗ ((a + 42#64) ↦₈ b42) ∗ ((a + 43#64) ↦₈ b43) ∗ ((a + 44#64) ↦₈ b44) ∗ ((a + 45#64) ↦₈ b45) ∗ ((a + 46#64) ↦₈ b46) ∗ ((a + 47#64) ↦₈ b47) ∗ ((a + 48#64) ↦₈ b48) ∗ ((a + 49#64) ↦₈ b49) ∗ ((a + 50#64) ↦₈ b50) ∗ ((a + 51#64) ↦₈ b51) ∗ ((a + 52#64) ↦₈ b52) ∗ ((a + 53#64) ↦₈ b53) ∗ ((a + 54#64) ↦₈ b54) ∗ ((a + 55#64) ↦₈ b55) ∗ ((a + 56#64) ↦₈ b56) ∗ ((a + 57#64) ↦₈ b57) ∗ ((a + 58#64) ↦₈ b58) ∗ ((a + 59#64) ↦₈ b59) ∗ ((a + 60#64) ↦₈ b60) ∗ ((a + 61#64) ↦₈ b61) ∗ ((a + 62#64) ↦₈ b62) ∗ ((a + 63#64) ↦₈ b63) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((c3 + iv <<< 2) ↦₃₂ᵣ t0) ∗ ((c5 + iv <<< 2) ↦₃₂ᵣ ew) ∗ ((sp0 + 0x8c#64) ↦₃₂ e8c) ∗
       ((sp0 + 0x20#64) ↦₆₄ j20) ∗ ((sp0 + 0x28#64) ↦₆₄ j28) ∗ ((sp0 + 0x5c#64) ↦₃₂ j5c) ∗
       ((sp0 + 0x60#64) ↦₆₄ j60) ∗ ((sp0 + 0x68#64) ↦₆₄ j68) ∗ ((sp0 + 0x70#64) ↦₆₄ j70) ∗ ((sp0 + 0x78#64) ↦₆₄ j78) ∗
       ((sp0 + 0xa0#64) ↦₆₄ ja0) ∗ ((sp0 + 0xa8#64) ↦₆₄ ja8) ∗ ((sp0 + 0xb0#64) ↦₆₄ jb0) ∗ ((sp0 + 0xb8#64) ↦₆₄ jb8) ∗
       ((a + 0#64) ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗ ((a + 3#64) ↦₈ b3) ∗ ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗ ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7) ∗ ((a + 8#64) ↦₈ b8) ∗ ((a + 9#64) ↦₈ b9) ∗ ((a + 10#64) ↦₈ b10) ∗ ((a + 11#64) ↦₈ b11) ∗ ((a + 12#64) ↦₈ b12) ∗ ((a + 13#64) ↦₈ b13) ∗ ((a + 14#64) ↦₈ b14) ∗ ((a + 15#64) ↦₈ b15) ∗ ((a + 16#64) ↦₈ b16) ∗ ((a + 17#64) ↦₈ b17) ∗ ((a + 18#64) ↦₈ b18) ∗ ((a + 19#64) ↦₈ b19) ∗ ((a + 20#64) ↦₈ b20) ∗ ((a + 21#64) ↦₈ b21) ∗ ((a + 22#64) ↦₈ b22) ∗ ((a + 23#64) ↦₈ b23) ∗ ((a + 24#64) ↦₈ b24) ∗ ((a + 25#64) ↦₈ b25) ∗ ((a + 26#64) ↦₈ b26) ∗ ((a + 27#64) ↦₈ b27) ∗ ((a + 28#64) ↦₈ b28) ∗ ((a + 29#64) ↦₈ b29) ∗ ((a + 30#64) ↦₈ b30) ∗ ((a + 31#64) ↦₈ b31) ∗ ((a + 32#64) ↦₈ b32) ∗ ((a + 33#64) ↦₈ b33) ∗ ((a + 34#64) ↦₈ b34) ∗ ((a + 35#64) ↦₈ b35) ∗ ((a + 36#64) ↦₈ b36) ∗ ((a + 37#64) ↦₈ b37) ∗ ((a + 38#64) ↦₈ b38) ∗ ((a + 39#64) ↦₈ b39) ∗ ((a + 40#64) ↦₈ b40) ∗ ((a + 41#64) ↦₈ b41) ∗ ((a + 42#64) ↦₈ b42) ∗ ((a + 43#64) ↦₈ b43) ∗ ((a + 44#64) ↦₈ b44) ∗ ((a + 45#64) ↦₈ b45) ∗ ((a + 46#64) ↦₈ b46) ∗ ((a + 47#64) ↦₈ b47) ∗ ((a + 48#64) ↦₈ b48) ∗ ((a + 49#64) ↦₈ b49) ∗ ((a + 50#64) ↦₈ b50) ∗ ((a + 51#64) ↦₈ b51) ∗ ((a + 52#64) ↦₈ b52) ∗ ((a + 53#64) ↦₈ b53) ∗ ((a + 54#64) ↦₈ b54) ∗ ((a + 55#64) ↦₈ b55) ∗ ((a + 56#64) ↦₈ b56) ∗ ((a + 57#64) ↦₈ b57) ∗ ((a + 58#64) ↦₈ b58) ∗ ((a + 59#64) ↦₈ b59) ∗ ((a + 60#64) ↦₈ b60) ∗ ((a + 61#64) ↦₈ b61) ∗ ((a + 62#64) ↦₈ b62) ∗ ((a + 63#64) ↦₈ b63) ∗ F) post := by
  subst hsp
  have hcode := chain_hasCode
  wp_sym_steps 59
  wp_sym_steps 104
  simp only [hz1, hz2, hw32, hw64, h5c]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range', List.forIn_cons,
    List.forIn_nil, Id.run_pure, bind_pure, pure_bind, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.zero_add]
  simp only [rvw]
  rw [c60 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55, c68 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55, c60 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15, c68 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15, cv8 b56 b57 b58 b59 b60 b61 b62 b63]
  refine Sched.pre_eq ?_ (hk _ (b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0) (b15 ++ b14 ++ b13 ++ b12 ++ b11 ++ b10 ++ b9 ++ b8) (b47 ++ b46 ++ b45 ++ b44 ++ b43 ++ b42 ++ b41 ++ b40) (b55 ++ b54 ++ b53 ++ b52 ++ b51 ++ b50 ++ b49 ++ b48) (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp only [wp_norm]; exact hd28 _ _) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm, tr_app]) ?_)
  · exact Eq.refl _
  · refine ⟨fun r hr => ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

end Harness.Sha2.Chain16
