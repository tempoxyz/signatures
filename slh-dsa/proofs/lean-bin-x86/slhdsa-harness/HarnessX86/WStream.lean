/- Copy the fixed-width endpoint to the input block; load the position of
the public-key accumulator and recover the layer and tree registers. -/
import HarnessX86.WPoint
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}

structure Live (w : W) (z : Args) (s : State) : Prop where
  r3 : s.regs 3 = BitVec.ofNat 64 (z.base+w.b)
  r4 : s.regs 4 = BitVec.ofNat 64 z.base
  r8 : s.regs 8 = BitVec.ofNat 64 z.tree
  r12 : s.regs 12 = BitVec.ofNat 64 z.layer
  r13 : s.regs 13 = BitVec.ofNat 64 (z.base+w.a)
  r14 : s.regs 14 = BitVec.ofNat 64 z.seed

theorem Live.pass (h : Live w z s) (v : rateRegs s t) : Live w z t :=
  ⟨v.1.trans h.r3,v.2.1.trans h.r4,v.2.2.1.trans h.r8,v.2.2.2.1.trans h.r12,
   v.2.2.2.2.1.trans h.r13,v.2.2.2.2.2.trans h.r14⟩

def Pack (w : W) : Prop :=
  ∀ (s : State) (z : Args) (i : Nat), s.rip = BitVec.ofNat 64 w.done → Core w z s i →
    z.base%16 = 0 → z.base+w.acc+208 ≤ 2^47 → s.mem.accessible z.base (w.acc+208) true →
    s.mem.readLE (z.base+w.lSlot) 4 = z.layer → s.mem.readLE (z.base+w.tSlot) 8 = z.tree →
    z.layer < 2^32 → ReachesRet image (BitVec.ofNat 64 w.last.head) s fun t =>
      Live w z t ∧ t.regs 15 = 0 ∧
      t.regs 0 = BitVec.ofNat 64 (s.mem.readLE (z.base+w.acc+200) 8) ∧
      t.mem = copyMem s.mem (z.base+w.a) (z.base+w.x) w.n

macro "w_pack " head:num " via " store:ident : tactic => `(tactic| (
  intro s z i pc h hal up hw l t hl
  obtain ⟨h3,h4,h5,h13,h14⟩ := h
  simp [n,Nat.add_assoc] at h3 h13 up hw l t ⊢
  have align : ∀ k : Nat, (z.base+k)%16 = k%16 := by
    intro k; rw [Nat.add_mod,hal,Nat.zero_add,Nat.mod_mod]
  janus64_run [align] until [$head]
  refine ⟨?_,?_⟩
  · constructor <;> simp [setRegF,h3,h4,h13,h14] <;> bv_omega
  · exact $store s.mem _ _))

theorem pack16 : Pack w16 := by w_pack 0x21c9b9 via store16
theorem pack24 : Pack w24 := by w_pack 0x220289 via store24
theorem pack32 : Pack w32 := by w_pack 0x223af9 via store32

end W
end HarnessX86.Process
