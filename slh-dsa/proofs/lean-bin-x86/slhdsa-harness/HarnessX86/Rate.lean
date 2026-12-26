/- SHAKE absorption across the 136-byte rate, including the CALL and reset.
The WOTS stream leaves RBX, RSP, R8 and R12–R14 live over a boundary.
The emitted code saves R8 in RBP for the duration of the permutation. -/
import HarnessX86.Pad
import HarnessX86.Feed16
import HarnessX86.Feed24
import HarnessX86.Feed32
import HarnessX86.Spill
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000


def rateRegs (s t : State) : Prop :=
  t.regs 3 = s.regs 3 ∧ t.regs 4 = s.regs 4 ∧ t.regs 8 = s.regs 8 ∧
  t.regs 12 = s.regs 12 ∧ t.regs 13 = s.regs 13 ∧ t.regs 14 = s.regs 14

theorem rateRegs.trans {s t u : State} (h : rateRegs s t) (g : rateRegs t u) : rateRegs s u :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.1.trans h.2.2.1,g.2.2.2.1.trans h.2.2.2.1,
    g.2.2.2.2.1.trans h.2.2.2.2.1,g.2.2.2.2.2.trans h.2.2.2.2.2⟩

theorem held.rate {s t : State} (h : held 15 s t) : rateRegs s t :=
  ⟨h 3 (by decide) (by decide),h 4 (by decide) (by decide),h 8 (by decide) (by decide),
    h 12 (by decide) (by decide),h 13 (by decide) (by decide),h 14 (by decide) (by decide)⟩

def AtRate (l : ByteLoop) (ret : Nat) : Prop :=
  ∀ (s : State) (sp i : Nat),
    s.rip = BitVec.ofNat 64 l.head → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs 15 = BitVec.ofNat 64 i → s.regs 0 = 135 → i < l.len →
    248 ≤ sp → sp+l.dst+208 ≤ 2^47 → s.mem.accessible (sp-248) (248+l.dst+208) true →
    s.mem.readLE (sp+l.dst+200) 8 = 135 →
    ReachesRet image 0x21a3c0 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+l.dst) ∧
      t.regs 5 = s.regs 8 ∧ t.regs 3 = s.regs 3 ∧ t.regs 12 = s.regs 12 ∧
      t.regs 13 = s.regs 13 ∧ t.regs 14 = s.regs 14 ∧ t.regs 15 = s.regs 15 ∧
      t.mem = (feedAt s.mem (sp+l.dst) 135 (s.mem.bytes (sp+l.disp+i))).writeLE (sp-8) 8 ret

def ResetRate (l : ByteLoop) (ret : Nat) : Prop :=
  ∀ (s : State) (sp : Nat),
    s.rip = BitVec.ofNat 64 ret → s.regs 4 = BitVec.ofNat 64 sp →
    sp+l.dst+208 ≤ 2^47 → s.mem.accessible (sp+l.dst+200) 8 true →
    ReachesRet image (BitVec.ofNat 64 l.latch) s fun t =>
      t.regs 0 = 0 ∧ t.regs 15 = s.regs 15 ∧ t.regs 8 = s.regs 5 ∧
      t.regs 3 = s.regs 3 ∧ t.regs 4 = s.regs 4 ∧ t.regs 12 = s.regs 12 ∧
      t.regs 13 = s.regs 13 ∧ t.regs 14 = s.regs 14 ∧
      t.mem = s.mem.writeLE (sp+l.dst+200) 8 0

structure RateCode (l : ByteLoop) (ret : Nat) : Prop where
  reg : l.idx = 15
  src : l.src = 4
  len : 0 < l.len
  apart : l.disp + l.len ≤ l.dst
  live : 0x21a3c0+1382 ≤ ret ∧ ret < 2^47
  body : Body l
  latch : Latch l
  last : AtRate l ret
  reset : ResetRate l ret

macro "rate_edge " latch:num : tactic => `(tactic| (
  refine ⟨rfl,rfl,by decide,by decide,by decide,?_,?_,?_,?_⟩
  · assumption
  · assumption
  · intro s sp i pc h4 hi h0 hlen lo up hw hm
    simp only [Nat.add_assoc,Nat.reduceAdd] at hlen hm up hw ⊢
    janus64_run until [0x21a3c0]
    refine ⟨by bv_omega,by bv_omega,?_⟩
    rw [zextFeed,Nat.add_comm i]
    rfl
  · intro s sp pc h4 up hw
    simp only [Nat.add_assoc,Nat.reduceAdd] at up hw ⊢
    janus64_run until [$latch]))

macro "rate_edge " latch:num : tactic => `(tactic| (
  refine ⟨rfl,rfl,by decide,by decide,by decide,?_,?_,?_,?_⟩
  · assumption
  · assumption
  · intro s sp i pc h4 hi h0 hlen lo up hw hm
    simp only [Nat.add_assoc,Nat.reduceAdd] at hlen hm up hw ⊢
    janus64_run until [0x21a3c0]
    refine ⟨by bv_omega,by bv_omega,?_⟩
    rw [zextFeed,Nat.add_comm i]
    rfl
  · intro s sp pc h4 up hw
    simp only [Nat.add_assoc,Nat.reduceAdd] at up hw ⊢
    janus64_run until [$latch]))

theorem wots_rate16 : RateCode wots16_4 0x21ca0c := by
  have := wots16_4_body
  have := wots16_4_latch
  rate_edge 0x21c9b0

theorem wots_rate24 : RateCode wots24_4 0x2202df := by
  have := wots24_4_body
  have := wots24_4_latch
  rate_edge 0x220280

theorem wots_rate32 : RateCode wots32_4 0x223b4c := by
  have := wots32_4_body
  have := wots32_4_latch
  rate_edge 0x223af0

end HarnessX86.Process
