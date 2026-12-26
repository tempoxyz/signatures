/- Both directions of the sponge copy, interleaved with the third feed loop. -/
import HarnessX86.WFirst
import HarnessX86.WBlocks
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}


def Dup (p r toR fromR : Nat) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 p → s.regs 4 = BitVec.ofNat 64 sp →
    8 ≤ sp → sp ≤ 2^47 → s.mem.accessible (sp-8) 8 true →
    s.mem.accessible 0x227da0 8 false → s.mem.readLE 0x227da0 8 = 0x205990 →
    ReachesRet image (0x205990#64) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = s.regs toR ∧
      t.regs 6 = s.regs fromR ∧ t.regs 2 = 208 ∧ saved s t ∧
      t.mem = s.mem.writeLE (sp-8) 8 r

def EnterMsg (w : W) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 w.cloned → s.regs 4 = BitVec.ofNat 64 sp →
    sp+w.b+208 ≤ 2^47 → s.mem.accessible (sp+w.b) 208 true →
    ReachesRet image (BitVec.ofNat 64 w.third.head) s fun t =>
      t.regs 0 = BitVec.ofNat 64 (s.mem.readLE (sp+w.b+200) 8) ∧
      t.regs 15 = 0 ∧ kept s t ∧ t.mem = s.mem

theorem Dup.run {p r toR fromR : Nat} (h : Dup p r toR fromR) (e : Env w z s.mem)
    (pc : s.rip = BitVec.ofNat 64 p) (h4 : s.regs 4 = BitVec.ofNat 64 z.base)
    (d a : Nat) (toD : s.regs toR = BitVec.ofNat 64 (z.base+d))
    (fromA : s.regs fromR = BitVec.ofNat 64 (z.base+a)) (hr : r < 2^47)
    (hd : 96 ≤ d) (hd' : d+208 ≤ w.acc) (ha : a+208 ≤ w.acc)
    (hne : a+208 ≤ d ∨ d+208 ≤ a) :
    ReachesRet image (BitVec.ofNat 64 r) s fun t =>
      kept s t ∧ MemFrame s.mem t.mem (w.live z.base) ∧
      sponge t.mem (z.base+d) = sponge s.mem (z.base+a) := by
  have lo := e.lo
  have top := e.top
  have hf : w.frame = w.acc+264 := rfl
  have hg := e.const.copy
  have hw : s.mem.accessible (z.base-8) 8 true := e.wr (by omega) (by omega)
  refine Process.chain (h s z.base pc h4 (by omega) (by omega) hw hg.1 hg.2) ?_
  rintro t pt ⟨t4,t7,t6,t2,st,mt⟩
  refine (copy_call s t z.base (z.base+d) (z.base+a) r pt t4 (t7.trans toD) (t6.trans fromA)
    t2 mt (by omega) (by omega) hr (by omega) (by omega) (by omega) (by omega) (by omega)
    (e.wr (by omega) (by omega)) (e.rd (by omega) (by omega)) hw).mono ?_
  rintro u ⟨u4,su,fu,eu⟩
  exact ⟨kept.ofSaved (st.trans su) (u4.trans h4.symm),fu.mono (by simp [live]; intros;omega),eu⟩

structure Middle (w : W) : Prop extends First w where
  forward : Dup w.second.done w.cloned 3 13
  enter : EnterMsg w
  third : Body w.three
  thirdL : Latch w.three
  back : Dup w.third.done w.copied 13 3

macro "clone_digest" : tactic => `(tactic| (
  intro s sp pc h4 lo hs hw ha got
  janus64_run until [0x205990]
  exact ⟨by bv_omega, by simp [saved,setRegF]⟩))

macro "message_loop " head:num : tactic => `(tactic| (
  intro s sp pc h4 up hw
  simp only [Nat.add_assoc,Nat.reduceAdd] at up hw ⊢
  janus64_run until [$head]
  simp [kept,setRegF]))

theorem mid16 : Middle w16 := by
  refine ⟨⟨shape16,clear16,ser16,wots16_1_body,wots16_1_latch,wots16_2_body,wots16_2_latch⟩,
    ?_,?_,wots16_3_body,wots16_3_latch,?_⟩
  · clone_digest
  · message_loop 0x21c8b9
  · clone_digest

theorem mid24 : Middle w24 := by
  refine ⟨⟨shape24,clear24,ser24,wots24_1_body,wots24_1_latch,wots24_2_body,wots24_2_latch⟩,
    ?_,?_,wots24_3_body,wots24_3_latch,?_⟩
  · clone_digest
  · message_loop 0x220119
  · clone_digest

theorem mid32 : Middle w32 := by
  refine ⟨⟨shape32,clear32,ser32,wots32_1_body,wots32_1_latch,wots32_2_body,wots32_2_latch⟩,
    ?_,?_,wots32_3_body,wots32_3_latch,?_⟩
  · clone_digest
  · message_loop 0x223999
  · clone_digest

end W
end HarnessX86.Process
