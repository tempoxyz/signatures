/- Precompute the invariant words of the big-endian WOTS_HASH address. -/
import HarnessX86.WInstall
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}

def prepareM (w : W) (m : Memory) (z : Args) : Memory :=
  let m := m.writeLE (z.base+w.lBE) 4 (revBytesNat 4 z.layer)
  let m := m.writeLE (z.base+w.treeBE) 8 (revBytesNat 8 z.tree)
  let m := m.writeLE (z.base+w.typBE) 4 0
  let m := m.writeLE (z.base+w.kpBE) 4 (revBytesNat 4 z.kp)
  let m := if w.n = 16 then m.writeLE (z.base+w.skSlot) 8 z.sk
           else m.writeLE (z.base+w.lSlot) 4 z.layer
  let m := m.writeLE (z.base+w.tSlot) 8 z.tree
  m.writeLE (z.base+w.kSlot) 4 z.kp

theorem prepare_frame (d : Shape w) (m : Memory) (z : Args) :
    MemFrame m (w.prepareM m z) [(z.base,z.base+96)] := by
  have a := d.layout
  have b := d.dynamic
  have x := d.good.2.2.2.1
  unfold prepareM
  simp only
  split
  all_goals
    repeat apply memFrame_write_in _ _ _ _ (by simp [lBE,typBE];intros;omega)
    exact MemFrame.refl _ _

def Hoist (w : W) : Prop :=
  ∀ (s : State) (z : Args) (a : Nat), s.rip = BitVec.ofNat 64 w.seeded →
    s.regs 4 = BitVec.ofNat 64 z.base → SavedIn w z a s → Early w z s.mem →
    z.layer < 2^32 → z.kp < 2^32 → z.sk < 2^47 → z.tree < 2^64 →
    z.base+96 ≤ a → a+20 ≤ 2^47 → s.mem.accessible z.base 96 true →
    s.mem.accessible a 20 false → s.mem.readLE (a+12) 4 = 0 →
    ReachesRet image (BitVec.ofNat 64 w.outer) s fun t =>
      Ready w z t 0 ∧ t.mem = w.prepareM s.mem z

macro "w_hoist " head:num : tactic => `(tactic| (
  intro s z a pc h4 regs early hl hk hs ht lo hi hw ha typ
  obtain ⟨h3,h5,h12,h13,h14,h15⟩ := regs
  obtain ⟨_,lay,sk⟩ := early
  simp [n] at h12 h13 h15 lay sk
  have hly : revBytesNat 4 z.layer < 2^32 := rev_bound _ _
  have hkp : revBytesNat 4 z.kp < 2^32 := rev_bound _ _
  janus64_run until [$head]
  refine ⟨?_,?_⟩
  · refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
      simp [setRegF,n,h4,h12,h13,h14,h15,h5] <;> bv_omega
  all_goals
    simp only [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hly,Nat.mod_eq_of_lt hkp,Nat.mod_eq_of_lt ht]
    all_goals rfl))

theorem hoist16 : Hoist w16 := by w_hoist 0x21c6ae
theorem hoist24 : Hoist w24 := by w_hoist 0x21fec0
theorem hoist32 : Hoist w32 := by w_hoist 0x22375e

end W
end HarnessX86.Process
