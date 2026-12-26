/- WOTS+ prologue: stack layout and first call to SHAKE::start. -/
import HarnessX86.WOuter
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}

def pushes : List Nat := [3,12,13,14,15,5]

def pkAddr (m : Memory) (b : Nat) (z : Args) :=
  let m := m.writeLE (b+8) 4 z.layer
  let m := m.writeLE b 8 z.tree
  let m := m.writeLE (b+12) 4 1
  let m := m.writeLE (b+16) 4 z.kp
  m.writeLE (b+20) 8 0

def storeArgs (w : W) (m : Memory) (z : Args) :=
  if w.n = 16 then
    (m.writeLE (z.base+w.dSlot) 8 z.d).writeLE (z.base+w.lSlot) 4 z.layer
  else (m.writeLE (z.base+w.skSlot) 8 z.sk).writeLE (z.base+w.dSlot) 8 z.d

def setupM (w : W) (s : State) (z : Args) :=
  let m := spill s (z.base+w.acc+208) pushes
  let m := w.storeArgs m z
  (pkAddr m (z.base+w.a) z).writeLE (z.base-8) 8 w.seeded

structure SavedIn (w : W) (z : Args) (a : Nat) (s : State) : Prop where
  r3 : s.regs 3 = BitVec.ofNat 64 a
  r5 : s.regs 5 = BitVec.ofNat 64 z.kp
  r12 : s.regs 12 = BitVec.ofNat 64 (if w.n = 16 then z.tree else z.layer)
  r13 : s.regs 13 = BitVec.ofNat 64 (z.base+w.a)
  r14 : s.regs 14 = BitVec.ofNat 64 z.seed
  r15 : s.regs 15 = BitVec.ofNat 64 (if w.n = 16 then z.sk else z.tree)

theorem SavedIn.pass {a : Nat} (k : SavedIn w z a s) (v : saved s t) : SavedIn w z a t :=
  ⟨v.r3.trans k.r3,v.r5.trans k.r5,v.r12.trans k.r12,v.r13.trans k.r13,v.r14.trans k.r14,v.r15.trans k.r15⟩

def Enter (w : W) : Prop :=
  ∀ (s : State) (z : Args) (a : Nat), s.rip = BitVec.ofNat 64 w.entry →
    s.regs 4 = BitVec.ofNat 64 (z.base+w.frame-8) → s.regs 7 = BitVec.ofNat 64 z.d →
    s.regs 6 = BitVec.ofNat 64 z.sk → s.regs 2 = BitVec.ofNat 64 z.seed →
    s.regs 1 = BitVec.ofNat 64 a → 8 ≤ z.base → z.base+w.frame ≤ a → a+20 ≤ 2^47 →
    z.d < 2^47 → z.sk < 2^47 → z.layer < 2^32 → z.kp < 2^32 →
    s.mem.accessible (z.base-8) (8+w.frame) true → s.mem.accessible a 20 false →
    s.mem.readLE a 8 = z.tree → s.mem.readLE (a+8) 4 = z.layer → s.mem.readLE (a+16) 4 = z.kp →
    ReachesRet image (BitVec.ofNat 64 w.hash.seed) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.base-8) ∧ t.regs 7 = BitVec.ofNat 64 (z.base+w.acc) ∧
      t.regs 6 = BitVec.ofNat 64 z.seed ∧ t.regs 2 = BitVec.ofNat 64 (z.base+w.a) ∧
      SavedIn w z a t ∧ t.mem = w.setupM s z

macro "w_entry " p:num : tactic => `(tactic| (
  intro s z a pc h4 h7 h6 h2 h1 lo away hi hd hs hl hk hw ha ht ly kp
  simp [frame] at h4 away hw
  janus64_run until [$p]
  refine ⟨by bv_omega,by bv_omega,by bv_omega,?_,?_⟩
  · constructor <;> simp [setRegF,n] <;> bv_omega
  · rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt hk]
    all_goals rfl))

theorem enter16 : Enter w16 := by w_entry 0x21c200
theorem enter24 : Enter w24 := by w_entry 0x21fa20
theorem enter32 : Enter w32 := by w_entry 0x2232d0

end W
end HarnessX86.Process
