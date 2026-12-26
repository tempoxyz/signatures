/- The leaf sets WOTS_HASH and keypair i, then calls WOTS+ with a pointer to
the 28-byte Rust address record. -/
import HarnessX86.XConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace X
variable {x : X} {z : Args} {s t u : State} {i j h : Nat}

def leafMem (x : X) (m : Memory) (z : Args) (i : Nat) :=
  let m := m.writeLE (z.sp+16) 4 z.layer
  let m := m.writeLE (z.sp+8) 8 z.tree
  let m := m.writeLE (z.sp+20) 4 0
  let m := m.writeLE (z.sp+24) 4 i
  let m := m.writeLE (z.sp+28) 8 0
  m.writeLE (z.sp-8) 8 x.epilogue

def Leaf (x : X) : Prop :=
  ∀ (z : Args) (s : State) (i : Nat), s.rip = BitVec.ofNat 64 x.leaf → In z s i 0 →
    8 ≤ z.sp → z.sp+36 ≤ 2^47 → i < 2^32 → z.layer < 2^32 →
    s.mem.accessible (z.sp-8) 44 true →
    ReachesRet image (BitVec.ofNat 64 x.w.entry) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7 = BitVec.ofNat 64 z.d ∧
      t.regs 6 = BitVec.ofNat 64 z.sk ∧ t.regs 2 = BitVec.ofNat 64 z.seed ∧
      t.regs 1 = BitVec.ofNat 64 (z.sp+8) ∧ t.mem = x.leafMem s.mem z i

macro "x_leaf " head:num : tactic => `(tactic| (
  rintro z s i pc ⟨⟨h7,h6,h2,h1,h8,h9⟩,h4,h3⟩ lo hi ht hl hw
  janus64_run until [$head]
  rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt ht]
  all_goals repeat' first | constructor | bv_omega | rfl))

theorem leaf16 : Leaf x16 := by x_leaf 0x21c600
theorem leaf24 : Leaf x24 := by x_leaf 0x21fe00
theorem leaf32 : Leaf x32 := by x_leaf 0x2236b0

end X
end HarnessX86.Process
