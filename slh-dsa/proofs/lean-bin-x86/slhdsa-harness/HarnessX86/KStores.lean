/- Scatter the calculated root and seed material into both key arrays.
The public key has a fixed stack offset, not an offset dependent on n. -/
import HarnessX86.KBuffers
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace K
variable {k : K} {r : Row} {s t u : State} {sp : Nat} {p : Spec.Params}

def storeMem (k : K) (m : Memory) (sp : Nat) : Memory :=
  let dst := sp+k.gap
  let first := m.readLE (sp+k.frame) k.n
  let prf := m.readLE (src+k.n) k.n
  let seed := m.readLE (src+2*k.n) k.n
  let root := m.readLE (sp+k.root) k.n
  let m := m.writeLE dst k.n first
  let m := m.writeLE (dst+k.n) k.n prf
  let m := m.writeLE (dst+2*k.n) k.n seed
  let m := m.writeLE (dst+3*k.n) k.n root
  let m := m.writeLE (dst+128) k.n seed
  m.writeLE (dst+128+k.n) k.n root

def Store (k : K) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 k.nodeRet → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs 3 = BitVec.ofNat 64 (sp+k.gap+128) → s.regs 14 = BitVec.ofNat 64 (sp+k.gap) →
    s.regs 15 = BitVec.ofNat 64 (sp+k.frame) → bssEnd ≤ sp → sp+k.gap+192 ≤ 2^47 →
    s.mem.accessible sp (k.gap+192) true → s.mem.accessible src 96 false →
    ReachesRet image (BitVec.ofNat 64 k.storesEnd) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.mem = k.storeMem s.mem sp

macro "k_store " st:ident base:ident head:num : tactic => `(tactic| (
  intro $st $base pc h4 h3 h14 h15 lo hi hw ha
  simp [src,bssEnd,inputBase,inputSize,Nat.add_assoc] at h3 h14 h15 lo hi hw ha
  janus64_run until [$head]
  all_goals simp [storeMem,n,X.n,W.n,src,Nat.add_assoc]))

theorem store16 : Store kg16 := by k_store s sp 0x223c79
theorem store24 : Store kg24 := by
  k_store s sp 0x223d50
  rw [highFirst _ s.mem (sp+128) (sp+96) 8,
      highFirst _ s.mem (sp+152) (src+24) 8,
      highFirst _ s.mem (sp+176) (src+48) 8,
      highFirst _ s.mem (sp+200) (sp+8) 8,
      lowFirst _ s.mem (sp+256) (src+48) 8,
      lowFirst _ s.mem (sp+280) (sp+8) 8]
theorem store32 : Store kg32 := by
  k_store s sp 0x223e25
  rw [highFirst _ s.mem (sp+160) (sp+112) 16,
      highFirst _ s.mem (sp+192) (src+32) 16,
      highFirst _ s.mem (sp+224) (src+64) 16,
      highFirst _ s.mem (sp+256) (sp+16) 16,
      lowFirst _ s.mem (sp+288) (src+64) 16,
      lowFirst _ s.mem (sp+320) (sp+16) 16]

end K
end HarnessX86.Process
