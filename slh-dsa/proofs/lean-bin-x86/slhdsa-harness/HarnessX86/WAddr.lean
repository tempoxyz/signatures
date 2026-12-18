/- Serialize the changing WOTS+ chain address, reusing the loop invariants for
the big-endian layer, tree, type and keypair slots. -/
import HarnessX86.WConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace W
open Janus.Arm64 (revBytesNat)
variable {w : W} {z : Args} {s t u : State} {i j : Nat}

def kept (s t : State) : Prop :=
  t.regs 3 = s.regs 3 ∧ t.regs 4 = s.regs 4 ∧ t.regs 5 = s.regs 5 ∧
  t.regs 12 = s.regs 12 ∧ t.regs 13 = s.regs 13 ∧ t.regs 14 = s.regs 14

theorem kept.trans (h : kept s t) (g : kept t u) : kept s u :=
  ⟨g.1.trans h.1,g.2.1.trans h.2.1,g.2.2.1.trans h.2.2.1,g.2.2.2.1.trans h.2.2.2.1,
    g.2.2.2.2.1.trans h.2.2.2.2.1,g.2.2.2.2.2.trans h.2.2.2.2.2⟩

theorem kept.ofHeld (h : held 15 s t) : kept s t :=
  ⟨h 3 (by decide) (by decide),h 4 (by decide) (by decide),h 5 (by decide) (by decide),
    h 12 (by decide) (by decide),h 13 (by decide) (by decide),h 14 (by decide) (by decide)⟩

theorem kept.ofSaved (h : saved s t) (h4 : t.regs 4 = s.regs 4) : kept s t :=
  ⟨h.r3,h4,h.r5,h.r12,h.r13,h.r14⟩

theorem Core.pass (h : Core w z s i) (e : kept s t) : Core w z t i :=
  ⟨e.1.trans h.r3,e.2.1.trans h.r4,e.2.2.1.trans h.r5,e.2.2.2.2.1.trans h.r13,
    e.2.2.2.2.2.trans h.r14⟩

theorem kept.idx (h : kept s t) : t.regs 12 = s.regs 12 := h.2.2.2.1

def messageAddr (z : Args) (i j : Nat) : Spec.Adrs := { z.addr with word2 := i, word3 := j }

def addrWords (m : Memory) (b : Nat) (z : Args) (i j : Nat) : Memory :=
  let m0 := m.writeLE b 4 (revBytesNat 4 z.layer)
  let m1 := m0.writeLE (b+4) 4 0
  let m2 := m1.writeLE (b+8) 8 (revBytesNat 8 z.tree)
  let m3 := m2.writeLE (b+16) 4 0
  let m4 := m3.writeLE (b+20) 4 (revBytesNat 4 z.kp)
  let m5 := m4.writeLE (b+24) 4 (i*2^24)
  m5.writeLE (b+28) 4 (revBytesNat 4 j)

theorem small_rev (i : Nat) (h : i < 256) : revBytesNat 4 i = i*2^24 := by
  simp [revBytesNat,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]

theorem addrWords_ok (m : Memory) (b : Nat) (z : Args) (i j : Nat)
    (hi : i < 256) (ht : z.tree < 2^64) :
    outBytes (addrWords m b z i j) b 32 = (messageAddr z i j).bytes := by
  unfold addrWords messageAddr Args.addr Spec.Adrs.bytes Spec.WOTS_HASH
  simp only
  rw [toByte64 z.tree ht,← small_rev i hi]
  rw [out_join _ b 28 4,out_stable _ _ _ _ _ _ (by omega),out_store,
      out_join _ b 24 4,out_stable _ _ _ _ _ _ (by omega),out_store,
      out_join _ b 20 4,out_stable _ _ _ _ _ _ (by omega),out_store,
      out_join _ b 16 4,out_stable _ _ _ _ _ _ (by omega),out_store,
      out_join _ b 8 8,out_stable _ _ _ _ _ _ (by omega),out_store,
      out_join _ b 4 4,out_stable _ _ _ _ _ _ (by omega),out_store,out_store]
  simp only [leBytes_rev,List.append_assoc]
  rfl

theorem addrWords_frame (m : Memory) (b : Nat) (z : Args) (i j : Nat) :
    MemFrame m (addrWords m b z i j) [(b,b+32)] := by
  unfold addrWords
  repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
  exact MemFrame.refl _ _

def Clear (w : W) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 w.body → s.regs 4 = BitVec.ofNat 64 sp →
    sp%16 = 0 → sp+w.a+208 ≤ 2^47 → s.mem.accessible (sp+w.a) 208 true →
    ReachesRet image (BitVec.ofNat 64 w.first.head) s fun t =>
      kept s t ∧ t.regs 0 = 0 ∧ t.regs 15 = 0 ∧ t.mem = zeroBlocks s.mem (sp+w.a) 13

def Serialize (w : W) : Prop :=
  ∀ (s : State) (z : Args) (i j : Nat),
    s.rip = BitVec.ofNat 64 w.first.done → s.regs 4 = BitVec.ofNat 64 z.base →
    s.regs 5 = BitVec.ofNat 64 (i*2^24) → s.regs 12 = BitVec.ofNat 64 j →
    i < 256 → j < 15 → z.base+w.b+32 ≤ 2^47 → s.mem.accessible z.base (w.b+32) true →
    PreWords w z s.mem →
    ReachesRet image (BitVec.ofNat 64 w.second.head) s fun t =>
      kept s t ∧ t.regs 0 = s.regs 0 ∧ t.regs 15 = 0 ∧ t.mem = addrWords s.mem (z.base+w.b) z i j

end W
end HarnessX86.Process
