/- Short squeeze loops in the inlined 192- and 256-bit digests. -/
import HarnessX86.HashCode
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000


theorem and_m7 : ∀ i, i < 136 → i &&& 7 = i % 8 := by decide +kernel

theorem copy_single (m : Memory) (d a : Nat) :
    m.writeLE d 1 (m.readLE a 1) = copyMem m d a 1 := by
  refine mem_ext rfl (fun x => ?_)
  simp only [writeLE,copyMem,readLE_one]
  split
  next h => rw [show x = d by omega];simp
  · rfl

theorem copy_out (m : Memory) (d a n : Nat) :
    outBytes (copyMem m d a n) d n = outBytes m a n := by
  rw [← out_read, ← out_read m]
  exact congrArg (fun v => leBytes v n) (copy_read m d a n 0 n (by omega))

def PullBodyAt (pc stop dst off n limit : Nat) : Prop :=
  ∀ (s : State) (sp i : Nat),
    s.rip = BitVec.ofNat 64 pc → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs 0 = BitVec.ofNat 64 i → s.regs 15 = BitVec.ofNat 64 i → i < n →
    sp+limit ≤ 2^47 → s.mem.accessible sp limit true →
    ReachesRet image (BitVec.ofNat 64 (if i+1 = n then stop else pc)) s fun t =>
      t.regs 4 = s.regs 4 ∧ t.regs 3 = s.regs 3 ∧ t.regs 5 = s.regs 5 ∧ t.regs 13 = s.regs 13 ∧ t.regs 12 = s.regs 12 ∧ t.regs 14 = s.regs 14 ∧
      t.regs 0 = BitVec.ofNat 64 (i+1) ∧ t.regs 15 = BitVec.ofNat 64 (i+1) ∧
      t.mem = copyMem s.mem (sp+dst+i) (sp+off+i) 1

abbrev PullBody (pc stop off n : Nat) : Prop := PullBodyAt pc stop 0 off n (off+n)

theorem pull24 : PullBody 0x21e3e4 0x21e3fe 232 24 := by
  intro s sp i pc h4 h0 h15 hi hs hw
  have h8 := and_m8 i (by omega)
  have h7 := and_m7 i (by omega)
  janus64_run [h8,h7] until [0x21e3fe,0x21e3e4]
  all_goals
    first | rw [ite_eq_left (by omega : i+1 = 24)] | rw [ite_eq_right (by omega : i+1 ≠ 24)]
    refine ReachesRet.done rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    rw [show i%8+(8*(i/8)+(sp+232)) = sp+232+i by omega,copy_single]
    rfl

theorem pull_loop_at {pc stop dst off n limit : Nat} (step : PullBodyAt pc stop dst off n limit)
    (sep : dst+n ≤ off ∨ off+n ≤ dst) (sp : Nat) (hs : sp+limit ≤ 2^47) (k : Nat) :
    ∀ (s : State) (i : Nat), i+k = n →
      s.rip = BitVec.ofNat 64 (if i=n then stop else pc) →
      s.regs 4 = BitVec.ofNat 64 sp → s.regs 0 = BitVec.ofNat 64 i →
      s.regs 15 = BitVec.ofNat 64 i → s.mem.accessible sp limit true →
      ReachesRet image (BitVec.ofNat 64 stop) s fun t =>
        t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 3 = s.regs 3 ∧ t.regs 5 = s.regs 5 ∧
        t.regs 13 = s.regs 13 ∧ t.regs 12 = s.regs 12 ∧ t.regs 14 = s.regs 14 ∧ t.mem = copyMem s.mem (sp+dst+i) (sp+off+i) k := by
  induction k with
  | zero =>
    intro s i hi hp h4 h0 h15 hw
    rw [ite_eq_left (by omega : i = n)] at hp
    refine ReachesRet.done hp ⟨h4,rfl,rfl,rfl,rfl,rfl,?_⟩
    refine mem_ext rfl (fun a => ?_)
    exact (ite_eq_right (by omega)).symm
  | succ k ih =>
    intro s i hi hp h4 h0 h15 hw
    rw [ite_eq_right (by omega : i ≠ n)] at hp
    refine chain (step s sp i hp h4 h0 h15 (by omega) hs hw) ?_
    rintro t pt ⟨t4,t3,t5,t13,t12,t14,t0,t15,mt⟩
    refine (ih t (i+1) (by omega) pt (t4.trans h4) t0 t15 (by rw [mt];exact hw)).mono ?_
    rintro u ⟨u4,u3,u5,u13,u12,u14,mu⟩
    refine ⟨u4,u3.trans t3,u5.trans t5,u13.trans t13,u12.trans t12,u14.trans t14,?_⟩
    rw [mu,mt,← Nat.add_assoc (sp+dst) i,← Nat.add_assoc (sp+off) i,copyMore _ _ _ _ _ (by omega),
      Nat.add_comm 1 k]

theorem pull_loop {pc stop off n : Nat} (step : PullBody pc stop off n)
    (sep : n ≤ off) (sp : Nat) (hs : sp+off+n ≤ 2^47) (k : Nat) :
    ∀ (s : State) (i : Nat), i+k = n →
      s.rip = BitVec.ofNat 64 (if i=n then stop else pc) →
      s.regs 4 = BitVec.ofNat 64 sp → s.regs 0 = BitVec.ofNat 64 i →
      s.regs 15 = BitVec.ofNat 64 i → s.mem.accessible sp (off+n) true →
      ReachesRet image (BitVec.ofNat 64 stop) s fun t =>
        t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 3 = s.regs 3 ∧ t.regs 5 = s.regs 5 ∧
        t.regs 13 = s.regs 13 ∧ t.regs 12 = s.regs 12 ∧ t.regs 14 = s.regs 14 ∧
        t.mem = copyMem s.mem (sp+i) (sp+off+i) k :=
  pull_loop_at step (by omega) sp (by omega) k

theorem emit_halves (m : Memory) (sp d k : Nat) :
    let t := (m.writeLE (d+16) k (m.readLE (sp+16) k)).writeLE d 16 (m.readLE sp 16)
    MemFrame m t [(d,d+(16+k))] ∧ outBytes t d (16+k) = outBytes m sp (16+k) := by
  constructor
  · repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  · rw [out_join _ d 16 k,out_join m sp 16 k,out_store,
        out_stable _ _ _ _ _ _ (by omega),out_store,out_read,out_read]

end HarnessX86.Process
