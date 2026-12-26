import HarnessX86.Pull

namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

theorem hash24_setup (s : State) (pc : s.rip = 0x21e39f#64) :
    ReachesRet image (0x21e3e4#64) s fun t => t.regs 0 = 0 ∧ t.regs 15 = 0 ∧ t.regs 4 = s.regs 4 ∧
      t.regs 3 = s.regs 3 ∧ t.regs 5 = s.regs 5 ∧ t.regs 13 = s.regs 13 ∧ t.mem = s.mem := by
  janus64_run until [0x21e3e4]

theorem hash24_store (s : State) (sp d : Nat) (pc : s.rip = 0x21e3fe#64)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (h3 : s.regs 3 = BitVec.ofNat 64 d)
    (hal : sp%16 = 0) (he : sp+24 ≤ d) (hd : d+24 ≤ 2^47)
    (hw : s.mem.accessible sp 24 true) (ho : s.mem.accessible d 24 true) :
    ReachesRet image (0x21e40e#64) s fun t =>
      t.regs 4 = s.regs 4 ∧ t.regs 5 = s.regs 5 ∧ t.regs 13 = s.regs 13 ∧
      MemFrame s.mem t.mem [(d,d+24)] ∧ outBytes t.mem d 24 = outBytes s.mem sp 24 := by
  have ha : (sp+16)%16 = 0 := by omega
  janus64_run [hal,ha] until [0x21e40e]
  exact emit_halves s.mem sp d 8

theorem hash24_out : Hash.Output hash24 := by
  intro s sp d pc h4 h3 hal he hd hw ho
  simp only [Nat.add_assoc,Nat.reduceAdd] at he hd hw ho ⊢
  refine chain (hash24_setup s pc) ?_
  rintro t pt ⟨t0,t15,t4,t3,t5,t13,mt⟩
  refine chain (pull_loop pull24 (by decide) sp (by omega) 24 t 0 rfl pt (t4.trans h4) t0 t15
    (by rw [mt]; exact accessible_mono _ hw (by omega) (by omega))) ?_
  rintro u pu ⟨u4,u3,u5,u13,_,_,mu⟩
  rw [mt] at mu
  refine (hash24_store u sp d pu u4 (u3.trans (t3.trans h3)) hal (by omega) hd
    (by rw [mu];exact accessible_mono _ hw (by omega) (by omega)) (by rw [mu];exact ho)).mono ?_
  rintro v ⟨v4,v5,v13,f,h⟩
  refine ⟨v4.trans u4,fun _ => v5.trans (u5.trans t5),v13.trans (u13.trans t13),?_,?_⟩
  · rw [mu] at f
    exact (copy_frame _ _ _ _).trans f (by simp <;> intros <;> omega)
  · rw [h,mu]; exact copy_out _ _ _ _

theorem hash32_pull : PullBody 0x221d14 0x221d2e 248 32 := by
  intro s sp i pc h4 h0 h15 hi hs hw
  have h8 := and_m8 i (by omega)
  have h7 := and_m7 i (by omega)
  janus64_run [h8,h7] until [0x221d2e,0x221d14]
  all_goals
    first | rw [ite_eq_left (by omega : i+1 = 32)] | rw [ite_eq_right (by omega : i+1 ≠ 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    rw [show i%8+(8*(i/8)+(sp+248)) = sp+248+i by omega,copy_single]
    rfl

theorem hash32_setup (s : State) (pc : s.rip = 0x221ccb#64) :
    ReachesRet image (0x221d14#64) s fun t => t.regs 0 = 0 ∧ t.regs 15 = 0 ∧ t.regs 4 = s.regs 4 ∧
      t.regs 3 = s.regs 3 ∧ t.regs 5 = s.regs 5 ∧ t.regs 13 = s.regs 13 ∧ t.mem = s.mem := by
  janus64_run until [0x221d14]

theorem hash32_store (s : State) (sp d : Nat) (pc : s.rip = 0x221d2e#64)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (h3 : s.regs 3 = BitVec.ofNat 64 d)
    (hal : sp%16 = 0) (he : sp+32 ≤ d) (hd : d+32 ≤ 2^47)
    (hw : s.mem.accessible sp 32 true) (ho : s.mem.accessible d 32 true) :
    ReachesRet image (0x221d3e#64) s fun t =>
      t.regs 4 = s.regs 4 ∧ t.regs 5 = s.regs 5 ∧ t.regs 13 = s.regs 13 ∧
      MemFrame s.mem t.mem [(d,d+32)] ∧ outBytes t.mem d 32 = outBytes s.mem sp 32 := by
  have ha : (sp+16)%16 = 0 := by omega
  janus64_run [hal,ha] until [0x221d3e]
  exact emit_halves s.mem sp d 16

theorem hash32_out : Hash.Output hash32 := by
  intro s sp d pc h4 h3 hal he hd hw ho
  simp only [Nat.add_assoc,Nat.reduceAdd] at he hd hw ho ⊢
  refine chain (hash32_setup s pc) ?_
  rintro t pt ⟨t0,t15,t4,t3,t5,t13,mt⟩
  refine chain (pull_loop hash32_pull (by decide) sp (by omega) 32 t 0 rfl pt (t4.trans h4) t0 t15
    (by rw [mt]; exact accessible_mono _ hw (by omega) (by omega))) ?_
  rintro u pu ⟨u4,u3,u5,u13,_,_,mu⟩
  rw [mt] at mu
  refine (hash32_store u sp d pu u4 (u3.trans (t3.trans h3)) hal (by omega) hd
    (by rw [mu];exact accessible_mono _ hw (by omega) (by omega)) (by rw [mu];exact ho)).mono ?_
  rintro v ⟨v4,v5,v13,f,h⟩
  refine ⟨v4.trans u4,fun _ => v5.trans (u5.trans t5),v13.trans (u13.trans t13),?_,?_⟩
  · rw [mu] at f
    exact (copy_frame _ _ _ _).trans f (by simp <;> intros <;> omega)
  · rw [h,mu]; exact copy_out _ _ _ _

theorem tree24_pull : PullBody 0x21fdc4 0x21fdde 240 24 := by
  intro s sp i pc h4 h0 h15 hi hs hw
  have h8 := and_m8 i (by omega)
  have h7 := and_m7 i (by omega)
  janus64_run [h8,h7] until [0x21fdde,0x21fdc4]
  all_goals
    first | rw [ite_eq_left (by omega : i+1 = 24)] | rw [ite_eq_right (by omega : i+1 ≠ 24)]
    refine ReachesRet.done rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    rw [show i%8+(8*(i/8)+(sp+240)) = sp+240+i by omega,copy_single]
    rfl

theorem tree24_setup (s : State) (pc : s.rip = 0x21fd7f#64) :
    ReachesRet image (0x21fdc4#64) s fun t => t.regs 0 = 0 ∧ t.regs 15 = 0 ∧ t.regs 4 = s.regs 4 ∧
      t.regs 3 = s.regs 3 ∧ t.regs 5 = s.regs 5 ∧ t.regs 13 = s.regs 13 ∧ t.mem = s.mem := by
  janus64_run until [0x21fdc4]

theorem tree24_store (s : State) (sp d : Nat) (pc : s.rip = 0x21fdde#64)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (h3 : s.regs 3 = BitVec.ofNat 64 d)
    (hal : sp%16 = 0) (he : sp+24 ≤ d) (hd : d+24 ≤ 2^47)
    (hw : s.mem.accessible sp 24 true) (ho : s.mem.accessible d 24 true) :
    ReachesRet image (0x21fdee#64) s fun t =>
      t.regs 4 = s.regs 4 ∧ t.regs 5 = s.regs 5 ∧ t.regs 13 = s.regs 13 ∧
      MemFrame s.mem t.mem [(d,d+24)] ∧ outBytes t.mem d 24 = outBytes s.mem sp 24 := by
  have ha : (sp+16)%16 = 0 := by omega
  janus64_run [hal,ha] until [0x21fdee]
  exact emit_halves s.mem sp d 8

theorem tree24_out : Hash.Output tree24 := by
  intro s sp d pc h4 h3 hal he hd hw ho
  simp only [Nat.add_assoc,Nat.reduceAdd] at he hd hw ho ⊢
  refine chain (tree24_setup s pc) ?_
  rintro t pt ⟨t0,t15,t4,t3,t5,t13,mt⟩
  refine chain (pull_loop tree24_pull (by decide) sp (by omega) 24 t 0 rfl pt (t4.trans h4) t0 t15
    (by rw [mt]; exact accessible_mono _ hw (by omega) (by omega))) ?_
  rintro u pu ⟨u4,u3,u5,u13,_,_,mu⟩
  rw [mt] at mu
  refine (tree24_store u sp d pu u4 (u3.trans (t3.trans h3)) hal (by omega) hd
    (by rw [mu];exact accessible_mono _ hw (by omega) (by omega)) (by rw [mu];exact ho)).mono ?_
  rintro v ⟨v4,v5,v13,f,h⟩
  refine ⟨v4.trans u4,fun _ => v5.trans (u5.trans t5),v13.trans (u13.trans t13),?_,?_⟩
  · rw [mu] at f
    exact (copy_frame _ _ _ _).trans f (by simp <;> intros <;> omega)
  · rw [h,mu]; exact copy_out _ _ _ _

theorem tree32_pull : PullBody 0x223674 0x22368e 240 32 := by
  intro s sp i pc h4 h0 h15 hi hs hw
  have h8 := and_m8 i (by omega)
  have h7 := and_m7 i (by omega)
  janus64_run [h8,h7] until [0x22368e,0x223674]
  all_goals
    first | rw [ite_eq_left (by omega : i+1 = 32)] | rw [ite_eq_right (by omega : i+1 ≠ 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    rw [show i%8+(8*(i/8)+(sp+240)) = sp+240+i by omega,copy_single]
    rfl

theorem tree32_setup (s : State) (pc : s.rip = 0x22362b#64) :
    ReachesRet image (0x223674#64) s fun t => t.regs 0 = 0 ∧ t.regs 15 = 0 ∧ t.regs 4 = s.regs 4 ∧
      t.regs 3 = s.regs 3 ∧ t.regs 5 = s.regs 5 ∧ t.regs 13 = s.regs 13 ∧ t.mem = s.mem := by
  janus64_run until [0x223674]

theorem tree32_store (s : State) (sp d : Nat) (pc : s.rip = 0x22368e#64)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (h3 : s.regs 3 = BitVec.ofNat 64 d)
    (hal : sp%16 = 0) (he : sp+32 ≤ d) (hd : d+32 ≤ 2^47)
    (hw : s.mem.accessible sp 32 true) (ho : s.mem.accessible d 32 true) :
    ReachesRet image (0x22369e#64) s fun t =>
      t.regs 4 = s.regs 4 ∧ t.regs 5 = s.regs 5 ∧ t.regs 13 = s.regs 13 ∧
      MemFrame s.mem t.mem [(d,d+32)] ∧ outBytes t.mem d 32 = outBytes s.mem sp 32 := by
  have ha : (sp+16)%16 = 0 := by omega
  janus64_run [hal,ha] until [0x22369e]
  exact emit_halves s.mem sp d 16

theorem tree32_out : Hash.Output tree32 := by
  intro s sp d pc h4 h3 hal he hd hw ho
  simp only [Nat.add_assoc,Nat.reduceAdd] at he hd hw ho ⊢
  refine chain (tree32_setup s pc) ?_
  rintro t pt ⟨t0,t15,t4,t3,t5,t13,mt⟩
  refine chain (pull_loop tree32_pull (by decide) sp (by omega) 32 t 0 rfl pt (t4.trans h4) t0 t15
    (by rw [mt]; exact accessible_mono _ hw (by omega) (by omega))) ?_
  rintro u pu ⟨u4,u3,u5,u13,_,_,mu⟩
  rw [mt] at mu
  refine (tree32_store u sp d pu u4 (u3.trans (t3.trans h3)) hal (by omega) hd
    (by rw [mu];exact accessible_mono _ hw (by omega) (by omega)) (by rw [mu];exact ho)).mono ?_
  rintro v ⟨v4,v5,v13,f,h⟩
  refine ⟨v4.trans u4,fun _ => v5.trans (u5.trans t5),v13.trans (u13.trans t13),?_,?_⟩
  · rw [mu] at f
    exact (copy_frame _ _ _ _).trans f (by simp <;> intros <;> omega)
  · rw [h,mu]; exact copy_out _ _ _ _

end HarnessX86.Process
