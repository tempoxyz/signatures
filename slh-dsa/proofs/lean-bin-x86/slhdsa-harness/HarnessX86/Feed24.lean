/- Concrete SHAKE absorption loops. Each instantiation proves the body
and the control-flow back edge, not just a functional loop summary. -/
import HarnessX86.Feed

namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

abbrev thash24_1 : ByteLoop := ⟨0x21e2d9, 0x21e2d0, 0x21e330, 12, 14, 0, 24, 24⟩

theorem thash24_1_body : Body thash24_1 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 224) 8 = pos := hm
  janus64_run until [0x21e2d0, 0x21e318, 0x21e3f4]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem thash24_1_latch : Latch thash24_1 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x21e2d9, 0x21e330]
  · rw [ite_eq_left (by omega : i+1 = 24)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 24)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev start24_1 : ByteLoop := ⟨0x21fab9, 0x21fab0, 0x21fb10, 13, 15, 0, 32, 24⟩

theorem start24_1_body : Body start24_1 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 232) 8 = pos := hm
  janus64_run until [0x21fab0, 0x21faf8, 0x21fbf0]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem start24_1_latch : Latch start24_1 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x21fab9, 0x21fb10]
  · rw [ite_eq_left (by omega : i+1 = 24)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 24)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev start24_2 : ByteLoop := ⟨0x21fb79, 0x21fb70, 0x21fbcc, 15, 4, 0, 32, 32⟩

theorem start24_2_body : Body start24_2 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have eq : src = sp := by rw [r4] at rs; bv_omega
  subst src
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 232) 8 = pos := hm
  janus64_run until [0x21fb70, 0x21fbb4, 0x21fbf0]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem start24_2_latch : Latch start24_2 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x21fb79, 0x21fbcc]
  · rw [ite_eq_left (by omega : i+1 = 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev pair24_1 : ByteLoop := ⟨0x21fc49, 0x21fc40, 0x21fca0, 13, 15, 0, 32, 24⟩

theorem pair24_1_body : Body pair24_1 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 232) 8 = pos := hm
  janus64_run until [0x21fc40, 0x21fc88, 0x21fdd4]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem pair24_1_latch : Latch pair24_1 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x21fc49, 0x21fca0]
  · rw [ite_eq_left (by omega : i+1 = 24)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 24)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev pair24_2 : ByteLoop := ⟨0x21fcb9, 0x21fcb0, 0x21fd10, 12, 14, 0, 32, 24⟩

theorem pair24_2_body : Body pair24_2 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 232) 8 = pos := hm
  janus64_run until [0x21fcb0, 0x21fcf8, 0x21fdd4]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem pair24_2_latch : Latch pair24_2 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x21fcb9, 0x21fd10]
  · rw [ite_eq_left (by omega : i+1 = 24)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 24)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev wots24_1 : ByteLoop := ⟨0x21ffb9, 0x21ffb0, 0x220020, 15, 14, 0, 128, 24⟩

theorem wots24_1_body : Body wots24_1 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 328) 8 = pos := hm
  janus64_run until [0x21ffb0, 0x21fffb, 0x220398]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem wots24_1_latch : Latch wots24_1 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x21ffb9, 0x220020]
  · rw [ite_eq_left (by omega : i+1 = 24)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 24)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev wots24_2 : ByteLoop := ⟨0x220089, 0x220080, 0x2200f0, 15, 4, 336, 128, 32⟩

theorem wots24_2_body : Body wots24_2 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have eq : src = sp := by rw [r4] at rs; bv_omega
  subst src
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 328) 8 = pos := hm
  janus64_run until [0x220080, 0x2200cf, 0x220398]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem wots24_2_latch : Latch wots24_2 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x220089, 0x2200f0]
  · rw [ite_eq_left (by omega : i+1 = 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev wots24_3 : ByteLoop := ⟨0x220119, 0x220110, 0x220180, 15, 4, 32, 336, 24⟩

theorem wots24_3_body : Body wots24_3 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have eq : src = sp := by rw [r4] at rs; bv_omega
  subst src
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 536) 8 = pos := hm
  janus64_run until [0x220110, 0x22015c, 0x220398]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem wots24_3_latch : Latch wots24_3 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x220119, 0x220180]
  · rw [ite_eq_left (by omega : i+1 = 24)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 24)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev wots24_4 : ByteLoop := ⟨0x220289, 0x220280, 0x220300, 15, 4, 128, 552, 24⟩

theorem wots24_4_body : Body wots24_4 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have eq : src = sp := by rw [r4] at rs; bv_omega
  subst src
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 752) 8 = pos := hm
  janus64_run until [0x220280, 0x2202cf, 0x220398]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem wots24_4_latch : Latch wots24_4 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x220289, 0x220300]
  · rw [ite_eq_left (by omega : i+1 = 24)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 24)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

end HarnessX86.Process
