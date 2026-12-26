/- Concrete SHAKE absorption loops. Each instantiation proves the body
and the control-flow back edge, not just a functional loop summary. -/
import HarnessX86.Feed

namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

abbrev thash16_1 : ByteLoop := ⟨0x21ad29, 0x21ad20, 0x21ad7f, 12, 14, 0, 0, 16⟩

theorem thash16_1_body : Body thash16_1 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 200) 8 = pos := hm
  janus64_run until [0x21ad20, 0x21ad67, 0x21ae79]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem thash16_1_latch : Latch thash16_1 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x21ad29, 0x21ad7f]
  · rw [ite_eq_left (by omega : i+1 = 16)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 16)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev start16_1 : ByteLoop := ⟨0x21c299, 0x21c290, 0x21c2f0, 13, 15, 0, 32, 16⟩

theorem start16_1_body : Body start16_1 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 232) 8 = pos := hm
  janus64_run until [0x21c290, 0x21c2d8, 0x21c3d0]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem start16_1_latch : Latch start16_1 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x21c299, 0x21c2f0]
  · rw [ite_eq_left (by omega : i+1 = 16)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 16)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev start16_2 : ByteLoop := ⟨0x21c359, 0x21c350, 0x21c3ac, 15, 4, 0, 32, 32⟩

theorem start16_2_body : Body start16_2 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have eq : src = sp := by rw [r4] at rs; bv_omega
  subst src
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 232) 8 = pos := hm
  janus64_run until [0x21c350, 0x21c394, 0x21c3d0]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem start16_2_latch : Latch start16_2 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x21c359, 0x21c3ac]
  · rw [ite_eq_left (by omega : i+1 = 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev pair16_1 : ByteLoop := ⟨0x21c429, 0x21c420, 0x21c480, 13, 15, 0, 8, 16⟩

theorem pair16_1_body : Body pair16_1 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 208) 8 = pos := hm
  janus64_run until [0x21c420, 0x21c468, 0x21c5ee]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem pair16_1_latch : Latch pair16_1 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x21c429, 0x21c480]
  · rw [ite_eq_left (by omega : i+1 = 16)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 16)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev pair16_2 : ByteLoop := ⟨0x21c499, 0x21c490, 0x21c4f0, 12, 14, 0, 8, 16⟩

theorem pair16_2_body : Body pair16_2 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 208) 8 = pos := hm
  janus64_run until [0x21c490, 0x21c4d8, 0x21c5ee]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem pair16_2_latch : Latch pair16_2 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x21c499, 0x21c4f0]
  · rw [ite_eq_left (by omega : i+1 = 16)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 16)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev wots16_1 : ByteLoop := ⟨0x21c769, 0x21c760, 0x21c7c0, 15, 14, 0, 96, 16⟩

theorem wots16_1_body : Body wots16_1 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 296) 8 = pos := hm
  janus64_run until [0x21c760, 0x21c7a8, 0x21ca9d]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem wots16_1_latch : Latch wots16_1 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x21c769, 0x21c7c0]
  · rw [ite_eq_left (by omega : i+1 = 16)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 16)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev wots16_2 : ByteLoop := ⟨0x21c829, 0x21c820, 0x21c890, 15, 4, 304, 96, 32⟩

theorem wots16_2_body : Body wots16_2 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have eq : src = sp := by rw [r4] at rs; bv_omega
  subst src
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 296) 8 = pos := hm
  janus64_run until [0x21c820, 0x21c86c, 0x21ca9d]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem wots16_2_latch : Latch wots16_2 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x21c829, 0x21c890]
  · rw [ite_eq_left (by omega : i+1 = 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev wots16_3 : ByteLoop := ⟨0x21c8b9, 0x21c8b0, 0x21c920, 15, 4, 32, 304, 16⟩

theorem wots16_3_body : Body wots16_3 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have eq : src = sp := by rw [r4] at rs; bv_omega
  subst src
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 504) 8 = pos := hm
  janus64_run until [0x21c8b0, 0x21c8fc, 0x21ca9d]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem wots16_3_latch : Latch wots16_3 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x21c8b9, 0x21c920]
  · rw [ite_eq_left (by omega : i+1 = 16)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 16)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev wots16_4 : ByteLoop := ⟨0x21c9b9, 0x21c9b0, 0x21ca20, 15, 4, 96, 520, 16⟩

theorem wots16_4_body : Body wots16_4 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have eq : src = sp := by rw [r4] at rs; bv_omega
  subst src
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 720) 8 = pos := hm
  janus64_run until [0x21c9b0, 0x21c9fc, 0x21ca9d]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem wots16_4_latch : Latch wots16_4 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x21c9b9, 0x21ca20]
  · rw [ite_eq_left (by omega : i+1 = 16)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 16)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

end HarnessX86.Process
