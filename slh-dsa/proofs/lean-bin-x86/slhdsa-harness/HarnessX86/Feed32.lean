/- Concrete SHAKE absorption loops. Each instantiation proves the body
and the control-flow back edge, not just a functional loop summary. -/
import HarnessX86.Feed

namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

abbrev thash32_1 : ByteLoop := ⟨0x221c09, 0x221c00, 0x221c60, 12, 14, 0, 40, 32⟩

theorem thash32_1_body : Body thash32_1 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 240) 8 = pos := hm
  janus64_run until [0x221c00, 0x221c48, 0x221d24]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem thash32_1_latch : Latch thash32_1 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x221c09, 0x221c60]
  · rw [ite_eq_left (by omega : i+1 = 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev start32_1 : ByteLoop := ⟨0x223369, 0x223360, 0x2233c0, 13, 15, 0, 32, 32⟩

theorem start32_1_body : Body start32_1 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 232) 8 = pos := hm
  janus64_run until [0x223360, 0x2233a8, 0x2234a0]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem start32_1_latch : Latch start32_1 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x223369, 0x2233c0]
  · rw [ite_eq_left (by omega : i+1 = 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev start32_2 : ByteLoop := ⟨0x223429, 0x223420, 0x22347c, 15, 4, 0, 32, 32⟩

theorem start32_2_body : Body start32_2 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have eq : src = sp := by rw [r4] at rs; bv_omega
  subst src
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 232) 8 = pos := hm
  janus64_run until [0x223420, 0x223464, 0x2234a0]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem start32_2_latch : Latch start32_2 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x223429, 0x22347c]
  · rw [ite_eq_left (by omega : i+1 = 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev pair32_1 : ByteLoop := ⟨0x2234f9, 0x2234f0, 0x223550, 13, 15, 0, 32, 32⟩

theorem pair32_1_body : Body pair32_1 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 232) 8 = pos := hm
  janus64_run until [0x2234f0, 0x223538, 0x223684]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem pair32_1_latch : Latch pair32_1 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x2234f9, 0x223550]
  · rw [ite_eq_left (by omega : i+1 = 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev pair32_2 : ByteLoop := ⟨0x223569, 0x223560, 0x2235c0, 12, 14, 0, 32, 32⟩

theorem pair32_2_body : Body pair32_2 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 232) 8 = pos := hm
  janus64_run until [0x223560, 0x2235a8, 0x223684]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem pair32_2_latch : Latch pair32_2 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x223569, 0x2235c0]
  · rw [ite_eq_left (by omega : i+1 = 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev wots32_1 : ByteLoop := ⟨0x223849, 0x223840, 0x2238a0, 15, 14, 0, 96, 32⟩

theorem wots32_1_body : Body wots32_1 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 296) 8 = pos := hm
  janus64_run until [0x223840, 0x223888, 0x223bf1]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem wots32_1_latch : Latch wots32_1 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x223849, 0x2238a0]
  · rw [ite_eq_left (by omega : i+1 = 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev wots32_2 : ByteLoop := ⟨0x223909, 0x223900, 0x223970, 15, 4, 336, 96, 32⟩

theorem wots32_2_body : Body wots32_2 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have eq : src = sp := by rw [r4] at rs; bv_omega
  subst src
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 296) 8 = pos := hm
  janus64_run until [0x223900, 0x22394c, 0x223bf1]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem wots32_2_latch : Latch wots32_2 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x223909, 0x223970]
  · rw [ite_eq_left (by omega : i+1 = 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev wots32_3 : ByteLoop := ⟨0x223999, 0x223990, 0x223a00, 15, 4, 64, 336, 32⟩

theorem wots32_3_body : Body wots32_3 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have eq : src = sp := by rw [r4] at rs; bv_omega
  subst src
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 536) 8 = pos := hm
  janus64_run until [0x223990, 0x2239dc, 0x223bf1]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem wots32_3_latch : Latch wots32_3 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x223999, 0x223a00]
  · rw [ite_eq_left (by omega : i+1 = 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

abbrev wots32_4 : ByteLoop := ⟨0x223af9, 0x223af0, 0x223b60, 15, 4, 96, 552, 32⟩

theorem wots32_4_body : Body wots32_4 := by
  simp only [Body, Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have eq : src = sp := by rw [r4] at rs; bv_omega
  subst src
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + 752) 8 = pos := hm
  janus64_run until [0x223af0, 0x223b3c, 0x223bf1]
  all_goals
    refine ⟨?_, ?_⟩
    · intro r _ _
      simp [setRegF, show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega]
    · simp only [feedAt, xorAt, hand, zextFeed, show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])

theorem wots32_4_latch : Latch wots32_4 := by
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [0x223af9, 0x223b60]
  · rw [ite_eq_left (by omega : i+1 = 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]
  · rw [ite_eq_right (by omega : i+1 ≠ 32)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF, hr]

end HarnessX86.Process
