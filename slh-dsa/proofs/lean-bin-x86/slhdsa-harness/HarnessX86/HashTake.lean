import HarnessX86.HashInput

namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

theorem hash16_pos : TakePos 0x21ad10 0x21ad29 0 12 := by
  intro s sp pc h4 hs hw
  janus64_run until [0x21ad29]
  all_goals
    intro i hi hne
    simp [setRegF,hne,show i ≠ 0 by omega]

theorem hash16_input : Hash.Input hash16 := by
  intro s sp a b pc h4 h14 h15 hs ha hb he hd hw hr hr' hm
  exact take_one (n:=16) (latch:=0x21ad20) (by decide) (by decide)
    hash16_pos thash16_1_body thash16_1_latch s sp a pc h4 h14 hs ha he hw hr hm

theorem hash24_pos : TakePos 0x21e2c1 0x21e2d9 24 12 := by
  intro s sp pc h4 hs hw
  janus64_run until [0x21e2d9]
  all_goals
    intro i hi hne
    simp [setRegF,hne,show i ≠ 0 by omega]

theorem hash24_input : Hash.Input hash24 := by
  intro s sp a b pc h4 h14 h15 hs ha hb he hd hw hr hr' hm
  exact take_one (n:=24) (latch:=0x21e2d0) (by decide) (by decide)
    hash24_pos thash24_1_body thash24_1_latch s sp a pc h4 h14 hs ha he hw hr hm

theorem hash32_pos : TakePos 0x221bf1 0x221c09 40 12 := by
  intro s sp pc h4 hs hw
  janus64_run until [0x221c09]
  all_goals
    intro i hi hne
    simp [setRegF,hne,show i ≠ 0 by omega]

theorem hash32_input : Hash.Input hash32 := by
  intro s sp a b pc h4 h14 h15 hs ha hb he hd hw hr hr' hm
  exact take_one (n:=32) (latch:=0x221c00) (by decide) (by decide)
    hash32_pos thash32_1_body thash32_1_latch s sp a pc h4 h14 hs ha he hw hr hm

theorem tree16_pos : TakePos 0x21c407 0x21c429 8 13 := by
  intro s sp pc h4 hs hw
  janus64_run until [0x21c429]
  all_goals
    intro i hi hne
    simp [setRegF,hne,show i ≠ 0 by omega]

theorem tree16_next : NextPos 0x21c480 0x21c499 := by
  intro s sp pc h4 hs
  janus64_run until [0x21c499]

theorem tree16_input : Hash.Input tree16 := by
  intro s sp a b pc h4 h14 h15 hs ha hb he hd hw hr hr' hm
  exact take_two (n:=16) (latch:=0x21c420) (latch':=0x21c490) (by decide) (by decide)
    tree16_pos pair16_1_body pair16_1_latch tree16_next pair16_2_body pair16_2_latch s sp a b pc h4
    h14 (h15 rfl) hs ha hb he hd hw hr hr' hm

theorem tree24_pos : TakePos 0x21fc26 0x21fc49 32 13 := by
  intro s sp pc h4 hs hw
  janus64_run until [0x21fc49]
  all_goals
    intro i hi hne
    simp [setRegF,hne,show i ≠ 0 by omega]

theorem tree24_next : NextPos 0x21fca0 0x21fcb9 := by
  intro s sp pc h4 hs
  janus64_run until [0x21fcb9]

theorem tree24_input : Hash.Input tree24 := by
  intro s sp a b pc h4 h14 h15 hs ha hb he hd hw hr hr' hm
  exact take_two (n:=24) (latch:=0x21fc40) (latch':=0x21fcb0) (by decide) (by decide)
    tree24_pos pair24_1_body pair24_1_latch tree24_next pair24_2_body pair24_2_latch s sp a b pc h4
    h14 (h15 rfl) hs ha hb he hd hw hr hr' hm

theorem tree32_pos : TakePos 0x2234d6 0x2234f9 32 13 := by
  intro s sp pc h4 hs hw
  janus64_run until [0x2234f9]
  all_goals
    intro i hi hne
    simp [setRegF,hne,show i ≠ 0 by omega]

theorem tree32_next : NextPos 0x223550 0x223569 := by
  intro s sp pc h4 hs
  janus64_run until [0x223569]

theorem tree32_input : Hash.Input tree32 := by
  intro s sp a b pc h4 h14 h15 hs ha hb he hd hw hr hr' hm
  exact take_two (n:=32) (latch:=0x2234f0) (latch':=0x223560) (by decide) (by decide)
    tree32_pos pair32_1_body pair32_1_latch tree32_next pair32_2_body pair32_2_latch s sp a b pc h4
    h14 (h15 rfl) hs ha hb he hd hw hr hr' hm

end HarnessX86.Process
