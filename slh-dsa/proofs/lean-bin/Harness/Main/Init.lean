import Harness.Main.Load
import Harness.Text
import ProofLib.StdStartup.StackInit

namespace Harness.Main
open Arm64 Arm64.Process ProofLib

set_option maxRecDepth 100000 in
/-- A slice of the read-only segment is held read-only in every loaded state. -/
theorem holds_ro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (off : Nat) (bs : List (BitVec 8))
    (hoff : off + bs.length ≤ 12288) (hbs : (Harness.elfBytes.drop off).take bs.length = bs) :
    Obj.HoldsBytes s0.mem (0x200000#64 + BitVec.ofNat 64 off) bs (fun _ => .ro) := by
  have h := harnessElf.holdsBytes_of_segment_slice hload 0 (by decide) (by rfl)
    (by show roSeg.start.toNat + roSeg.bytes.length ≤ 2 ^ 64; rw [roSeg_len]; decide) off bs
    (by
      show (roSeg.bytes.drop off).take bs.length = bs
      unfold roSeg; dsimp only
      rw [List.drop_zero, List.drop_take, List.take_take, Nat.min_eq_left (by omega), hbs])
  exact h

theorem harnessElf_segments : harnessElf.segments = [roSeg, rxSeg, bssSeg] := rfl

theorem bssSeg_start : bssSeg.start = 0x244000#64 := rfl

theorem bssSeg_perm : bssSeg.perm.rwx = .rw := rfl

/-- A slice of `.bss` is held read-write (and zero) in every loaded state. -/
theorem holds_bss {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (off n : Nat) (hoff : off + n ≤ 17829888) :
    Obj.HoldsBytes s0.mem (0x244000#64 + BitVec.ofNat 64 off) (List.replicate n 0#8) (fun _ => .rw) := by
  have hk : 2 < harnessElf.segments.length := by rw [harnessElf_segments]; exact (by decide)
  have h := harnessElf.holdsBytes_of_segment_slice hload 2 hk
    (by
      simp only [harnessElf_segments, List.getElem_cons_succ, List.getElem_cons_zero, List.take,
        List.all_cons, List.all_nil, Snapshot.Below, roSeg_len, rxSeg_len, Bool.and_true, bssSeg_start]
      decide)
    (by
      simp only [harnessElf_segments, List.getElem_cons_succ, List.getElem_cons_zero, bssSeg_len,
        bssSeg_start]
      decide) off
    (List.replicate n 0#8)
    (by
      simp only [harnessElf_segments, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [show bssSeg.bytes = List.replicate 17829888 (0#8) from rfl]
      rw [List.drop_replicate, List.length_replicate, List.take_replicate, Nat.min_eq_left (by omega)])
  simp only [harnessElf_segments, List.getElem_cons_succ, List.getElem_cons_zero, bssSeg_start,
    bssSeg_perm] at h
  exact h

theorem mainCode_eq_elf :
    Harness.Text.mainProg.code = (Harness.elfBytes.drop 0x2de0).take 137304 :=
  Harness.Text.textCode_eq_elf

theorem mainProg_code_len : Harness.Text.mainProg.code.length = 137304 := by
  rw [mainCode_eq_elf, List.length_take, List.length_drop, elfBytes_length]; decide

theorem rxSeg_start : rxSeg.start = 0x212000#64 := rfl

theorem rxSeg_bytes : rxSeg.bytes = (Harness.elfBytes.drop 0x2000).take 143360 := by
  unfold rxSeg; dsimp only

/-- The text program's code is loaded in every loaded state. -/
theorem codeLoaded {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) :
    Harness.Text.mainProg.CodeLoaded s0.mem := by
  have hk : 1 < harnessElf.segments.length := by rw [harnessElf_segments]; exact (by decide)
  have h := harnessElf.holdsBytes_of_segment_slice hload 1 hk
    (by
      simp only [harnessElf_segments, List.getElem_cons_succ, List.getElem_cons_zero, List.take,
        List.all_cons, List.all_nil, Snapshot.Below, roSeg_len, Bool.and_true, rxSeg_start]
      decide)
    (by
      simp only [harnessElf_segments, List.getElem_cons_succ, List.getElem_cons_zero, rxSeg_len,
        rxSeg_start]
      decide) 0xde0
    Harness.Text.mainProg.code
    (by
      simp only [harnessElf_segments, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [rxSeg_bytes]
      rw [mainProg_code_len, List.drop_take, List.drop_drop, List.take_take,
        Nat.min_eq_left (by omega), mainCode_eq_elf])
  simp only [harnessElf_segments, List.getElem_cons_succ, List.getElem_cons_zero, rxSeg_start] at h
  have hbase : Harness.Text.mainProg.base = 0x212000#64 + BitVec.ofNat 64 0xde0 := rfl
  refine Program.CodeLoaded.intro (by rw [hbase]; decide) (by rw [hbase, mainProg_code_len]; decide)
    (fun i hi => ?_)
  obtain ⟨h1, h2, h3⟩ := h i hi
  rw [hbase]
  exact ⟨h1, h2, h3⟩

end Harness.Main
