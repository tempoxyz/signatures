import Harness.Main.Code
import KeccakBin.Round
open Arm64 ProofLib KeccakBin.Round

namespace Harness.Main

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem start_wp (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212de0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x212e20#64 → s1.status = .Running → s1.sp = s.sp - 0xd0#64 →
      s1.readReg64 (.gpr 0#5) = 0#64 → s1.readReg64 (.gpr 1#5) = 0x1244640#64 →
      s1.readReg64 (.gpr 2#5) = 0x100000#64 → s1.readReg64 (.gpr 8#5) = 63#64 →
      s1.readReg64 (.gpr 9#5) = 0#64 → s1.readReg64 (.gpr 10#5) = 0x1244640#64 →
      s1.readReg64 (.gpr 11#5) = 0x100000#64 → s1.fs = s.fs → s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1 (((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ F) post) :
    SepWP Harness.Text.mainProg target s (memRegion (s.sp - 0x10#64) 8 ∗ F) post := by
  rw [memRegion_eight]
  simp only [sepExists_sepConj_left]
  refine SepWP.exists_elim fun v => ?_
  have hcode := entry_hasCode
  wp_sym_steps 3
  wp_sym_step
  wp_sym_steps 11
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

/-- The stdin descriptor as the loader opens it. -/
abbrev stdinFd : FdEntry := { path := "", accMode := .rdonly, append := false, offset := 0, kind := .stdio }

set_option maxHeartbeats 16000000 in
/-- The read loop (`0x212e20`): the first `read` returns all of stdin (`inp`, fewer than 1 MiB
bytes), the second returns 0, and the loop exits to the dispatch at `0x212e48`. -/
theorem read_wp (s : State) (inp bs0 : List (BitVec 8)) (hn0 : 0 < inp.length)
    (hn : inp.length < 0x100000) (hb : bs0.length = 0x100000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e20#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 (.gpr 0#5) = 0#64) (hx1 : s.readReg64 (.gpr 1#5) = 0x1244640#64)
    (hx2 : s.readReg64 (.gpr 2#5) = 0x100000#64) (hx8 : s.readReg64 (.gpr 8#5) = 63#64)
    (hx9 : s.readReg64 (.gpr 9#5) = 0#64) (hx10 : s.readReg64 (.gpr 10#5) = 0x1244640#64)
    (hx11 : s.readReg64 (.gpr 11#5) = 0x100000#64)
    (hfd : s.fs.fds 0#64 = some stdinFd) (hin : s.fs.stdin = inp)
    (hnext : ∀ s1 : State, s1.pc = 0x212e48#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 inp.length → s1.trace = s.trace →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦ₛ inp) ∗ ((0x1244640#64 + BitVec.ofNat 64 inp.length) ↦ₛ bs0.drop inp.length) ∗ F) post) :
    SepWP Harness.Text.mainProg target s ((0x1244640#64 ↦ₛ bs0) ∗ F) post := by
  have hcode := entry_hasCode
  refine SepWP.step_svc_read (fd := 0#64) (buf := 0x1244640#64) (count := 0x100000#64) (desc := stdinFd)
    hpc hrun (Program.fetch_of_hasCode_decodeAt 16 hcode (by rfl) (by rfl))
    (by simpa using hx8) (by simp [wp_norm, arm64_norm, State.readReg32, hx0]) (by decide) (by simpa using hx1) (by simpa using hx2)
    (by simp [hb]) hfd rfl rfl ?_ ?_ (by simp [Arm64.MAX_RW_COUNT]) (by simp [Arm64.USER_VA_LIMIT]) (fun h => nomatch h)
  · simp only [FsState.fdBytes, stdinFd, hin, List.drop_zero]
    rw [List.take_of_length_le (by simp; omega), pointsToBytes_append, sepConj_assoc]
    wp_sym_steps 10
    have hult : (1048576#64).ult (BitVec.ofNat 64 inp.length) = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not, Nat.not_lt]
      have : inp.length % 2 ^ 64 = inp.length := Nat.mod_eq_of_lt (by omega)
      rw [this]; omega
    simp only [hult, Bool.false_eq_true, ite_false]
    wp_sym_steps 4
    rw [sepConj_left_comm]
    have hn64 : (BitVec.ofNat 64 inp.length).toNat = inp.length := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine SepWP.step_svc_read (fd := 0#64) (buf := 0x1244640#64 + BitVec.ofNat 64 inp.length)
      (count := 0x100000#64 - BitVec.ofNat 64 inp.length)
      (desc := { stdinFd with offset := 0 + inp.length })
      rfl (by simpa using hrun) (Program.fetch_of_hasCode_decodeAt 16 hcode (by rfl) (by rfl))
      (by simp [wp_norm, arm64_norm]) (by simp [wp_norm, arm64_norm]) (by decide)
      (by simp [wp_norm, arm64_norm]) (by simp [wp_norm, arm64_norm])
      (by rw [List.length_drop, hb, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hn64]; simp; omega), hn64]; simp)
      (by simp [wp_norm, arm64_norm, FsState.setFd]) rfl rfl ?_ ?_
      (by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hn64]; simp; omega), hn64]; simp [Arm64.MAX_RW_COUNT]; omega)
      (by rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hn64]; simp; omega), hn64, BitVec.toNat_add, hn64]; simp [Arm64.USER_VA_LIMIT]; omega)
      (fun h => nomatch h)
    · simp only [wp_norm, arm64_norm, FsState.fdBytes, FsState.setFd, hin, List.drop_length, List.take_nil,
        List.length_nil, List.nil_append, List.drop_zero, Nat.zero_add, Nat.add_zero, Memory.writeBytes_nil]
      wp_sym_steps 2
      rw [sepConj_left_comm]
      refine hnext _ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]
    · rw [Program.evalInst_svc0]
      show evalSvc Syscall.standard _ = _
      rw [evalSvc_standard]
      exact execSyscall_read _ (by simp [wp_norm, arm64_norm])
  · rw [Program.evalInst_svc0]
    show evalSvc Syscall.standard _ = _
    rw [evalSvc_standard]
    exact execSyscall_read _ (by simpa using hx8)

set_option maxHeartbeats 16000000 in
/-- The dispatch from `0x212e48` (50 bytes read, op 0 = keygen, set 7 = SHAKE-128f) to the
`bl` of the keygen wrapper at `0x2325a0`. -/
theorem dispatch_wp (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = 50#64)
    (hnext : ∀ s1 : State, s1.pc = 0x2325a0#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp → s1.readReg64 (.gpr 1#5) = s.sp + 0x80#64 →
      s1.readReg64 (.gpr 30#5) = 0x2135b0#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 7#8) ∗ (0x2001ac#64 ↦₃₂ᵣ 0x264#32) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 7#8) ∗ (0x2001ac#64 ↦₃₂ᵣ 0x264#32) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := disp_hasCode
  have hk := kgcall_hasCode
  wp_sym_steps 13
  wp_sym_step
  wp_sym_steps 3
  wp_sym_step
  wp_sym_steps 8
  wp_sym_steps 5
  wp_sym_step
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

end Harness.Main
