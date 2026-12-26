/-
Whole-ELF steps of the keygen path for the SHAKE sets other than 128f: the dispatch from
`0x212e48` to each set's `api::keygen` wrapper, `write_all` for the other output sizes, and the
two other output blocks (`0x2137c4`: 96/48 bytes, `0x213744`: 128/64 bytes).
-/
import Harness.Main.CodeAll
import Harness.Main.Steps
import Harness.Main.Entry
open Arm64 ProofLib

namespace Harness.Main

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- The dispatch from `0x212e48` (50 bytes read, op 0 = keygen, set 6) to the `bl` of the
keygen wrapper at `0x23261c`. -/
theorem dispatch6_wp (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = 50#64)
    (hnext : ∀ s1 : State, s1.pc = 0x23261c#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp → s1.readReg64 (.gpr 1#5) = s.sp + 0x80#64 →
      s1.readReg64 (.gpr 30#5) = 0x2136c4#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 6#8) ∗ (0x2001a8#64 ↦₃₂ᵣ 0x384#32) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 6#8) ∗ (0x2001a8#64 ↦₃₂ᵣ 0x384#32) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := disp6_hasCode
  have hk := kgcall6_hasCode
  wp_sym_steps 13
  wp_sym_step
  wp_sym_steps 3
  wp_sym_step
  wp_sym_steps 8
  wp_sym_steps 5
  wp_sym_step
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- The dispatch from `0x212e48` (74 bytes read, op 0 = keygen, set 8) to the `bl` of the
keygen wrapper at `0x2326d0`. -/
theorem dispatch8_wp (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = 74#64)
    (hnext : ∀ s1 : State, s1.pc = 0x2326d0#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp → s1.readReg64 (.gpr 1#5) = s.sp + 0x80#64 →
      s1.readReg64 (.gpr 30#5) = 0x2137c4#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 8#8) ∗ (0x2001b0#64 ↦₃₂ᵣ 0x444#32) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 8#8) ∗ (0x2001b0#64 ↦₃₂ᵣ 0x444#32) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := disp8_hasCode
  have hk := kgcall8_hasCode
  wp_sym_steps 13
  wp_sym_step
  wp_sym_steps 3
  wp_sym_step
  wp_sym_steps 8
  wp_sym_steps 5
  wp_sym_step
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- The dispatch from `0x212e48` (74 bytes read, op 0 = keygen, set 9) to the `bl` of the
keygen wrapper at `0x232630`. -/
theorem dispatch9_wp (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = 74#64)
    (hnext : ∀ s1 : State, s1.pc = 0x232630#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp → s1.readReg64 (.gpr 1#5) = s.sp + 0x80#64 →
      s1.readReg64 (.gpr 30#5) = 0x21349c#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 9#8) ∗ (0x2001b4#64 ↦₃₂ᵣ 0x144#32) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 9#8) ∗ (0x2001b4#64 ↦₃₂ᵣ 0x144#32) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := disp9_hasCode
  have hk := kgcall9_hasCode
  wp_sym_steps 13
  wp_sym_step
  wp_sym_steps 3
  wp_sym_step
  wp_sym_steps 8
  wp_sym_steps 5
  wp_sym_step
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- The dispatch from `0x212e48` (98 bytes read, op 0 = keygen, set 10) to the `bl` of the
keygen wrapper at `0x2327a4`. -/
theorem dispatch10_wp (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = 98#64)
    (hnext : ∀ s1 : State, s1.pc = 0x2327a4#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp → s1.readReg64 (.gpr 1#5) = s.sp + 0x80#64 →
      s1.readReg64 (.gpr 30#5) = 0x213744#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 10#8) ∗ (0x2001b8#64 ↦₃₂ᵣ 0x3e4#32) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 10#8) ∗ (0x2001b8#64 ↦₃₂ᵣ 0x3e4#32) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := disp10_hasCode
  have hk := kgcall10_hasCode
  wp_sym_steps 13
  wp_sym_step
  wp_sym_steps 3
  wp_sym_step
  wp_sym_steps 8
  wp_sym_steps 5
  wp_sym_step
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- The dispatch from `0x212e48` (98 bytes read, op 0 = keygen, set 11) to the `bl` of the
keygen wrapper at `0x2326e4`. -/
theorem dispatch11_wp (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = 98#64)
    (hnext : ∀ s1 : State, s1.pc = 0x2326e4#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp → s1.readReg64 (.gpr 1#5) = s.sp + 0x80#64 →
      s1.readReg64 (.gpr 30#5) = 0x2133e4#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 11#8) ∗ (0x2001bc#64 ↦₃₂ᵣ 0x84#32) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 11#8) ∗ (0x2001bc#64 ↦₃₂ᵣ 0x84#32) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := disp11_hasCode
  have hk := kgcall11_hasCode
  wp_sym_steps 13
  wp_sym_step
  wp_sym_steps 3
  wp_sym_step
  wp_sym_steps 8
  wp_sym_steps 5
  wp_sym_step
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- `write_all(buf, cnt)` for one short write to stdout that the kernel takes whole (128, 96 or
48 bytes). -/
theorem wallB_wp (cnt : BitVec 64) (hc : cnt = 128#64 ∨ cnt = 96#64 ∨ cnt = 48#64) (s : State)
    (buf : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = cnt.toNat)
    (hva : buf.toNat + cnt.toNat ≤ Arm64.USER_VA_LIMIT)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214140#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = buf) (hx1 : s.readReg64 (.gpr 1#5) = cnt)
    (hnext : ∀ s1 : State, s1.pc = s.readReg64 .lr → s1.status = .Running → s1.sp = s.sp →
      s1.trace = s.trace ++ TraceEvent.ofBytes .stdout bs →
      SepWP Harness.Text.mainProg target s1
        (((s.sp - 16#64) ↦₆₄ s.readReg64 .lr) ∗ (buf ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.mainProg target s (memRegion (s.sp - 16#64) 8 ∗ (buf ↦ₛ bs) ∗ F) post := by
  rw [memRegion_eight]
  simp only [sepExists_sepConj_left]
  refine SepWP.exists_elim fun v => ?_
  have hcode := wall_hasCode
  rcases hc with rfl | rfl | rfl
  · wp_sym_steps 6
    rw [sepConj_left_comm]
    apply SepWP.step_svc_write_stdio true (pc := 0x214158#64) (buf := buf) (count := 128#64)
      (hmax := by simp [Arm64.MAX_RW_COUNT]) (hva := hva)
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm, hrun]
    · exact Program.fetch_of_hasCode_decodeAt 6 hcode (by rfl) (by rfl)
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm]
    · exact hlen
    · rw [Program.evalInst_svc0]
      show evalSvc Syscall.standard _ = _
      rw [evalSvc_standard]
      exact execSyscall_write _ (by simp [wp_norm, arm64_norm])
    simp only [ite_true, BitVec.reduceAdd]
    rw [sepConj_left_comm]
    wp_sym_steps 9
    refine hnext _ ?_ ?_ ?_ ?_
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm, hrun]
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm, State.appendTrace]
  · wp_sym_steps 6
    rw [sepConj_left_comm]
    apply SepWP.step_svc_write_stdio true (pc := 0x214158#64) (buf := buf) (count := 96#64)
      (hmax := by simp [Arm64.MAX_RW_COUNT]) (hva := hva)
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm, hrun]
    · exact Program.fetch_of_hasCode_decodeAt 6 hcode (by rfl) (by rfl)
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm]
    · exact hlen
    · rw [Program.evalInst_svc0]
      show evalSvc Syscall.standard _ = _
      rw [evalSvc_standard]
      exact execSyscall_write _ (by simp [wp_norm, arm64_norm])
    simp only [ite_true, BitVec.reduceAdd]
    rw [sepConj_left_comm]
    wp_sym_steps 9
    refine hnext _ ?_ ?_ ?_ ?_
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm, hrun]
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm, State.appendTrace]
  · wp_sym_steps 6
    rw [sepConj_left_comm]
    apply SepWP.step_svc_write_stdio true (pc := 0x214158#64) (buf := buf) (count := 48#64)
      (hmax := by simp [Arm64.MAX_RW_COUNT]) (hva := hva)
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm, hrun]
    · exact Program.fetch_of_hasCode_decodeAt 6 hcode (by rfl) (by rfl)
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm]
    · exact hlen
    · rw [Program.evalInst_svc0]
      show evalSvc Syscall.standard _ = _
      rw [evalSvc_standard]
      exact execSyscall_write _ (by simp [wp_norm, arm64_norm])
    simp only [ite_true, BitVec.reduceAdd]
    rw [sepConj_left_comm]
    wp_sym_steps 9
    refine hnext _ ?_ ?_ ?_ ?_
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm, hrun]
    · simp [wp_norm, arm64_norm]
    · simp [wp_norm, arm64_norm, State.appendTrace]

set_option maxHeartbeats 16000000 in
/-- The output block (`0x2137c4`): write the 96-byte secret key and the 48-byte public key
to stdout, then set up `exit_group(0)` up to its `svc` at `0x2137e4`. -/
theorem outp8_wp (s : State) (sk pk : List (BitVec 8)) (hsk : sk.length = 96)
    (hpk : pk.length = 48)
    (hva1 : s.sp.toNat + 96 ≤ Arm64.USER_VA_LIMIT)
    (hva2 : (s.sp + 0x80#64).toNat + 48 ≤ Arm64.USER_VA_LIMIT)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2137c4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x2137e4#64 → s1.status = .Running → s1.sp = s.sp →
      s1.trace = s.trace ++ TraceEvent.ofBytes .stdout sk ++ TraceEvent.ofBytes .stdout pk →
      s1.readReg64 (.gpr 0#5) = 0#64 → s1.readReg64 (.gpr 8#5) = 94#64 →
      SepWP Harness.Text.mainProg 0x2137e4#64 s1
        (((s.sp - 16#64) ↦₆₄ 0x2137dc#64) ∗ (s.sp ↦ₛ sk) ∗ ((s.sp + 0x80#64) ↦ₛ pk) ∗ F) post) :
    SepWP Harness.Text.mainProg 0x2137e4#64 s
      (memRegion (s.sp - 16#64) 8 ∗ (s.sp ↦ₛ sk) ∗ ((s.sp + 0x80#64) ↦ₛ pk) ∗ F) post := by
  have hcode := outp8_hasCode
  wp_sym_steps 3
  refine wallB_wp 96#64 (.inr (.inl rfl)) _ s.sp sk (by simp [hsk]) (by simpa using hva1) _ _ _
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, hrun]
  · simp [wp_norm, arm64_norm]; simpa [State.spAligned] using hal
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]
  intro s1 h1 h2 h3 h4
  simp only [wp_norm, arm64_norm] at h1 h3 h4
  refine SepWP.weaken_pre (sepConj_mono_left (pointsTo64_entails_memRegion _ _)) ?_
  rw [show (s.sp ↦ₛ sk ∗ (s.sp + 0x80#64) ↦ₛ pk ∗ F) = ((s.sp + 0x80#64) ↦ₛ pk ∗ s.sp ↦ₛ sk ∗ F)
    from sepConj_left_comm _ _ _]
  wp_sym_steps 3
  conv in memRegion _ _ => simp only [wp_norm, arm64_norm]
  rw [← h3]
  refine wallB_wp 48#64 (.inr (.inr rfl)) _ (s1.sp + 0x80#64) pk (by simp [hpk]) (by simpa [h3] using hva2)
    _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, h2]
  · simp [wp_norm, arm64_norm]; simpa [State.spAligned, h3] using hal
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]
  intro s2 g1 g2 g3 g4
  simp only [wp_norm, arm64_norm] at g1 g3 g4
  conv in (_ ↦₆₄ _) => simp only [wp_norm, arm64_norm]
  rw [h3, show ((s.sp + 0x80#64) ↦ₛ pk ∗ s.sp ↦ₛ sk ∗ F) = (s.sp ↦ₛ sk ∗ (s.sp + 0x80#64) ↦ₛ pk ∗ F)
    from sepConj_left_comm _ _ _]
  wp_sym_steps 2
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, g2]
  · simp [wp_norm, arm64_norm, g3, h3]
  · simp [wp_norm, arm64_norm, g4, h4, TraceEvent.ofBytes]
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]

set_option maxHeartbeats 16000000 in
/-- The output block (`0x213744`): write the 128-byte secret key and the 64-byte public key
to stdout, then set up `exit_group(0)` up to its `svc` at `0x213764`. -/
theorem outp10_wp (s : State) (sk pk : List (BitVec 8)) (hsk : sk.length = 128)
    (hpk : pk.length = 64)
    (hva1 : s.sp.toNat + 128 ≤ Arm64.USER_VA_LIMIT)
    (hva2 : (s.sp + 0x80#64).toNat + 64 ≤ Arm64.USER_VA_LIMIT)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x213744#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x213764#64 → s1.status = .Running → s1.sp = s.sp →
      s1.trace = s.trace ++ TraceEvent.ofBytes .stdout sk ++ TraceEvent.ofBytes .stdout pk →
      s1.readReg64 (.gpr 0#5) = 0#64 → s1.readReg64 (.gpr 8#5) = 94#64 →
      SepWP Harness.Text.mainProg 0x213764#64 s1
        (((s.sp - 16#64) ↦₆₄ 0x21375c#64) ∗ (s.sp ↦ₛ sk) ∗ ((s.sp + 0x80#64) ↦ₛ pk) ∗ F) post) :
    SepWP Harness.Text.mainProg 0x213764#64 s
      (memRegion (s.sp - 16#64) 8 ∗ (s.sp ↦ₛ sk) ∗ ((s.sp + 0x80#64) ↦ₛ pk) ∗ F) post := by
  have hcode := outp10_hasCode
  wp_sym_steps 3
  refine wallB_wp 128#64 (.inl rfl) _ s.sp sk (by simp [hsk]) (by simpa using hva1) _ _ _
    ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, hrun]
  · simp [wp_norm, arm64_norm]; simpa [State.spAligned] using hal
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]
  intro s1 h1 h2 h3 h4
  simp only [wp_norm, arm64_norm] at h1 h3 h4
  refine SepWP.weaken_pre (sepConj_mono_left (pointsTo64_entails_memRegion _ _)) ?_
  rw [show (s.sp ↦ₛ sk ∗ (s.sp + 0x80#64) ↦ₛ pk ∗ F) = ((s.sp + 0x80#64) ↦ₛ pk ∗ s.sp ↦ₛ sk ∗ F)
    from sepConj_left_comm _ _ _]
  wp_sym_steps 3
  conv in memRegion _ _ => simp only [wp_norm, arm64_norm]
  rw [← h3]
  refine wall_wp 64#64 (.inl rfl) _ (s1.sp + 0x80#64) pk (by simp [hpk]) (by simpa [h3] using hva2)
    _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, h2]
  · simp [wp_norm, arm64_norm]; simpa [State.spAligned, h3] using hal
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]
  intro s2 g1 g2 g3 g4
  simp only [wp_norm, arm64_norm] at g1 g3 g4
  conv in (_ ↦₆₄ _) => simp only [wp_norm, arm64_norm]
  rw [h3, show ((s.sp + 0x80#64) ↦ₛ pk ∗ s.sp ↦ₛ sk ∗ F) = (s.sp ↦ₛ sk ∗ (s.sp + 0x80#64) ↦ₛ pk ∗ F)
    from sepConj_left_comm _ _ _]
  wp_sym_steps 2
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm, g2]
  · simp [wp_norm, arm64_norm, g3, h3]
  · simp [wp_norm, arm64_norm, g4, h4, TraceEvent.ofBytes]
  · simp [wp_norm, arm64_norm]
  · simp [wp_norm, arm64_norm]

end Harness.Main
