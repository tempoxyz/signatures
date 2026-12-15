/-
Whole-ELF steps of the harness keygen path: `write_all` (`0x214140`), and the bridge from the
subroutine proofs (over `Harness.Text.textProg`, where every `svc` traps) to the whole-ELF run
(over `Harness.Text.mainProg`, the standard `svc` handler).
-/
import Harness.Main.Code
import ProofLib.SepLogic.WP.StepsProcess
open Arm64 ProofLib

namespace Harness.Main

theorem mainProg_externAt (pc : BitVec 64) : Harness.Text.mainProg.externAt? pc = none := by
  simp [Harness.Text.mainProg, Program.ofWords, Program.externAt?, Program.hookAtOff?]

/-- A run of `textProg` that ends `.Running` executed no `svc` (each would have trapped), so
it is a run of `mainProg` that leaves the trace alone. -/
theorem steps_textProg_to_mainProg {s sf : State} (h : Steps Harness.Text.textProg s sf)
    (hrun : sf.status = .Running) :
    Steps Harness.Text.mainProg s sf ∧ sf.trace = s.trace := by
  obtain ⟨h1, h2⟩ := steps_lift_noSyscalls (prog := Harness.Text.mainProg) mainProg_externAt rfl
    (Harness.Text.textProg_eq_withSvc ▸ h) hrun
  exact ⟨h1, h2.1⟩

/-- Framed call, in a whole-ELF proof over `mainProg`, of a subroutine verified over `textProg`
(that cannot panic, exit or run out of memory): the continuation also learns that the call left
the trace unchanged. -/
theorem call_textProg_frame {α : Type} {entry target_pc : BitVec 64} {spec : Spec α}
    (hcall : subroutine_ok Harness.Text.textProg entry spec)
    {x : α} {s : State} {Pre F : SepProp} {post : State → SepProp → Prop}
    {oom : State → SepProp} {ret_pc : BitVec 64}
    (hpc : s.pc = entry) (hrun : s.status = .Running) (hsp_align : s.spAligned = true)
    (hlr : s.readReg64 Reg.lr = ret_pc)
    (hpre : ∀ R : SepProp, (s.mem ⊨ Pre ∗ R) → (s.mem ⊨ spec.pre x s ∗ (F ∗ R)))
    (h_no_panic : ∀ R' sf, sf.status = .Panicked → ¬(sf.mem ⊨ spec.onPanic x s sf ∗ R'))
    (h_no_exit : ∀ R' code sf, sf.status = .Exited code → ¬(sf.mem ⊨ spec.onExit x code s sf ∗ R'))
    (h_no_oom : ∀ R' sf, sf.status = .OutOfMemory → ¬(sf.mem ⊨ spec.onOom x s sf ∗ R'))
    (hnext : ∀ sf : State, sf.pc = ret_pc → sf.status = .Running →
      sf.sp = s.sp → CalleeSavedPreserved s sf → sf.trace = s.trace →
      SepWP Harness.Text.mainProg target_pc sf (spec.post x s sf ∗ F) post oom) :
    SepWP Harness.Text.mainProg target_pc s Pre post oom := by
  unfold SepWP reaches_pc
  intro R hm hL
  have hQL : Harness.Text.textProg.CodeLoaded s.mem := hL.of_base_code rfl rfl
  obtain ⟨sm, hsteps, hout⟩ :=
    reaches_outcome_iff.1
      (subroutine_ok_apply_outcome hcall x (F ∗ R) hpc hrun (hpre R hm) hsp_align) hQL
  rcases hout with ⟨⟨hpcm, _, hrunm⟩, ⟨hspm, hcsm⟩, hpostM⟩ | ⟨hpan, hpostM⟩ |
      ⟨code, hex, hpostM⟩ | ⟨hoom_st, hpostM⟩
  · obtain ⟨hstepsP, htr⟩ := steps_textProg_to_mainProg hsteps hrunm
    rw [← sepConj_assoc] at hpostM
    rw [hlr] at hpcm
    obtain ⟨sf, hsteps', hout'⟩ :=
      SepWP.elim (hnext sm hpcm hrunm hspm hcsm htr) hpostM (hstepsP.codeLoaded hL)
    exact ⟨sf, hstepsP.trans hsteps', hout'⟩
  · exact (h_no_panic (F ∗ R) sm hpan hpostM).elim
  · exact (h_no_exit (F ∗ R) code sm hex hpostM).elim
  · exact (h_no_oom (F ∗ R) sm hoom_st hpostM).elim

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- `write_all(buf, cnt)` for one short write to stdout that the kernel takes whole. -/
theorem wall_wp (cnt : BitVec 64) (hc : cnt = 64#64 ∨ cnt = 32#64) (s : State) (buf : BitVec 64)
    (bs : List (BitVec 8)) (hlen : bs.length = cnt.toNat)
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
  rcases hc with rfl | rfl
  · wp_sym_steps 6
    rw [sepConj_left_comm]
    apply SepWP.step_svc_write_stdio true (pc := 0x214158#64) (buf := buf) (count := 64#64)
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
    apply SepWP.step_svc_write_stdio true (pc := 0x214158#64) (buf := buf) (count := 32#64)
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
/-- The output block (`0x2136c4`): write the 64-byte secret key and the 32-byte public key to
stdout, then set up `exit_group(0)` up to its `svc` at `0x2136e4`. -/
theorem outp_wp (s : State) (sk pk : List (BitVec 8)) (hsk : sk.length = 64)
    (hpk : pk.length = 32)
    (hva1 : s.sp.toNat + 64 ≤ Arm64.USER_VA_LIMIT)
    (hva2 : (s.sp + 0x80#64).toNat + 32 ≤ Arm64.USER_VA_LIMIT)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2136c4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = 0x2136e4#64 → s1.status = .Running → s1.sp = s.sp →
      s1.trace = s.trace ++ TraceEvent.ofBytes .stdout sk ++ TraceEvent.ofBytes .stdout pk →
      s1.readReg64 (.gpr 0#5) = 0#64 → s1.readReg64 (.gpr 8#5) = 94#64 →
      SepWP Harness.Text.mainProg 0x2136e4#64 s1
        (((s.sp - 16#64) ↦₆₄ 0x2136dc#64) ∗ (s.sp ↦ₛ sk) ∗ ((s.sp + 0x80#64) ↦ₛ pk) ∗ F) post) :
    SepWP Harness.Text.mainProg 0x2136e4#64 s
      (memRegion (s.sp - 16#64) 8 ∗ (s.sp ↦ₛ sk) ∗ ((s.sp + 0x80#64) ↦ₛ pk) ∗ F) post := by
  have hcode := outp_hasCode
  wp_sym_steps 3
  refine wall_wp 64#64 (.inl rfl) _ s.sp sk (by simp [hsk]) (by simpa using hva1) _ _ _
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
  refine wall_wp 32#64 (.inr rfl) _ (s1.sp + 0x80#64) pk (by simp [hpk]) (by simpa [h3] using hva2)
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

