/-
Whole-ELF keygen correctness for SLH-DSA-SHAKE-256f: from the ELF entry, for stdin
`[0, 11] ++ SK.seed ++ SK.prf ++ PK.seed` (32-byte seeds), the harness exits with code 0 and
stdout exactly `SK ‖ PK`, which equals FIPS 205's `slh_keygen_internal` for SHAKE-256f.
-/
import Harness.Main.InitAll
import Harness.Main.StepsAll
import Harness.Main.Wrap32
open Arm64 Arm64.Process ProofLib ProofLib.ProgramReflection ProofLib.StdStartup KeccakBin KeccakBin.Round Harness.Sponge.Finish
  Harness.Adrs Harness.MemOps Harness.Shake.Xmss16 Harness.Shake.Kg16 Harness.Shake.Kg32

namespace Harness.Main

arm64_proof_prelude

/-- The stack scratch below the initial `sp` (`S`), cut into the pieces the SHAKE-256f keygen path uses. -/
theorem stack_split_256f (S : BitVec 64) :
    memRegion (S - 3024#64) 3024 =
      stackFrameAt (S - 0x100#64) (112 + Harness.Shake.Xmss32.frameN 4) ∗
      memRegion (S - 0x100#64) 8 ∗
      memRegion (S - 0xf8#64) 8 ∗
      memRegion (S - 0xf0#64) 8 ∗
      memRegion (S - 0xe8#64) 8 ∗
      memRegion (S - 0xe0#64) 8 ∗
      memRegion (S - 0xd8#64) 8 ∗
      memRegion (S - 0xd0#64) 128 ∗
      memRegion (S - 0x50#64) 64 ∗
      memRegion (S - 0x10#64) 8 ∗
      memRegion (S - 0x8#64) 8 := by
  rw [show 112 + Harness.Shake.Xmss32.frameN 4 = 2768 from rfl, stackFrameAt_eq_memRegion (S - 0x100#64) 2768 (by decide),
    show S - 0x100#64 - BitVec.ofNat 64 2768 = S - 3024#64 by bv_omega]
  rw [memRegion_split' (b := S - 3024#64) (N := 3024) (n := 2768) (k := 256) (b' := S - 0x100#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0x100#64) (N := 256) (n := 8) (k := 248) (b' := S - 0xf8#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xf8#64) (N := 248) (n := 8) (k := 240) (b' := S - 0xf0#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xf0#64) (N := 240) (n := 8) (k := 232) (b' := S - 0xe8#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xe8#64) (N := 232) (n := 8) (k := 224) (b' := S - 0xe0#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xe0#64) (N := 224) (n := 8) (k := 216) (b' := S - 0xd8#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xd8#64) (N := 216) (n := 8) (k := 208) (b' := S - 0xd0#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xd0#64) (N := 208) (n := 128) (k := 80) (b' := S - 0x50#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0x50#64) (N := 80) (n := 64) (k := 16) (b' := S - 0x10#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0x10#64) (N := 16) (n := 8) (k := 8) (b' := S - 0x8#64) rfl (by bv_omega) (by decide)]

/-- The 98 input bytes: op 0 (keygen), parameter set 11 (SHAKE-256f), then the three seeds. -/
theorem inp_split_256f (a b c : List (BitVec 8)) (ha : a.length = 32) (hb : b.length = 32) :
    (0x1244640#64 ↦ₛ ([0#8, 11#8] ++ a ++ b ++ c)) =
      (0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 11#8) ∗ (0x1244642#64 ↦ₛ a) ∗
      (0x1244662#64 ↦ₛ b) ∗ (0x1244682#64 ↦ₛ c) := by
  rw [List.append_assoc, List.append_assoc, pointsToBytes_append, pointsToBytes_append,
    pointsToBytes_append, ha, hb]
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, List.length_cons, List.length_nil,
    sepConj_assoc, Nat.reduceAdd, BitVec.reduceAdd, Nat.zero_add]

/-- The secret key the harness prints for SHAKE-256f: `SK.seed ‖ SK.prf ‖ PK.seed ‖ PK.root`. -/
abbrev kgSK256f (a b c : List (BitVec 8)) : List (BitVec 8) := a ++ b ++ c ++ kgRoot32 a c 17#32 4

/-- The public key the harness prints for SHAKE-256f: `PK.seed ‖ PK.root`. -/
abbrev kgPK256f (a c : List (BitVec 8)) : List (BitVec 8) := c ++ kgRoot32 a c 17#32 4

/-- Unused stack bytes between the pieces the SHAKE-256f keygen path touches. -/
abbrev StackGaps256f (S : BitVec 64) : SepProp :=
  memRegion (S - 0xd8#64) 8 ∗ memRegion (S - 0x8#64) 8

set_option maxHeartbeats 16000000 in
/-- From the ELF entry (`0x212de0`) to the `exit_group(0)` `svc` at `0x213764`, for stdin
`[0, 11] ++ SK.seed ++ SK.prf ++ PK.seed`: `SK` then `PK` have just been written to stdout. -/
theorem main_wp_256f (s : State) (a b c : List (BitVec 8)) (ha : a.length = 32) (hb : b.length = 32)
    (hc : c.length = 32)
    (hpc : s.pc = 0x212de0#64) (hrun : s.status = .Running) (hal : s.sp.toNat % 16 = 0)
    (hlo : 3024 ≤ s.sp.toNat) (hhi : s.sp.toNat ≤ 2 ^ 48)
    (hfd : s.fs.fds 0#64 = some stdinFd) (hin : s.fs.stdin = [0#8, 11#8] ++ a ++ b ++ c) :
    SepWP Harness.Text.mainProg 0x213764#64 s
      (ROSet 0x2001bc#64 0x84#32 ∗ (memRegion (s.sp - 3024#64) 3024 ∗ (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8)))
      (fun sf _ => sf.status = .Running ∧ sf.pc = 0x213764#64 ∧
        sf.readReg64 (.gpr 0#5) = 0#64 ∧ sf.readReg64 (.gpr 8#5) = 94#64 ∧
        sf.trace = s.trace ++ TraceEvent.ofBytes .stdout (kgSK256f a b c) ++
          TraceEvent.ofBytes .stdout (kgPK256f a c)) := by
  have halS : s.spAligned = true := by
    have h := aligned_of s.sp 0#64 hal rfl
    rwa [BitVec.sub_zero] at h
  rw [stack_split_256f s.sp]
  simp only [ROSet]
  refine sepWP_of_pre_eq (P' := memRegion (s.sp - 0x100#64) 8 ∗ memRegion (s.sp - 0xf8#64) 8 ∗ memRegion (s.sp - 0xf0#64) 8 ∗ memRegion (s.sp - 0xe8#64) 8 ∗ memRegion (s.sp - 0xe0#64) 8 ∗
      (memRegion (s.sp - 0x10#64) 8 ∗ (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗
        stackFrameAt (s.sp - 0x100#64) (112 + Harness.Shake.Xmss32.frameN 4) ∗
        memRegion (s.sp - 0xd0#64) 128 ∗ memRegion (s.sp - 0x50#64) 64 ∗ StackGaps256f s.sp ∗
        (0x2001bc#64 ↦₃₂ᵣ 0x84#32) ∗ Tables ∗ Harness.Shake.Thash16.Tables2 ∗ TreeTyp ∗ rc))
    (by simp only [StackGaps256f]; ac_rfl) ?_
  refine wp_mem8_elim5 fun v0 v1 v2 v3 v4 => ?_
  generalize hK : (((s.sp - 0x100#64) ↦₆₄ v0) ∗ ((s.sp - 0xf8#64) ↦₆₄ v1) ∗ ((s.sp - 0xf0#64) ↦₆₄ v2) ∗ ((s.sp - 0xe8#64) ↦₆₄ v3) ∗ ((s.sp - 0xe0#64) ↦₆₄ v4) ∗
      stackFrameAt (s.sp - 0x100#64) (112 + Harness.Shake.Xmss32.frameN 4) ∗
      memRegion (s.sp - 0xd0#64) 128 ∗ memRegion (s.sp - 0x50#64) 64 ∗ StackGaps256f s.sp ∗
      Tables ∗ Harness.Shake.Thash16.Tables2 ∗ TreeTyp ∗ rc) = K
  refine sepWP_of_pre_eq (P' := memRegion (s.sp - 0x10#64) 8 ∗
      ((0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗ (0x2001bc#64 ↦₃₂ᵣ 0x84#32) ∗ K))
    (by rw [← hK]; ac_rfl) ?_
  refine start_wp s _ _ _ hpc hrun halS ?_
  intro s1 hpc1 hrun1 hsp1 h0 h1 h2 h8 h9 h10 h11 hfs1 htr1
  refine sepWP_of_pre_eq (P' := (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗
      (((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ (0x2001bc#64 ↦₃₂ᵣ 0x84#32) ∗ K))
    (by ac_rfl) ?_
  have hinlen : ([0#8, 11#8] ++ a ++ b ++ c).length = 98 := by simp [ha, hb, hc]
  refine read_wp s1 ([0#8, 11#8] ++ a ++ b ++ c) _ (by rw [hinlen]; decide) (by rw [hinlen]; decide)
    List.length_replicate _ _ _ hpc1 hrun1 h0 h1 h2 h8 h9 h10 h11 (by rw [hfs1]; exact hfd)
    (by rw [hfs1]; exact hin) ?_
  intro s2 hpc2 hrun2 hsp2 h9' htr2
  rw [hinlen, inp_split_256f a b c ha hb]
  generalize hD : ((0x1244640#64 + 98#64) ↦ₛ List.drop 98 (List.replicate 0x100000 0#8)) = D
  refine sepWP_of_pre_eq (P' := (0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 11#8) ∗
      (0x2001bc#64 ↦₃₂ᵣ 0x84#32) ∗ ((0x1244642#64 ↦ₛ a) ∗ (0x1244662#64 ↦ₛ b) ∗
        (0x1244682#64 ↦ₛ c) ∗ D ∗ ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ K))
    (by ac_rfl) ?_
  refine dispatch11_wp s2 _ _ _ hpc2 hrun2 (by rw [h9', hinlen]) ?_
  intro s3 hpc3 hrun3 hsp3 hx0 hx1 hx30 htr3 hfs3
  subst hK
  have hS3 : s3.sp = s.sp - 0xd0#64 := by rw [hsp3, hsp2, hsp1]
  have hal3 : s3.spAligned = true := by
    simp only [State.spAligned, hS3]; exact aligned_of _ _ hal rfl
  refine sepWP_of_pre_eq ?_ (wrap11_kg s3 a b c ha hb hc v0 v1 v2 v3 v4
    (StackGaps256f s.sp ∗ (0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 11#8) ∗
      (0x2001bc#64 ↦₃₂ᵣ 0x84#32) ∗ D ∗ ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ Harness.Shake.Thash16.Tables2) _ _ hpc3 hrun3 hal3
    (by rw [hx0, hsp3]) (by rw [hx1, hsp3]) ?_)
  · rw [hS3, show s.sp - 0xd0#64 - 48#64 = s.sp - 0x100#64 from by bv_omega,
      show s.sp - 0xd0#64 - 40#64 = s.sp - 0xf8#64 from by bv_omega,
      show s.sp - 0xd0#64 - 32#64 = s.sp - 0xf0#64 from by bv_omega,
      show s.sp - 0xd0#64 - 24#64 = s.sp - 0xe8#64 from by bv_omega,
      show s.sp - 0xd0#64 - 16#64 = s.sp - 0xe0#64 from by bv_omega,
      show s.sp - 0xd0#64 + 0x80#64 = s.sp - 0x50#64 from by bv_omega]
    ac_rfl
  intro s4 hpc4 hrun4 hal4 hsp4 htr4
  rw [hx30] at hpc4
  refine SepWP.weaken_pre (sepConj_mono_left (pointsTo64_entails_memRegion _ _)) ?_
  have hroot : (kgRoot32 a c 17#32 4).length = 32 := Harness.Shake.Xmss32.xmssH_length _ _ _ _ _ _
  have hcode := kgcall11_hasCode
  wp_sym_steps 1
  have hS5 : (s4.setPC 0x213744#64).sp = s.sp - 0xd0#64 := by rw [← hS3, ← hsp4]; rfl
  refine sepWP_of_pre_eq ?_ (outp10_wp (s4.setPC 0x213744#64) (kgSK256f a b c) (kgPK256f a c)
    (by simp [ha, hb, hc, hroot]) (by simp [hc, hroot])
    (by rw [hS5]; unfold Arm64.USER_VA_LIMIT; bv_omega)
    (by rw [hS5]; unfold Arm64.USER_VA_LIMIT; bv_omega)
    (KgRest32 s3.sp 4 a b c ∗ (StackGaps256f s.sp ∗ (0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 11#8) ∗
      (0x2001bc#64 ↦₃₂ᵣ 0x84#32) ∗ D ∗ ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ Harness.Shake.Thash16.Tables2)) _ rfl hrun4 hal4 ?_)
  · rw [show (s4.setPC 0x213744#64).sp = s3.sp by rw [← hsp4]; rfl]
  intro s5 hpc5 hrun5 _ htr5 hx05 hx85
  refine SepWP.done hpc5 hrun5 ⟨hrun5, hpc5, hx05, hx85, ?_⟩
  rw [htr5, show (s4.setPC 0x213744#64).trace = s4.trace from rfl, htr4, htr3, htr2, htr1]

/-- Inputs the SHAKE-256f keygen proof covers: a valid process whose stdin is the keygen request
`[0, 11] ++ SK.seed ++ SK.prf ++ PK.seed` (32-byte seeds). -/
abbrev KeygenPre256f (inputs : ProcessInputs) : Prop :=
  inputs.Valid ∧ ∃ a b c : List (BitVec 8), a.length = 32 ∧ b.length = 32 ∧ c.length = 32 ∧
    inputs.stdin = [0#8, 11#8] ++ a ++ b ++ c

/-- What the harness prints for that request: stdout is exactly `SK` (128 bytes) then `PK` (64 bytes). -/
abbrev KeygenPost256f (inputs : ProcessInputs) (out : ProcessOutcome) : Prop :=
  ∀ a b c : List (BitVec 8), a.length = 32 → b.length = 32 → c.length = 32 →
    inputs.stdin = [0#8, 11#8] ++ a ++ b ++ c →
    out.stdout = kgSK256f a b c ++ kgPK256f a c

set_option maxHeartbeats 4000000 in
/-- **Whole-ELF keygen correctness (SHAKE-256f)**: run from the ELF entry under `Program.pureMem`, for
every valid process whose stdin is a SHAKE-256f keygen request, the harness exits with code 0, no
signal, and stdout exactly `SK ‖ PK`. -/
theorem keygen_correct_256f : ElfCorrect Harness.elfBytes KeygenPre256f KeygenPost256f := by
  refine ElfCorrect.intro harness_parse ?_
  rintro inputs - ⟨hvalid, a, b, c, ha, hb, hc, hstdin⟩
  obtain ⟨s0, hload, hinfo⟩ :=
    loadState_ok_initialStackInfo harnessElf harnessElf_wf hvalid (by unfold STACK_BASE_MIN; decide)
  have hm := init_memK hload hinfo 0x2001bc#64 0x84#32 (by decide) (by decide) (by rfl_kernel) 3024 (by decide)
  have hal : s0.sp.toNat % 16 = 0 := by rw [hinfo.s0_sp]; exact hinfo.sp0_align16
  have hlo : 3024 ≤ s0.sp.toNat := by
    have h1 := hinfo.stackBase_floor
    have h2 := hinfo.sp0_headroom.2
    rw [hinfo.s0_sp]; unfold STACK_BASE_MIN at h1; omega
  have hhi : s0.sp.toNat ≤ 2 ^ 48 := by
    obtain ⟨_, _, h3, h4, h5, h6, _, _, h9⟩ := hinfo.addrs_nat
    have h10 := hinfo.stackTop_align.2.2
    rw [hinfo.s0_sp]; unfold TASK_SIZE at h10; omega
  have hwp := main_wp_256f s0 a b c ha hb hc (by rw [hinfo.s0_pc]; rfl) hinfo.s0_status hal hlo hhi
    (by rw [hinfo.s0_fs]; exact stdinFd_init inputs) (by rw [hinfo.s0_fs]; exact hstdin)
  refine ElfImageCorrect.of_noHooks_exits_with (Program.NoHooks.of_eq_none rfl rfl) hload
    (codeLoaded hload) ?_
  refine exits_with_of_reaches_pc (SepWP.to_reaches_pc hwp (R := emp) (by rw [sepConj_emp]; exact hm))
    (fun sm hpcm hrunm hmid => ?_)
  obtain ⟨_, _, _, _, hx0, hx8, htr⟩ := hmid
  refine exits_with_step hrunm
    (by rw [hpcm]; exact Program.fetch_of_hasCode_decodeAt 8 outp10_hasCode (by rfl) (by rfl)) ?_
  rw [show BitVec.extractLsb' 5 16 3556769793#32 = 0#16 from by decide, Program.evalInst_svc0, show Harness.Text.mainProg.svc = Syscall.standard from rfl,
    evalSvc_standard, ← show execSyscall = Syscall.standard from rfl,
    execSyscall_exit_group sm (by simpa using hx8)]
  refine exits_with_refl (by simp [hx0]) ?_
  intro a' b' c' ha' hb' hc' hstdin'
  obtain ⟨rfl, rfl, rfl⟩ := stdin_splitN (by rw [ha, ha']) (by rw [hb, hb']) (hstdin ▸ hstdin')
  simp only [ProcessOutcome.ofState]
  rw [show (sm.setStatus (.Exited (sm.readReg64 .x0))).trace = sm.trace from rfl, htr,
    hinfo.s0_trace, stdout_ofBytes]
  all_goals simp [ProcessOutcome.traceStreamBytes]

/-- The SHAKE-256f keygen output is FIPS 205's `slh_keygen_internal` for SLH-DSA-SHAKE-256f. -/
theorem kg_eq_spec_256f (a b c : List (BitVec 8)) :
    (kgSK256f a b c, kgPK256f a c) = Spec.slhKeygenInternal Spec.shake_256f a b c :=
  Harness.Shake.Kg32.kg32_eq_spec Spec.shake_256f rfl rfl rfl a b c (by decide) (by decide)
    (by decide)

/-- What the harness prints for a SHAKE-256f keygen request, against the FIPS 205 reference. -/
abbrev KeygenSpecPost256f (inputs : ProcessInputs) (out : ProcessOutcome) : Prop :=
  ∀ a b c : List (BitVec 8), a.length = 32 → b.length = 32 → c.length = 32 →
    inputs.stdin = [0#8, 11#8] ++ a ++ b ++ c →
    out.stdout = (Spec.slhKeygenInternal Spec.shake_256f a b c).1 ++
      (Spec.slhKeygenInternal Spec.shake_256f a b c).2

/-- **Whole-ELF keygen correctness against FIPS 205 (SHAKE-256f)**: for every valid process whose stdin
is a SHAKE-256f keygen request, the harness exits with code 0, no signal, and stdout exactly the
`SK ‖ PK` that `Spec.slhKeygenInternal Spec.shake_256f` returns. -/
theorem keygen_correct_spec_256f : ElfCorrect Harness.elfBytes KeygenPre256f KeygenSpecPost256f :=
  ElfRunsTo.mono keygen_correct_256f (fun _ h => h)
    (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, fun a b c ha hb hc hs => by
      rw [h3 a b c ha hb hc hs, ← kg_eq_spec_256f]⟩)
    (fun _ _ _ h => h)

end Harness.Main
