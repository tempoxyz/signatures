import Harness.Main.InitMem
import Harness.Main.Entry
import Harness.Main.Steps
open Arm64 Arm64.Process ProofLib ProofLib.StdStartup KeccakBin KeccakBin.Round Harness.Sponge.Finish
  Harness.Adrs Harness.MemOps Harness.Shake.Xmss16 Harness.Shake.Start16 Harness.Shake.Kg16

namespace Harness.Main

arm64_proof_prelude

/-- The stack scratch below the initial `sp` (`S`), cut into the pieces the keygen path uses. -/
theorem stack_split (S : BitVec 64) :
    memRegion (S - 4848#64) 4848 =
      stackFrameAt (S - 0xf0#64) (80 + frameN 3) ∗ memRegion (S - 0xf0#64) 8 ∗
      memRegion (S - 0xe8#64) 8 ∗ memRegion (S - 0xe0#64) 8 ∗ memRegion (S - 0xd8#64) 8 ∗
      memRegion (S - 0xd0#64) 64 ∗ memRegion (S - 0x90#64) 64 ∗ memRegion (S - 0x50#64) 32 ∗
      memRegion (S - 0x30#64) 32 ∗ memRegion (S - 0x10#64) 8 ∗ memRegion (S - 8#64) 8 := by
  rw [show 80 + frameN 3 = 4608 from rfl, stackFrameAt_eq_memRegion (S - 0xf0#64) 4608 (by decide),
    show S - 0xf0#64 - BitVec.ofNat 64 4608 = S - 4848#64 by bv_omega]
  rw [memRegion_split' (b := S - 4848#64) (N := 4848) (n := 4608) (k := 240) (b' := S - 0xf0#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xf0#64) (N := 240) (n := 8) (k := 232) (b' := S - 0xe8#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xe8#64) (N := 232) (n := 8) (k := 224) (b' := S - 0xe0#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xe0#64) (N := 224) (n := 8) (k := 216) (b' := S - 0xd8#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xd8#64) (N := 216) (n := 8) (k := 208) (b' := S - 0xd0#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xd0#64) (N := 208) (n := 64) (k := 144) (b' := S - 0x90#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0x90#64) (N := 144) (n := 64) (k := 80) (b' := S - 0x50#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0x50#64) (N := 80) (n := 32) (k := 48) (b' := S - 0x30#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0x30#64) (N := 48) (n := 32) (k := 16) (b' := S - 0x10#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0x10#64) (N := 16) (n := 8) (k := 8) (b' := S - 8#64) rfl (by bv_omega) (by decide)]

/-- The 50 input bytes: op 0 (keygen), parameter set 7 (SHAKE-128f), then the three seeds. -/
theorem inp_split (a b c : List (BitVec 8)) (ha : a.length = 16) (hb : b.length = 16) :
    (0x1244640#64 ↦ₛ ([0#8, 7#8] ++ a ++ b ++ c)) =
      (0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 7#8) ∗ (0x1244642#64 ↦ₛ a) ∗
      (0x1244652#64 ↦ₛ b) ∗ (0x1244662#64 ↦ₛ c) := by
  rw [List.append_assoc, List.append_assoc, pointsToBytes_append, pointsToBytes_append,
    pointsToBytes_append, ha, hb]
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, List.length_cons, List.length_nil,
    sepConj_assoc, Nat.reduceAdd, BitVec.reduceAdd, Nat.zero_add]

theorem wp_mem8_elim {target : BitVec 64} {s : State} {a : BitVec 64} {P : SepProp}
    {post : State → SepProp → Prop}
    (h : ∀ v, SepWP Harness.Text.mainProg target s ((a ↦₆₄ v) ∗ P) post) :
    SepWP Harness.Text.mainProg target s (memRegion a 8 ∗ P) post := by
  rw [memRegion_eight]; simp only [sepExists_sepConj_left]; exact SepWP.exists_elim h

theorem wp_mem8_elim3 {target : BitVec 64} {s : State} {a0 a1 a2 : BitVec 64} {P : SepProp}
    {post : State → SepProp → Prop}
    (h : ∀ v0 v1 v2, SepWP Harness.Text.mainProg target s
      ((a0 ↦₆₄ v0) ∗ (a1 ↦₆₄ v1) ∗ (a2 ↦₆₄ v2) ∗ P) post) :
    SepWP Harness.Text.mainProg target s
      (memRegion a0 8 ∗ memRegion a1 8 ∗ memRegion a2 8 ∗ P) post := by
  rw [memRegion_eight a0, memRegion_eight a1, memRegion_eight a2]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  exact SepWP.exists_elim fun x => SepWP.exists_elim fun y => SepWP.exists_elim fun z => h z y x

theorem and15 (x : BitVec 64) : (x &&& 0b1111#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and, show (0b1111#64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem aligned_of (S : BitVec 64) (k : BitVec 64) (h : S.toNat % 16 = 0) (hk : k.toNat % 16 = 0) :
    ((S - k) &&& 0b1111#64 == 0#64) = true := by
  simp only [beq_iff_eq]
  apply BitVec.eq_of_toNat_eq
  rw [and15]
  bv_omega

/-- The secret key the harness prints: `SK.seed ‖ SK.prf ‖ PK.seed ‖ PK.root`. -/
abbrev kgSK (a b c : List (BitVec 8)) : List (BitVec 8) := a ++ b ++ c ++ kgRoot16 a c 22#32 3

/-- The public key the harness prints: `PK.seed ‖ PK.root`. -/
abbrev kgPK (a c : List (BitVec 8)) : List (BitVec 8) := c ++ kgRoot16 a c 22#32 3

/-- Unused stack bytes between the pieces the keygen path touches. -/
abbrev StackGaps (S : BitVec 64) : SepProp :=
  memRegion (S - 0xd8#64) 8 ∗ memRegion (S - 0x90#64) 64 ∗ memRegion (S - 0x30#64) 32 ∗
    memRegion (S - 8#64) 8

set_option maxHeartbeats 16000000 in
/-- From the ELF entry (`0x212de0`) to the `exit_group(0)` `svc` at `0x2136e4`, for stdin
`[0, 7] ++ SK.seed ++ SK.prf ++ PK.seed`: `SK` then `PK` have just been written to stdout. -/
theorem main_wp (s : State) (a b c : List (BitVec 8)) (ha : a.length = 16) (hb : b.length = 16)
    (hc : c.length = 16)
    (hpc : s.pc = 0x212de0#64) (hrun : s.status = .Running) (hal : s.sp.toNat % 16 = 0)
    (hlo : 4848 ≤ s.sp.toNat) (hhi : s.sp.toNat ≤ 2 ^ 48)
    (hfd : s.fs.fds 0#64 = some stdinFd) (hin : s.fs.stdin = [0#8, 7#8] ++ a ++ b ++ c) :
    SepWP Harness.Text.mainProg 0x2136e4#64 s
      (ROAll ∗ (memRegion (s.sp - 4848#64) 4848 ∗ (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8)))
      (fun sf _ => sf.status = .Running ∧ sf.pc = 0x2136e4#64 ∧
        sf.readReg64 (.gpr 0#5) = 0#64 ∧ sf.readReg64 (.gpr 8#5) = 94#64 ∧
        sf.trace = s.trace ++ TraceEvent.ofBytes .stdout (kgSK a b c) ++
          TraceEvent.ofBytes .stdout (kgPK a c)) := by
  have halS : s.spAligned = true := by
    have h := aligned_of s.sp 0#64 hal rfl
    rwa [BitVec.sub_zero] at h
  rw [stack_split s.sp]
  simp only [ROAll]
  refine sepWP_of_pre_eq (P' := memRegion (s.sp - 0xf0#64) 8 ∗ memRegion (s.sp - 0xe8#64) 8 ∗
      memRegion (s.sp - 0xe0#64) 8 ∗
      (memRegion (s.sp - 0x10#64) 8 ∗ (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗
        stackFrameAt (s.sp - 0xf0#64) (80 + Harness.Shake.Xmss16.frameN 3) ∗
        memRegion (s.sp - 0xd0#64) 64 ∗ memRegion (s.sp - 0x50#64) 32 ∗ StackGaps s.sp ∗
        (0x2001ac#64 ↦₃₂ᵣ 0x264#32) ∗ Tables ∗ Harness.Shake.Thash16.Tables2 ∗ TreeTyp ∗ rc))
    (by simp only [StackGaps]; ac_rfl) ?_
  refine wp_mem8_elim3 fun v0 v1 v2 => ?_
  -- `K`: everything the entry/read/dispatch steps leave alone.
  generalize hK : (((s.sp - 0xf0#64) ↦₆₄ v0) ∗ ((s.sp - 0xe8#64) ↦₆₄ v1) ∗ ((s.sp - 0xe0#64) ↦₆₄ v2) ∗
      stackFrameAt (s.sp - 0xf0#64) (80 + Harness.Shake.Xmss16.frameN 3) ∗
      memRegion (s.sp - 0xd0#64) 64 ∗ memRegion (s.sp - 0x50#64) 32 ∗ StackGaps s.sp ∗
      Tables ∗ Harness.Shake.Thash16.Tables2 ∗ TreeTyp ∗ rc) = K
  refine sepWP_of_pre_eq (P' := memRegion (s.sp - 0x10#64) 8 ∗
      ((0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗ (0x2001ac#64 ↦₃₂ᵣ 0x264#32) ∗ K))
    (by rw [← hK]; ac_rfl) ?_
  refine start_wp s _ _ _ hpc hrun halS ?_
  intro s1 hpc1 hrun1 hsp1 h0 h1 h2 h8 h9 h10 h11 hfs1 htr1
  refine sepWP_of_pre_eq (P' := (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗
      (((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ (0x2001ac#64 ↦₃₂ᵣ 0x264#32) ∗ K))
    (by ac_rfl) ?_
  have hinlen : ([0#8, 7#8] ++ a ++ b ++ c).length = 50 := by simp [ha, hb, hc]
  refine read_wp s1 ([0#8, 7#8] ++ a ++ b ++ c) _ (by rw [hinlen]; decide) (by rw [hinlen]; decide)
    List.length_replicate _ _ _ hpc1 hrun1 h0 h1 h2 h8 h9 h10 h11 (by rw [hfs1]; exact hfd)
    (by rw [hfs1]; exact hin) ?_
  intro s2 hpc2 hrun2 hsp2 h9' htr2
  rw [hinlen, inp_split a b c ha hb]
  generalize hD : ((0x1244640#64 + 50#64) ↦ₛ List.drop 50 (List.replicate 0x100000 0#8)) = D
  refine sepWP_of_pre_eq (P' := (0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 7#8) ∗
      (0x2001ac#64 ↦₃₂ᵣ 0x264#32) ∗ ((0x1244642#64 ↦ₛ a) ∗ (0x1244652#64 ↦ₛ b) ∗
        (0x1244662#64 ↦ₛ c) ∗ D ∗ ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ K))
    (by ac_rfl) ?_
  refine dispatch_wp s2 _ _ _ hpc2 hrun2 (by rw [h9', hinlen]) ?_
  intro s3 hpc3 hrun3 hsp3 hx0 hx1 hx30 htr3 hfs3
  subst hK
  have hS3 : s3.sp = s.sp - 0xd0#64 := by rw [hsp3, hsp2, hsp1]
  have hal3 : s3.spAligned = true := by
    simp only [State.spAligned, hS3]; exact aligned_of _ _ hal rfl
  refine sepWP_of_pre_eq ?_ (wrap_kg s3 a b c ha hb hc v0 v1 v2
    (StackGaps s.sp ∗ (0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 7#8) ∗
      (0x2001ac#64 ↦₃₂ᵣ 0x264#32) ∗ D ∗ ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64)) _ _ hpc3 hrun3 hal3
    (by rw [hx0, hsp3]) (by rw [hx1, hsp3]) ?_)
  · rw [hS3, show s.sp - 0xd0#64 - 32#64 = s.sp - 0xf0#64 from by bv_omega,
      show s.sp - 0xd0#64 - 24#64 = s.sp - 0xe8#64 from by bv_omega,
      show s.sp - 0xd0#64 - 16#64 = s.sp - 0xe0#64 from by bv_omega,
      show s.sp - 0xd0#64 + 0x80#64 = s.sp - 0x50#64 from by bv_omega]
    ac_rfl
  intro s4 hpc4 hrun4 hal4 hsp4 htr4
  rw [hx30] at hpc4
  refine SepWP.weaken_pre (sepConj_mono_left (pointsTo64_entails_memRegion _ _)) ?_
  have hcode := kgcall_hasCode
  wp_sym_steps 1
  have hroot : (kgRoot16 a c 22#32 3).length = 16 := xmssH_length _ _ _ _ _ _
  have hS5 : (s4.setPC 0x2136c4#64).sp = s.sp - 0xd0#64 := by rw [← hS3, ← hsp4]; rfl
  refine sepWP_of_pre_eq ?_ (outp_wp (s4.setPC 0x2136c4#64) (kgSK a b c) (kgPK a c)
    (by simp [ha, hb, hc, hroot]) (by simp [hc, hroot])
    (by rw [hS5]; unfold Arm64.USER_VA_LIMIT; bv_omega)
    (by rw [hS5]; unfold Arm64.USER_VA_LIMIT; bv_omega)
    (KgRest s3.sp a b c ∗ StackGaps s.sp ∗ (0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 7#8) ∗
      (0x2001ac#64 ↦₃₂ᵣ 0x264#32) ∗ D ∗ ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64)) _ rfl hrun4 hal4 ?_)
  · rw [show (s4.setPC 0x2136c4#64).sp = s3.sp by rw [← hsp4]; rfl]
  intro s5 hpc5 hrun5 _ htr5 hx05 hx85
  refine SepWP.done hpc5 hrun5 ⟨hrun5, hpc5, hx05, hx85, ?_⟩
  rw [htr5, show (s4.setPC 0x2136c4#64).trace = s4.trace from rfl, htr4, htr3, htr2, htr1]

theorem stdout_ofBytes (t : List TraceEvent) (x y : List (BitVec 8)) :
    ProcessOutcome.traceStreamBytes .stdout (t ++ TraceEvent.ofBytes .stdout x ++ TraceEvent.ofBytes .stdout y) =
      ProcessOutcome.traceStreamBytes .stdout t ++ x ++ y := by
  have hb : ∀ z : List (BitVec 8),
      ProcessOutcome.traceStreamBytes .stdout (TraceEvent.ofBytes .stdout z) = z := by
    intro z; induction z with
    | nil => rfl
    | cons b z ih =>
      simp only [ProcessOutcome.traceStreamBytes, TraceEvent.ofBytes, List.map_cons,
        List.filterMap_cons] at ih ⊢
      rw [ih]; rfl
  simp only [ProcessOutcome.traceStreamBytes, List.filterMap_append] at hb ⊢
  rw [hb, hb]

theorem stdinFd_init (inputs : ProcessInputs) : (initFsState inputs).fds 0#64 = some stdinFd := by
  simp [initFsState, FsState.setFd]

theorem stdin_split {a b c a' b' c' : List (BitVec 8)} (ha : a.length = 16) (hb : b.length = 16)
    (ha' : a'.length = 16) (hb' : b'.length = 16)
    (h : [0#8, 7#8] ++ a ++ b ++ c = [0#8, 7#8] ++ a' ++ b' ++ c') : a = a' ∧ b = b' ∧ c = c' := by
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by rw [ha, ha'])
  obtain ⟨h3, h4⟩ := List.append_inj h2 (by rw [hb, hb'])
  exact ⟨h1, h3, h4⟩

/-- Inputs the keygen proof covers: a valid process whose stdin is the keygen request
`[0, 7] ++ SK.seed ++ SK.prf ++ PK.seed` (16-byte seeds, SHAKE-128f). -/
abbrev KeygenPre (inputs : ProcessInputs) : Prop :=
  inputs.Valid ∧ ∃ a b c : List (BitVec 8), a.length = 16 ∧ b.length = 16 ∧ c.length = 16 ∧
    inputs.stdin = [0#8, 7#8] ++ a ++ b ++ c

/-- What the harness prints for that request: stdout is exactly `SK` (64 bytes) then `PK` (32 bytes),
where the root is the SLH-DSA-SHAKE-128f top-layer XMSS root (`kgRoot16`). -/
abbrev KeygenPost (inputs : ProcessInputs) (out : ProcessOutcome) : Prop :=
  ∀ a b c : List (BitVec 8), a.length = 16 → b.length = 16 → c.length = 16 →
    inputs.stdin = [0#8, 7#8] ++ a ++ b ++ c →
    out.stdout = kgSK a b c ++ kgPK a c

set_option maxHeartbeats 4000000 in
/-- **Whole-ELF keygen correctness**: run from the ELF entry under `Program.pureMem`, for every
valid process whose stdin is a SHAKE-128f keygen request, the harness exits with code 0, no
signal, and stdout exactly `SK ‖ PK`. -/
theorem keygen_correct : ElfCorrect Harness.elfBytes KeygenPre KeygenPost := by
  refine ElfCorrect.intro harness_parse ?_
  rintro inputs - ⟨hvalid, a, b, c, ha, hb, hc, hstdin⟩
  obtain ⟨s0, hload, hinfo⟩ :=
    loadState_ok_initialStackInfo harnessElf harnessElf_wf hvalid (by unfold STACK_BASE_MIN; decide)
  have hm := init_mem hload hinfo
  have hal : s0.sp.toNat % 16 = 0 := by rw [hinfo.s0_sp]; exact hinfo.sp0_align16
  have hlo : 4848 ≤ s0.sp.toNat := by
    have h1 := hinfo.stackBase_floor
    have h2 := hinfo.sp0_headroom.2
    rw [hinfo.s0_sp]; unfold STACK_BASE_MIN at h1; omega
  have hhi : s0.sp.toNat ≤ 2 ^ 48 := by
    obtain ⟨_, _, h3, h4, h5, h6, _, _, h9⟩ := hinfo.addrs_nat
    have h10 := hinfo.stackTop_align.2.2
    rw [hinfo.s0_sp]; unfold TASK_SIZE at h10; omega
  have hwp := main_wp s0 a b c ha hb hc (by rw [hinfo.s0_pc]; rfl) hinfo.s0_status hal hlo hhi
    (by rw [hinfo.s0_fs]; exact stdinFd_init inputs) (by rw [hinfo.s0_fs]; exact hstdin)
  refine ElfImageCorrect.of_noHooks_exits_with (Program.NoHooks.of_eq_none rfl rfl) hload
    (codeLoaded hload) ?_
  refine exits_with_of_reaches_pc (SepWP.to_reaches_pc hwp (R := emp) (by rw [sepConj_emp]; exact hm))
    (fun sm hpcm hrunm hmid => ?_)
  obtain ⟨_, _, _, _, hx0, hx8, htr⟩ := hmid
  refine exits_with_step hrunm
    (by rw [hpcm]; exact Program.fetch_of_hasCode_decodeAt 8 outp_hasCode (by rfl) (by rfl)) ?_
  rw [show BitVec.extractLsb' 5 16 3556769793#32 = 0#16 from by decide, Program.evalInst_svc0, show Harness.Text.mainProg.svc = Syscall.standard from rfl,
    evalSvc_standard, ← show execSyscall = Syscall.standard from rfl,
    execSyscall_exit_group sm (by simpa using hx8)]
  refine exits_with_refl (by simp [hx0]) ?_
  intro a' b' c' ha' hb' hc' hstdin'
  obtain ⟨rfl, rfl, rfl⟩ := stdin_split ha hb ha' hb' (hstdin ▸ hstdin')
  simp only [ProcessOutcome.ofState]
  rw [show (sm.setStatus (.Exited (sm.readReg64 .x0))).trace = sm.trace from rfl, htr,
    hinfo.s0_trace, stdout_ofBytes]
  all_goals simp [ProcessOutcome.traceStreamBytes]

/-- The keygen output is FIPS 205's `slh_keygen_internal` for SLH-DSA-SHAKE-128f. -/
theorem kg_eq_spec (a b c : List (BitVec 8)) :
    (kgSK a b c, kgPK a c) = Spec.slhKeygenInternal Spec.shake_128f a b c :=
  Harness.Shake.Kg16.kg16_eq_spec Spec.shake_128f rfl rfl rfl a b c (by decide) (by decide)
    (by decide)

/-- What the harness prints for a SHAKE-128f keygen request, against the FIPS 205 reference:
stdout is exactly `SK ‖ PK` of `Spec.slhKeygenInternal Spec.shake_128f SK.seed SK.prf PK.seed`. -/
abbrev KeygenSpecPost (inputs : ProcessInputs) (out : ProcessOutcome) : Prop :=
  ∀ a b c : List (BitVec 8), a.length = 16 → b.length = 16 → c.length = 16 →
    inputs.stdin = [0#8, 7#8] ++ a ++ b ++ c →
    out.stdout = (Spec.slhKeygenInternal Spec.shake_128f a b c).1 ++
      (Spec.slhKeygenInternal Spec.shake_128f a b c).2

/-- **Whole-ELF keygen correctness against FIPS 205**: for every valid process whose stdin is a
SHAKE-128f keygen request, the harness exits with code 0, no signal, and stdout exactly the
`SK ‖ PK` that `Spec.slhKeygenInternal Spec.shake_128f` returns. -/
theorem keygen_correct_spec : ElfCorrect Harness.elfBytes KeygenPre KeygenSpecPost :=
  ElfRunsTo.mono keygen_correct (fun _ h => h)
    (fun _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, fun a b c ha hb hc hs => by
      rw [h3 a b c ha hb hc hs, ← kg_eq_spec]⟩)
    (fun _ _ _ h => h)

end Harness.Main
