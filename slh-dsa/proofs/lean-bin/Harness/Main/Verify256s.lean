/-
Whole-ELF verify correctness for SLH-DSA-SHAKE-256s: from the ELF entry, for stdin
`[2, 10] ++ pk ++ sig ++ [|ctx|] ++ ctx ++ msg`, the harness exits with code 0 and prints the
one byte FIPS 205's `slh_verify` returns for SHAKE-256s.
-/
import Harness.Main.Verify128f
import Harness.Main.VerifyStepsAll
open Arm64 Arm64.Process ProofLib ProofLib.ProgramReflection ProofLib.StdStartup KeccakBin KeccakBin.Round
  Harness.Sponge.Finish Harness.Adrs Harness.MemOps Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Main

arm64_proof_prelude

theorem prmR_256s_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) {Q : SepProp} (hQ : s0.mem ⊨ Q) :
    s0.mem ⊨ Harness.Shake.Vfy16.PrmR 0x2006e0#64 32 _root_.Spec.shake_256s.m _root_.Spec.shake_256s.h
      _root_.Spec.shake_256s.d _root_.Spec.shake_256s.hp _root_.Spec.shake_256s.a _root_.Spec.shake_256s.k ∗ Q :=
  prmR_intro hload _ _ _ _ _ _ _ _ (by decide) (by decide) (by rfl_kernel) (by rfl_kernel)
    (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) hQ

/-- The stack scratch below the initial `sp` (`S`) for the SHAKE-256s verify path (a 2256-byte
verifier frame). -/
theorem vstack_split_256s (S : BitVec 64) :
    memRegion (S - 2464#64) 2464 =
      stackFrameAt (S - 0xd0#64) 2256 ∗ memRegion (S - 0xd0#64) 1 ∗ memRegion (S - 0xcf#64) 191 ∗
      memRegion (S - 0x10#64) 8 ∗ memRegion (S - 0x8#64) 8 := by
  rw [stackFrameAt_eq_memRegion (S - 0xd0#64) 2256 (by decide),
    show S - 0xd0#64 - BitVec.ofNat 64 2256 = S - 2464#64 by bv_omega]
  rw [memRegion_split' (b := S - 2464#64) (N := 2464) (n := 2256) (k := 208) (b' := S - 0xd0#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xd0#64) (N := 208) (n := 1) (k := 207) (b' := S - 0xcf#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xcf#64) (N := 207) (n := 191) (k := 16) (b' := S - 0x10#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0x10#64) (N := 16) (n := 8) (k := 8) (b' := S - 0x8#64) rfl (by bv_omega) (by decide)]

theorem vframe_split_256s (T : BitVec 64) :
    stackFrameAt T 2256 = memRegion (T - 2256#64) 2240 ∗ memRegion (T - 0x10#64) 8 ∗ memRegion (T - 0x8#64) 8 := by
  rw [stackFrameAt_eq_memRegion T 2256 (by decide), show T - BitVec.ofNat 64 2256 = T - 2256#64 from rfl]
  rw [memRegion_split' (b := T - 2256#64) (N := 2256) (n := 2240) (k := 16) (b' := T - 0x10#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := T - 0x10#64) (N := 16) (n := 8) (k := 8) (b' := T - 0x8#64) rfl (by bv_omega) (by decide)]

/-- The verify request bytes in the input buffer (SHAKE-256s sizes). -/
theorem vinp_split_256s (S : BitVec 8) (pk sig ctx msg : List (BitVec 8)) (hpk : pk.length = 64)
    (hsig : sig.length = 29792) :
    (0x1244640#64 ↦ₛ vIn S pk sig ctx msg) =
      (0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ S) ∗ (0x1244642#64 ↦ₛ pk) ∗ (0x1244682#64 ↦ₛ sig) ∗
      (0x124bae2#64 ↦₈ BitVec.ofNat 8 ctx.length) ∗ (0x124bae3#64 ↦ₛ ctx) ∗
      ((0x124bae3#64 + BitVec.ofNat 64 ctx.length) ↦ₛ msg) := by
  simp only [vIn, List.append_assoc, List.cons_append, List.nil_append, pointsToBytes_cons,
    pointsToBytes_append, hpk, hsig, BitVec.reduceAdd]

theorem vpost_reorder_256s (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 m1 m2 m3 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 : SepProp) :
    (a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ a6 ∗ a7 ∗ a8 ∗ a9 ∗ a10 ∗ (m1 ∗ m2 ∗ m3)) ∗ (f1 ∗ f2 ∗ f3 ∗ f4 ∗ f5 ∗ f6 ∗ f7 ∗ f8 ∗ f9 ∗ f10) =
    m2 ∗ f7 ∗ (a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ a6 ∗ a7 ∗ a8 ∗ a9 ∗ a10 ∗ m1 ∗ m3 ∗ f1 ∗ f2 ∗ f3 ∗ f4 ∗ f5 ∗ f6 ∗ f8 ∗ f9 ∗ f10) := by
  ac_rfl

/-- The SHAKE-256s parameter structure at `0x2006e0`. -/
abbrev Prm256s : SepProp := Harness.Shake.Vfy16.PrmR 0x2006e0#64 32 _root_.Spec.shake_256s.m
  _root_.Spec.shake_256s.h _root_.Spec.shake_256s.d _root_.Spec.shake_256s.hp _root_.Spec.shake_256s.a _root_.Spec.shake_256s.k

/-- What the verify path holds at the ELF entry (sizes for SHAKE-256s). -/
abbrev VPre256s (S : BitVec 64) : SepProp :=
  ROSet 0x2001b8#64 0x3e4#32 ∗ (Prm256s ∗ (Harness.Shake.Vfy16.ForsTyp ∗
    (memRegion (S - 2464#64) 2464 ∗ (HeapAt 0 ∗ (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8)))))

set_option maxHeartbeats 16000000 in
/-- From the ELF entry (`0x212de0`) to the `exit_group(0)` `svc` at `0x214138`, for the
SHAKE-256s verify request on stdin: the verify result byte has just been written to stdout. -/
theorem main_wp_v256s (s : State) (pk sig ctx msg : List (BitVec 8)) (hpk : pk.length = 64)
    (hsig : sig.length = 29792) (hctx : ctx.length < 256)
    (hlen : 29859 + ctx.length + msg.length < 0x100000)
    (hpc : s.pc = 0x212de0#64) (hrun : s.status = .Running) (hal : s.sp.toNat % 16 = 0)
    (hlo : 2464 ≤ s.sp.toNat) (hhi : s.sp.toNat ≤ 2 ^ 48)
    (hfd : s.fs.fds 0#64 = some stdinFd) (hin : s.fs.stdin = vIn 10#8 pk sig ctx msg) :
    SepWP Harness.Text.mainProg 0x214138#64 s (VPre256s s.sp)
      (fun sf _ => sf.status = .Running ∧ sf.pc = 0x214138#64 ∧
        sf.readReg64 (.gpr 0#5) = 0#64 ∧ sf.readReg64 (.gpr 8#5) = 94#64 ∧
        sf.trace = s.trace ++ TraceEvent.ofBytes .stdout
          [vByte (_root_.Spec.slhVerify _root_.Spec.shake_256s msg sig ctx pk)]) := by
  have halS : s.spAligned = true := by
    have h := aligned_of s.sp 0#64 hal rfl
    rwa [BitVec.sub_zero] at h
  simp only [VPre256s, ROSet]
  rw [vstack_split_256s s.sp]
  generalize hPr : Prm256s = Pr
  generalize hFT : Harness.Shake.Vfy16.ForsTyp = FT
  generalize hK : (Harness.Adrs.Tables ∗ Harness.Shake.Thash16.Tables2 ∗ Harness.Shake.Xmss16.TreeTyp ∗
    Harness.Sponge.Finish.rc ∗ Pr ∗ FT ∗ HeapAt 0 ∗ stackFrameAt (s.sp - 0xd0#64) 2256 ∗
    memRegion (s.sp - 0xd0#64) 1 ∗ memRegion (s.sp - 0xcf#64) 191 ∗ memRegion (s.sp - 0x8#64) 8) = K
  refine sepWP_of_pre_eq (P' := memRegion (s.sp - 0x10#64) 8 ∗
      ((0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗ (0x2001b8#64 ↦₃₂ᵣ 0x3e4#32) ∗ K))
    (by rw [← hK]; ac_rfl) ?_
  refine start_wp s _ _ _ hpc hrun halS ?_
  intro s1 hpc1 hrun1 hsp1 h0 h1 h2 h8 h9 h10 h11 hfs1 htr1
  refine sepWP_of_pre_eq (P' := (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗
      (((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ (0x2001b8#64 ↦₃₂ᵣ 0x3e4#32) ∗ K))
    (by ac_rfl) ?_
  have hinlen : (vIn 10#8 pk sig ctx msg).length = 29859 + ctx.length + msg.length := by
    simp [vIn, hpk, hsig]; omega
  refine read_wp s1 (vIn 10#8 pk sig ctx msg) _ (by rw [hinlen]; omega) (by rw [hinlen]; omega)
    List.length_replicate _ _ _ hpc1 hrun1 h0 h1 h2 h8 h9 h10 h11 (by rw [hfs1]; exact hfd)
    (by rw [hfs1]; exact hin) ?_
  intro s2 hpc2 hrun2 hsp2 h9' htr2
  rw [vinp_split_256s 10#8 pk sig ctx msg hpk hsig]
  generalize hD : ((0x1244640#64 + BitVec.ofNat 64 (vIn 10#8 pk sig ctx msg).length) ↦ₛ
    List.drop (vIn 10#8 pk sig ctx msg).length (List.replicate 0x100000 0#8)) = D
  generalize hR : ((0x1244642#64 ↦ₛ pk) ∗ (0x1244682#64 ↦ₛ sig) ∗ (0x124bae3#64 ↦ₛ ctx) ∗
    ((0x124bae3#64 + BitVec.ofNat 64 ctx.length) ↦ₛ msg)) = Rq
  refine sepWP_of_pre_eq (P' := (0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 10#8) ∗
      (0x2001b8#64 ↦₃₂ᵣ 0x3e4#32) ∗ (0x124bae2#64 ↦₈ BitVec.ofNat 8 ctx.length) ∗
      (Rq ∗ D ∗ ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ K))
    (by rw [← hR]; ac_rfl) ?_
  have hcl : (BitVec.ofNat 8 ctx.length).toNat = ctx.length := by
    rw [BitVec.toNat_ofNat]; omega
  have hLn : (BitVec.ofNat 64 (vIn 10#8 pk sig ctx msg).length).toNat = 29859 + ctx.length + msg.length := by
    rw [BitVec.toNat_ofNat, hinlen]; omega
  refine vdisp10_wp s2 (BitVec.ofNat 8 ctx.length) _ _ _ _ hpc2 hrun2 h9' (by rw [hcl, hLn]; omega)
    (by rw [hLn]; omega) ?_
  intro s3 hpc3 hrun3 hsp3 hx0 hx1 hx2 hx3 hx4 hx5 hx30 htr3 _
  rw [ze_ofNat8 _ hctx] at hx1 hx2 hx5
  have hx2' : s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length := by
    rw [hx2]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, BitVec.toNat_sub, hLn]
    simp only [BitVec.toNat_ofNat]; omega
  have hS3 : s3.sp = s.sp - 0xd0#64 := by rw [hsp3, hsp2, hsp1]
  have hal3 : s3.spAligned = true := by
    simp only [State.spAligned, hS3]; exact aligned_of _ _ hal rfl
  subst hK hR hPr hFT
  generalize hF : ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 10#8) ∗
      (0x2001b8#64 ↦₃₂ᵣ 0x3e4#32) ∗ (0x124bae2#64 ↦₈ BitVec.ofNat 8 ctx.length) ∗ D ∗
      ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ memRegion (s.sp - 0xd0#64) 1 ∗
      memRegion (s.sp - 0xcf#64) 191 ∗ memRegion (s.sp - 0x8#64) 8 ∗ Harness.Shake.Thash16.Tables2) = F
  refine sepWP_of_pre_eq (P' := Prm256s ∗ ((0x124bae3#64 + BitVec.ofNat 64 ctx.length) ↦ₛ msg) ∗
      (0x124bae3#64 ↦ₛ ctx) ∗ (0x1244642#64 ↦ₛ pk) ∗ (0x1244682#64 ↦ₛ sig) ∗
      Harness.Adrs.Tables ∗ Harness.Shake.Xmss16.TreeTyp ∗
      Harness.Shake.Vfy16.ForsTyp ∗ Harness.Sponge.Finish.rc ∗ HeapAt 0 ∗ stackFrameAt s3.sp 2256 ∗ F)
    (by rw [hS3, ← hF]; ac_rfl) ?_
  refine call_textProg_frame vfy32R_full
    (x := (_root_.Spec.shake_256s, 0x2006e0#64, 0x124bae3#64 + BitVec.ofNat 64 ctx.length, 0x124bae3#64,
      msg, ctx, sig, pk, 0)) (F := F) hpc3 hrun3 hal3 hx30 ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Harness.Shake.Vfy32.vfy32SpecR]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    refine ⟨⟨hx0, hx1, hx2', by rw [hx3, hsig], hx4, hx5, rfl, rfl,
      Harness.Shake.Vfy32.shake_256s_valid, hpk, hctx, by omega, by rw [hsig]; decide, ?_⟩,
      by simpa only [sepConj_assoc] using hm⟩
    simp only [Harness.Shake.wcBudget]
    show 0 + (64 + 3 * ctx.length + msg.length) + 47 + 24 * 22 + 48 + 1800 * 8 ≤ 0x1000000
    omega
  · intro R' sf _ h
    simp only [Harness.Shake.Vfy32.vfy32SpecR, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Harness.Shake.Vfy32.vfy32SpecR, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' sf _ h
    simp only [Harness.Shake.Vfy32.vfy32SpecR, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpcf hrunf hspf _ htrf
    simp only [Harness.Shake.Vfy32.vfy32SpecR]
    rw [sepConj_assoc]
    refine SepWP.pure_elim fun hr => ?_
    rw [hS3, vframe_split_256s, ← hF, vpost_reorder_256s]
    have hspf' : sf.sp = s.sp - 0xd0#64 := by rw [hspf, hS3]
    have half : sf.spAligned = true := by
      simp only [State.spAligned, hspf']; exact aligned_of _ _ hal rfl
    have hva : sf.sp.toNat + 1 ≤ Arm64.USER_VA_LIMIT := by
      rw [hspf']; unfold Arm64.USER_VA_LIMIT; bv_omega
    rw [← hspf']
    refine vout10_wp sf _ hva _ _ hpcf hrunf half hr ?_
    intro s4 hpc4 hrun4 _ htr4 hx04 hx84
    refine SepWP.done hpc4 hrun4 ⟨hrun4, hpc4, hx04, hx84, ?_⟩
    rw [htr4, htrf, htr3, htr2, htr1, vByte_eq]

set_option maxRecDepth 100000 in
/-- The SHAKE-256s verify path's memory at the ELF entry. -/
theorem init_v256s {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (hinfo : InitialStackInfo harnessElf inputs s0) :
    s0.mem ⊨ VPre256s s0.sp :=
  roSet_intro hload 0x2001b8#64 0x3e4#32 (by decide) (by decide) (by rfl_kernel)
    (prmR_256s_intro hload
      (ro64_intro hload 0x2001c0#64 0x300000000#64 (by decide) (by decide)
        Harness.Shake.Vfy16.forsTyp_eq_elf (bss_stack_intro hload hinfo 2464 (by decide))))

/-- Inputs the SHAKE-256s verify proof covers: a valid process whose stdin is a verify request
`[2, 10] ++ pk ++ sig ++ [|ctx|] ++ ctx ++ msg` (64-byte key, 29792-byte signature, a context
under 256 bytes) that fits the harness's 1 MiB input buffer. -/
abbrev VerifyPre256s (inputs : ProcessInputs) : Prop :=
  inputs.Valid ∧ ∃ pk sig ctx msg : List (BitVec 8), pk.length = 64 ∧ sig.length = 29792 ∧
    ctx.length < 256 ∧ 29859 + ctx.length + msg.length < 0x100000 ∧
    inputs.stdin = vIn 10#8 pk sig ctx msg

/-- What the harness prints for that request: one byte, `1` exactly when FIPS 205's `slh_verify`
for SLH-DSA-SHAKE-256s accepts, else `0`. -/
abbrev VerifySpecPost256s (inputs : ProcessInputs) (out : ProcessOutcome) : Prop :=
  ∀ pk sig ctx msg : List (BitVec 8), pk.length = 64 → sig.length = 29792 → ctx.length < 256 →
    inputs.stdin = vIn 10#8 pk sig ctx msg →
    out.stdout = [vByte (_root_.Spec.slhVerify _root_.Spec.shake_256s msg sig ctx pk)]

set_option maxHeartbeats 4000000 in
/-- **Whole-ELF verify correctness against FIPS 205 (SHAKE-256s)**: run from the ELF entry under
`Program.pureMem`, for every valid process whose stdin is a SHAKE-256s verify request, the
harness exits with code 0, no signal, and stdout exactly the one byte `slh_verify` returns. -/
theorem verify_correct_spec_256s : ElfCorrect Harness.elfBytes VerifyPre256s VerifySpecPost256s := by
  refine ElfCorrect.intro harness_parse ?_
  rintro inputs - ⟨hvalid, pk, sig, ctx, msg, hpk, hsig, hctx, hlen, hstdin⟩
  obtain ⟨s0, hload, hinfo⟩ :=
    loadState_ok_initialStackInfo harnessElf harnessElf_wf hvalid (by unfold STACK_BASE_MIN; decide)
  have hm := init_v256s hload hinfo
  have hal : s0.sp.toNat % 16 = 0 := by rw [hinfo.s0_sp]; exact hinfo.sp0_align16
  have hlo : 2464 ≤ s0.sp.toNat := by
    have h1 := hinfo.stackBase_floor
    have h2 := hinfo.sp0_headroom.2
    rw [hinfo.s0_sp]; unfold STACK_BASE_MIN at h1; omega
  have hhi : s0.sp.toNat ≤ 2 ^ 48 := by
    obtain ⟨_, _, h3, h4, h5, h6, _, _, h9⟩ := hinfo.addrs_nat
    have h10 := hinfo.stackTop_align.2.2
    rw [hinfo.s0_sp]; unfold TASK_SIZE at h10; omega
  have hwp := main_wp_v256s s0 pk sig ctx msg hpk hsig hctx hlen (by rw [hinfo.s0_pc]; rfl)
    hinfo.s0_status hal hlo hhi (by rw [hinfo.s0_fs]; exact stdinFd_init inputs)
    (by rw [hinfo.s0_fs]; exact hstdin)
  refine ElfImageCorrect.of_noHooks_exits_with (Program.NoHooks.of_eq_none rfl rfl) hload
    (codeLoaded hload) ?_
  refine exits_with_of_reaches_pc (SepWP.to_reaches_pc hwp (R := emp) (by rw [sepConj_emp]; exact hm))
    (fun sm hpcm hrunm hmid => ?_)
  obtain ⟨_, _, _, _, hx0, hx8, htr⟩ := hmid
  refine exits_with_step hrunm
    (by rw [hpcm]; exact Program.fetch_of_hasCode_decodeAt 6 vout_hasCode (by rfl) (by rfl)) ?_
  rw [show BitVec.extractLsb' 5 16 3556769793#32 = 0#16 from by decide, Program.evalInst_svc0,
    show Harness.Text.mainProg.svc = Syscall.standard from rfl,
    evalSvc_standard, ← show execSyscall = Syscall.standard from rfl,
    execSyscall_exit_group sm (by simpa using hx8)]
  refine exits_with_refl (by simp [hx0]) ?_
  intro pk' sig' ctx' msg' hpk' hsig' hctx' hstdin'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := vIn_inj (by rw [hpk, hpk']) (by rw [hsig, hsig']) hctx hctx'
    (hstdin ▸ hstdin')
  simp only [ProcessOutcome.ofState]
  rw [show (sm.setStatus (.Exited (sm.readReg64 .x0))).trace = sm.trace from rfl, htr,
    hinfo.s0_trace, stdout_ofBytes1]
  all_goals simp [ProcessOutcome.traceStreamBytes]

#print axioms verify_correct_spec_256s

end Harness.Main
