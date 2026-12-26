/-
Whole-ELF verify correctness for SLH-DSA-SHAKE-128s: from the ELF entry, for stdin
`[2, 6] ++ pk ++ sig ++ [|ctx|] ++ ctx ++ msg`, the harness exits with code 0 and prints the
one byte FIPS 205's `slh_verify` returns for SHAKE-128s.
-/
import Harness.Main.Verify128f
import Harness.Main.VerifyStepsAll
open Arm64 Arm64.Process ProofLib ProofLib.ProgramReflection ProofLib.StdStartup KeccakBin KeccakBin.Round
  Harness.Sponge.Finish Harness.Adrs Harness.MemOps Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Main

arm64_proof_prelude

theorem prmR_128s_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) {Q : SepProp} (hQ : s0.mem ⊨ Q) :
    s0.mem ⊨ Harness.Shake.Vfy16.PrmR 0x200640#64 16 _root_.Spec.shake_128s.m _root_.Spec.shake_128s.h
      _root_.Spec.shake_128s.d _root_.Spec.shake_128s.hp _root_.Spec.shake_128s.a _root_.Spec.shake_128s.k ∗ Q :=
  prmR_intro hload _ _ _ _ _ _ _ _ (by decide) (by decide) (by rfl_kernel) (by rfl_kernel)
    (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) hQ

/-- The stack scratch below the initial `sp` (`S`) for the SHAKE-128s verify path (a 2240-byte
verifier frame). -/
theorem vstack_split_128s (S : BitVec 64) :
    memRegion (S - 2448#64) 2448 =
      stackFrameAt (S - 0xd0#64) 2240 ∗ memRegion (S - 0xd0#64) 1 ∗ memRegion (S - 0xcf#64) 191 ∗
      memRegion (S - 0x10#64) 8 ∗ memRegion (S - 0x8#64) 8 := by
  rw [stackFrameAt_eq_memRegion (S - 0xd0#64) 2240 (by decide),
    show S - 0xd0#64 - BitVec.ofNat 64 2240 = S - 2448#64 by bv_omega]
  rw [memRegion_split' (b := S - 2448#64) (N := 2448) (n := 2240) (k := 208) (b' := S - 0xd0#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xd0#64) (N := 208) (n := 1) (k := 207) (b' := S - 0xcf#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xcf#64) (N := 207) (n := 191) (k := 16) (b' := S - 0x10#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0x10#64) (N := 16) (n := 8) (k := 8) (b' := S - 0x8#64) rfl (by bv_omega) (by decide)]

theorem vframe_split_128s (T : BitVec 64) :
    stackFrameAt T 2240 = memRegion (T - 2240#64) 2224 ∗ memRegion (T - 0x10#64) 8 ∗ memRegion (T - 0x8#64) 8 := by
  rw [stackFrameAt_eq_memRegion T 2240 (by decide), show T - BitVec.ofNat 64 2240 = T - 2240#64 from rfl]
  rw [memRegion_split' (b := T - 2240#64) (N := 2240) (n := 2224) (k := 16) (b' := T - 0x10#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := T - 0x10#64) (N := 16) (n := 8) (k := 8) (b' := T - 0x8#64) rfl (by bv_omega) (by decide)]

/-- The verify request bytes in the input buffer (SHAKE-128s sizes). -/
theorem vinp_split_128s (S : BitVec 8) (pk sig ctx msg : List (BitVec 8)) (hpk : pk.length = 32)
    (hsig : sig.length = 7856) :
    (0x1244640#64 ↦ₛ vIn S pk sig ctx msg) =
      (0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ S) ∗ (0x1244642#64 ↦ₛ pk) ∗ (0x1244662#64 ↦ₛ sig) ∗
      (0x1246512#64 ↦₈ BitVec.ofNat 8 ctx.length) ∗ (0x1246513#64 ↦ₛ ctx) ∗
      ((0x1246513#64 + BitVec.ofNat 64 ctx.length) ↦ₛ msg) := by
  simp only [vIn, List.append_assoc, List.cons_append, List.nil_append, pointsToBytes_cons,
    pointsToBytes_append, hpk, hsig, BitVec.reduceAdd]

theorem vpost_reorder_128s (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 m1 m2 m3 f1 f2 f3 f4 f5 f6 f7 f8 f9 : SepProp) :
    (a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ a6 ∗ a7 ∗ a8 ∗ a9 ∗ a10 ∗ a11 ∗ (m1 ∗ m2 ∗ m3)) ∗ (f1 ∗ f2 ∗ f3 ∗ f4 ∗ f5 ∗ f6 ∗ f7 ∗ f8 ∗ f9) =
    m2 ∗ f7 ∗ (a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ a6 ∗ a7 ∗ a8 ∗ a9 ∗ a10 ∗ a11 ∗ m1 ∗ m3 ∗ f1 ∗ f2 ∗ f3 ∗ f4 ∗ f5 ∗ f6 ∗ f8 ∗ f9) := by
  ac_rfl

/-- The SHAKE-128s parameter structure at `0x200640`. -/
abbrev Prm128s : SepProp := Harness.Shake.Vfy16.PrmR 0x200640#64 16 _root_.Spec.shake_128s.m
  _root_.Spec.shake_128s.h _root_.Spec.shake_128s.d _root_.Spec.shake_128s.hp _root_.Spec.shake_128s.a _root_.Spec.shake_128s.k

/-- What the verify path holds at the ELF entry (sizes for SHAKE-128s). -/
abbrev VPre128s (S : BitVec 64) : SepProp :=
  ROSet 0x2001a8#64 0x384#32 ∗ (Prm128s ∗ (Harness.Shake.Vfy16.ForsTyp ∗
    (memRegion (S - 2448#64) 2448 ∗ (HeapAt 0 ∗ (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8)))))

set_option maxHeartbeats 16000000 in
/-- From the ELF entry (`0x212de0`) to the `exit_group(0)` `svc` at `0x214138`, for the
SHAKE-128s verify request on stdin: the verify result byte has just been written to stdout. -/
theorem main_wp_v128s (s : State) (pk sig ctx msg : List (BitVec 8)) (hpk : pk.length = 32)
    (hsig : sig.length = 7856) (hctx : ctx.length < 256)
    (hlen : 7891 + ctx.length + msg.length < 0x100000)
    (hpc : s.pc = 0x212de0#64) (hrun : s.status = .Running) (hal : s.sp.toNat % 16 = 0)
    (hlo : 2448 ≤ s.sp.toNat) (hhi : s.sp.toNat ≤ 2 ^ 48)
    (hfd : s.fs.fds 0#64 = some stdinFd) (hin : s.fs.stdin = vIn 6#8 pk sig ctx msg) :
    SepWP Harness.Text.mainProg 0x214138#64 s (VPre128s s.sp)
      (fun sf _ => sf.status = .Running ∧ sf.pc = 0x214138#64 ∧
        sf.readReg64 (.gpr 0#5) = 0#64 ∧ sf.readReg64 (.gpr 8#5) = 94#64 ∧
        sf.trace = s.trace ++ TraceEvent.ofBytes .stdout
          [vByte (_root_.Spec.slhVerify _root_.Spec.shake_128s msg sig ctx pk)]) := by
  have halS : s.spAligned = true := by
    have h := aligned_of s.sp 0#64 hal rfl
    rwa [BitVec.sub_zero] at h
  simp only [VPre128s, ROSet]
  rw [vstack_split_128s s.sp]
  generalize hPr : Prm128s = Pr
  generalize hFT : Harness.Shake.Vfy16.ForsTyp = FT
  generalize hK : (Harness.Adrs.Tables ∗ Harness.Shake.Thash16.Tables2 ∗ Harness.Shake.Xmss16.TreeTyp ∗
    Harness.Sponge.Finish.rc ∗ Pr ∗ FT ∗ HeapAt 0 ∗ stackFrameAt (s.sp - 0xd0#64) 2240 ∗
    memRegion (s.sp - 0xd0#64) 1 ∗ memRegion (s.sp - 0xcf#64) 191 ∗ memRegion (s.sp - 0x8#64) 8) = K
  refine sepWP_of_pre_eq (P' := memRegion (s.sp - 0x10#64) 8 ∗
      ((0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗ (0x2001a8#64 ↦₃₂ᵣ 0x384#32) ∗ K))
    (by rw [← hK]; ac_rfl) ?_
  refine start_wp s _ _ _ hpc hrun halS ?_
  intro s1 hpc1 hrun1 hsp1 h0 h1 h2 h8 h9 h10 h11 hfs1 htr1
  refine sepWP_of_pre_eq (P' := (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗
      (((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ (0x2001a8#64 ↦₃₂ᵣ 0x384#32) ∗ K))
    (by ac_rfl) ?_
  have hinlen : (vIn 6#8 pk sig ctx msg).length = 7891 + ctx.length + msg.length := by
    simp [vIn, hpk, hsig]; omega
  refine read_wp s1 (vIn 6#8 pk sig ctx msg) _ (by rw [hinlen]; omega) (by rw [hinlen]; omega)
    List.length_replicate _ _ _ hpc1 hrun1 h0 h1 h2 h8 h9 h10 h11 (by rw [hfs1]; exact hfd)
    (by rw [hfs1]; exact hin) ?_
  intro s2 hpc2 hrun2 hsp2 h9' htr2
  rw [vinp_split_128s 6#8 pk sig ctx msg hpk hsig]
  generalize hD : ((0x1244640#64 + BitVec.ofNat 64 (vIn 6#8 pk sig ctx msg).length) ↦ₛ
    List.drop (vIn 6#8 pk sig ctx msg).length (List.replicate 0x100000 0#8)) = D
  generalize hR : ((0x1244642#64 ↦ₛ pk) ∗ (0x1244662#64 ↦ₛ sig) ∗ (0x1246513#64 ↦ₛ ctx) ∗
    ((0x1246513#64 + BitVec.ofNat 64 ctx.length) ↦ₛ msg)) = Rq
  refine sepWP_of_pre_eq (P' := (0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 6#8) ∗
      (0x2001a8#64 ↦₃₂ᵣ 0x384#32) ∗ (0x1246512#64 ↦₈ BitVec.ofNat 8 ctx.length) ∗
      (Rq ∗ D ∗ ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ K))
    (by rw [← hR]; ac_rfl) ?_
  have hcl : (BitVec.ofNat 8 ctx.length).toNat = ctx.length := by
    rw [BitVec.toNat_ofNat]; omega
  have hLn : (BitVec.ofNat 64 (vIn 6#8 pk sig ctx msg).length).toNat = 7891 + ctx.length + msg.length := by
    rw [BitVec.toNat_ofNat, hinlen]; omega
  refine vdisp6_wp s2 (BitVec.ofNat 8 ctx.length) _ _ _ _ hpc2 hrun2 h9' (by rw [hcl, hLn]; omega)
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
  generalize hF : ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 6#8) ∗
      (0x2001a8#64 ↦₃₂ᵣ 0x384#32) ∗ (0x1246512#64 ↦₈ BitVec.ofNat 8 ctx.length) ∗ D ∗
      ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ memRegion (s.sp - 0xd0#64) 1 ∗
      memRegion (s.sp - 0xcf#64) 191 ∗ memRegion (s.sp - 0x8#64) 8) = F
  refine sepWP_of_pre_eq (P' := Prm128s ∗ ((0x1246513#64 + BitVec.ofNat 64 ctx.length) ↦ₛ msg) ∗
      (0x1246513#64 ↦ₛ ctx) ∗ (0x1244642#64 ↦ₛ pk) ∗ (0x1244662#64 ↦ₛ sig) ∗
      Harness.Adrs.Tables ∗ Harness.Shake.Thash16.Tables2 ∗ Harness.Shake.Xmss16.TreeTyp ∗
      Harness.Shake.Vfy16.ForsTyp ∗ Harness.Sponge.Finish.rc ∗ HeapAt 0 ∗ stackFrameAt s3.sp 2240 ∗ F)
    (by rw [hS3, ← hF]; ac_rfl) ?_
  refine call_textProg_frame vfy16R_full
    (x := (_root_.Spec.shake_128s, 0x200640#64, 0x1246513#64 + BitVec.ofNat 64 ctx.length, 0x1246513#64,
      msg, ctx, sig, pk, 0)) (F := F) hpc3 hrun3 hal3 hx30 ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Harness.Shake.Vfy16.vfy16SpecR]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    refine ⟨⟨hx0, hx1, hx2', by rw [hx3, hsig], hx4, hx5, rfl, rfl,
      Harness.Shake.Vfy16.shake_128s_valid, hpk, hctx, by omega, by rw [hsig]; decide, ?_⟩,
      by simpa only [sepConj_assoc] using hm⟩
    simp only [Harness.Shake.wcBudget]
    show 0 + (64 + 3 * ctx.length + msg.length) + 30 + 24 * 14 + 48 + 1200 * 7 ≤ 0x1000000
    omega
  · intro R' sf _ h
    simp only [Harness.Shake.Vfy16.vfy16SpecR, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [Harness.Shake.Vfy16.vfy16SpecR, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' sf _ h
    simp only [Harness.Shake.Vfy16.vfy16SpecR, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpcf hrunf hspf _ htrf
    simp only [Harness.Shake.Vfy16.vfy16SpecR]
    rw [sepConj_assoc]
    refine SepWP.pure_elim fun hr => ?_
    rw [hS3, vframe_split_128s, ← hF, vpost_reorder_128s]
    have hspf' : sf.sp = s.sp - 0xd0#64 := by rw [hspf, hS3]
    have half : sf.spAligned = true := by
      simp only [State.spAligned, hspf']; exact aligned_of _ _ hal rfl
    have hva : sf.sp.toNat + 1 ≤ Arm64.USER_VA_LIMIT := by
      rw [hspf']; unfold Arm64.USER_VA_LIMIT; bv_omega
    rw [← hspf']
    refine vout6_wp sf _ hva _ _ hpcf hrunf half hr ?_
    intro s4 hpc4 hrun4 _ htr4 hx04 hx84
    refine SepWP.done hpc4 hrun4 ⟨hrun4, hpc4, hx04, hx84, ?_⟩
    rw [htr4, htrf, htr3, htr2, htr1, vByte_eq]

set_option maxRecDepth 100000 in
/-- The SHAKE-128s verify path's memory at the ELF entry. -/
theorem init_v128s {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (hinfo : InitialStackInfo harnessElf inputs s0) :
    s0.mem ⊨ VPre128s s0.sp :=
  roSet_intro hload 0x2001a8#64 0x384#32 (by decide) (by decide) (by rfl_kernel)
    (prmR_128s_intro hload
      (ro64_intro hload 0x2001c0#64 0x300000000#64 (by decide) (by decide)
        Harness.Shake.Vfy16.forsTyp_eq_elf (bss_stack_intro hload hinfo 2448 (by decide))))

/-- Inputs the SHAKE-128s verify proof covers: a valid process whose stdin is a verify request
`[2, 6] ++ pk ++ sig ++ [|ctx|] ++ ctx ++ msg` (32-byte key, 7856-byte signature, a context
under 256 bytes) that fits the harness's 1 MiB input buffer. -/
abbrev VerifyPre128s (inputs : ProcessInputs) : Prop :=
  inputs.Valid ∧ ∃ pk sig ctx msg : List (BitVec 8), pk.length = 32 ∧ sig.length = 7856 ∧
    ctx.length < 256 ∧ 7891 + ctx.length + msg.length < 0x100000 ∧
    inputs.stdin = vIn 6#8 pk sig ctx msg

/-- What the harness prints for that request: one byte, `1` exactly when FIPS 205's `slh_verify`
for SLH-DSA-SHAKE-128s accepts, else `0`. -/
abbrev VerifySpecPost128s (inputs : ProcessInputs) (out : ProcessOutcome) : Prop :=
  ∀ pk sig ctx msg : List (BitVec 8), pk.length = 32 → sig.length = 7856 → ctx.length < 256 →
    inputs.stdin = vIn 6#8 pk sig ctx msg →
    out.stdout = [vByte (_root_.Spec.slhVerify _root_.Spec.shake_128s msg sig ctx pk)]

set_option maxHeartbeats 4000000 in
/-- **Whole-ELF verify correctness against FIPS 205 (SHAKE-128s)**: run from the ELF entry under
`Program.pureMem`, for every valid process whose stdin is a SHAKE-128s verify request, the
harness exits with code 0, no signal, and stdout exactly the one byte `slh_verify` returns. -/
theorem verify_correct_spec_128s : ElfCorrect Harness.elfBytes VerifyPre128s VerifySpecPost128s := by
  refine ElfCorrect.intro harness_parse ?_
  rintro inputs - ⟨hvalid, pk, sig, ctx, msg, hpk, hsig, hctx, hlen, hstdin⟩
  obtain ⟨s0, hload, hinfo⟩ :=
    loadState_ok_initialStackInfo harnessElf harnessElf_wf hvalid (by unfold STACK_BASE_MIN; decide)
  have hm := init_v128s hload hinfo
  have hal : s0.sp.toNat % 16 = 0 := by rw [hinfo.s0_sp]; exact hinfo.sp0_align16
  have hlo : 2448 ≤ s0.sp.toNat := by
    have h1 := hinfo.stackBase_floor
    have h2 := hinfo.sp0_headroom.2
    rw [hinfo.s0_sp]; unfold STACK_BASE_MIN at h1; omega
  have hhi : s0.sp.toNat ≤ 2 ^ 48 := by
    obtain ⟨_, _, h3, h4, h5, h6, _, _, h9⟩ := hinfo.addrs_nat
    have h10 := hinfo.stackTop_align.2.2
    rw [hinfo.s0_sp]; unfold TASK_SIZE at h10; omega
  have hwp := main_wp_v128s s0 pk sig ctx msg hpk hsig hctx hlen (by rw [hinfo.s0_pc]; rfl)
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

#print axioms verify_correct_spec_128s

end Harness.Main
