/-
Whole-ELF verify correctness for SLH-DSA-SHAKE-128f: from the ELF entry, for stdin
`[2, 7] ++ pk ++ sig ++ [|ctx|] ++ ctx ++ msg`, the harness exits with code 0 and prints the one
byte FIPS 205's `slh_verify` returns for SHAKE-128f.
-/
import Harness.Main.InitAll
import Harness.Main.VerifySteps
import Harness.Main.VfyFull
open Arm64 Arm64.Process ProofLib ProofLib.ProgramReflection ProofLib.StdStartup KeccakBin KeccakBin.Round
  Harness.Sponge.Finish Harness.Adrs Harness.MemOps Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Main

arm64_proof_prelude

/-- The verify request on stdin: op 2, the parameter set byte, `pk`, `sig`, the context length
byte, the context, then the message. -/
abbrev vIn (S : BitVec 8) (pk sig ctx msg : List (BitVec 8)) : List (BitVec 8) :=
  [2#8, S] ++ pk ++ sig ++ [BitVec.ofNat 8 ctx.length] ++ ctx ++ msg

/-- The byte the harness prints for a verify result. -/
abbrev vByte (b : Bool) : BitVec 8 := if b then 1#8 else 0#8

theorem vByte_eq (b : Bool) : BitVec.zeroExtend 8 (if b = true then 1#64 else 0#64) = vByte b := by
  cases b <;> rfl

theorem ze_ofNat8 (n : Nat) (h : n < 256) : BitVec.zeroExtend 64 (BitVec.ofNat 8 n) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth]
  omega

/-- The BSS the verify path uses: the arena with its offset cell, then the zeroed 1 MiB input
buffer; with `K` bytes of stack scratch below the initial `sp`. -/
theorem bss_stack_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (hinfo : InitialStackInfo harnessElf inputs s0)
    (K : Nat) (hK : K ≤ 262144) :
    s0.mem ⊨ memRegion (s0.sp - BitVec.ofNat 64 K) K ∗
      (HeapAt 0 ∗ (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8)) := by
  have hst := hinfo.scratch_supportedOn (K := K) (Nat.le_trans hK (Nat.le_max_left _ _))
  simp only at hst
  rw [← hinfo.s0_sp] at hst
  have hbss := holds_bss hload 0x638 0x1100008 (by decide)
  rw [show 0x244000#64 + BitVec.ofNat 64 0x638 = 0x244638#64 from rfl] at hbss
  have h1 : (0x244638#64).toNat = 0x244638 := rfl
  have h2 : (List.replicate 0x1100008 (0#8)).length = 0x1100008 := List.length_replicate
  have hbs := SupportedOn.of_holdsBytes_rw0 (by rw [h1, h2]; decide) hbss
  rw [h1, h2] at hbs
  have hfloor := hinfo.stackBase_floor
  have hhead := hinfo.sp0_headroom.2
  rw [← hinfo.s0_sp] at hhead
  unfold STACK_BASE_MIN at hfloor
  have hsp := s0.sp.isLt
  have hsat := (SupportedOn.sepConj_interval (lo := 0) (hi := 2 ^ 64) hst hbs
    (Or.inr (by omega)) ⟨Nat.zero_le _, Nat.zero_le _⟩ ⟨Nat.le_of_lt hsp, by decide⟩).satisfies
  refine Satisfies.mono (sepConj_mono_right ?_) hsat
  rw [show (0x1100008 : Nat) = 0x1000000 + (8 + 0x100000) from rfl, List.replicate_add,
    List.replicate_add, pointsToBytes_append, pointsToBytes_append, List.length_replicate,
    List.length_replicate]
  simp only [HeapAt]
  rw [pointsTo64_eq_pointsToBytes, show unpack64 (BitVec.ofNat 64 0) = List.replicate 8 0#8 from by decide,
    show (0x244638#64 + BitVec.ofNat 64 0x1000000) = 0x1244638#64 from rfl,
    show (0x1244638#64 + BitVec.ofNat 64 8) = 0x1244640#64 from rfl,
    show (0x244638#64 + BitVec.ofNat 64 0) = 0x244638#64 from rfl, Nat.sub_zero, ← sepConj_assoc,
    sepConj_comm ((0x244638#64) ↦ₛ _)]
  exact sepConj_mono_left (sepConj_mono_right
    (pointsToBytes_entails_memRegion_of_length List.length_replicate))

set_option maxRecDepth 100000 in
/-- A read-only parameter structure `P` in the ELF's read-only segment. -/
theorem prmR_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (P : BitVec 64) (n m h d hp a k : Nat)
    (hlo : 0x200000 ≤ P.toNat) (hhi : P.toNat + 36 ≤ 0x203000)
    (h0 : (Harness.elfBytes.drop (P.toNat - 0x200000)).take 8 = unpack64 (BitVec.ofNat 64 n))
    (h1 : (Harness.elfBytes.drop ((P + 8#64).toNat - 0x200000)).take 8 = unpack64 (BitVec.ofNat 64 m))
    (h2 : (Harness.elfBytes.drop ((P + 16#64).toNat - 0x200000)).take 4 = unpack32 (BitVec.ofNat 32 h))
    (h3 : (Harness.elfBytes.drop ((P + 20#64).toNat - 0x200000)).take 4 = unpack32 (BitVec.ofNat 32 d))
    (h4 : (Harness.elfBytes.drop ((P + 24#64).toNat - 0x200000)).take 4 = unpack32 (BitVec.ofNat 32 hp))
    (h5 : (Harness.elfBytes.drop ((P + 28#64).toNat - 0x200000)).take 4 = unpack32 (BitVec.ofNat 32 a))
    (h6 : (Harness.elfBytes.drop ((P + 32#64).toNat - 0x200000)).take 4 = unpack32 (BitVec.ofNat 32 k))
    {Q : SepProp} (hQ : s0.mem ⊨ Q) : s0.mem ⊨ Harness.Shake.Vfy16.PrmR P n m h d hp a k ∗ Q := by
  simp only [Harness.Shake.Vfy16.PrmR, sepConj_assoc]
  have e : ∀ j : Nat, j ≤ 32 → (P + BitVec.ofNat 64 j).toNat = P.toNat + j := by
    intro j hj; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := P.isLt; omega
  refine ro64_intro hload _ _ hlo (by omega) h0 ?_
  refine ro64_intro hload _ _ (by rw [e 8 (by decide)]; omega) (by rw [e 8 (by decide)]; omega) h1 ?_
  refine ro32_intro hload _ _ (by rw [e 16 (by decide)]; omega) (by rw [e 16 (by decide)]; omega) h2 ?_
  refine ro32_intro hload _ _ (by rw [e 20 (by decide)]; omega) (by rw [e 20 (by decide)]; omega) h3 ?_
  refine ro32_intro hload _ _ (by rw [e 24 (by decide)]; omega) (by rw [e 24 (by decide)]; omega) h4 ?_
  refine ro32_intro hload _ _ (by rw [e 28 (by decide)]; omega) (by rw [e 28 (by decide)]; omega) h5 ?_
  refine ro32_intro hload _ _ (by rw [e 32 (by decide)]; omega) (by rw [e 32 (by decide)]; omega) h6 ?_
  exact hQ

theorem prmR_128f_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) {Q : SepProp} (hQ : s0.mem ⊨ Q) :
    s0.mem ⊨ Harness.Shake.Vfy16.PrmR 0x200618#64 16 Spec.shake_128f.m Spec.shake_128f.h
      Spec.shake_128f.d Spec.shake_128f.hp Spec.shake_128f.a Spec.shake_128f.k ∗ Q :=
  prmR_intro hload _ _ _ _ _ _ _ _ (by decide) (by decide) (by rfl_kernel) (by rfl_kernel)
    (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) (by rfl_kernel) hQ

/-- The stack scratch below the initial `sp` (`S`) for a verify path whose verifier frame is
2240 bytes. -/
theorem vstack_split (S : BitVec 64) :
    memRegion (S - 2448#64) 2448 =
      stackFrameAt (S - 0xd0#64) 2240 ∗ memRegion (S - 0xd0#64) 1 ∗ memRegion (S - 0xcf#64) 191 ∗
      memRegion (S - 0x10#64) 8 ∗ memRegion (S - 0x8#64) 8 := by
  rw [stackFrameAt_eq_memRegion (S - 0xd0#64) 2240 (by decide),
    show S - 0xd0#64 - BitVec.ofNat 64 2240 = S - 2448#64 by bv_omega]
  rw [memRegion_split' (b := S - 2448#64) (N := 2448) (n := 2240) (k := 208) (b' := S - 0xd0#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xd0#64) (N := 208) (n := 1) (k := 207) (b' := S - 0xcf#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0xcf#64) (N := 207) (n := 191) (k := 16) (b' := S - 0x10#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := S - 0x10#64) (N := 16) (n := 8) (k := 8) (b' := S - 0x8#64) rfl (by bv_omega) (by decide)]

/-- The verifier frame below `T` (2240 bytes), with the 16 bytes `write_all` uses on top. -/
theorem vframe_split (T : BitVec 64) :
    stackFrameAt T 2240 = memRegion (T - 2240#64) 2224 ∗ memRegion (T - 0x10#64) 8 ∗ memRegion (T - 0x8#64) 8 := by
  rw [stackFrameAt_eq_memRegion T 2240 (by decide), show T - BitVec.ofNat 64 2240 = T - 2240#64 from rfl]
  rw [memRegion_split' (b := T - 2240#64) (N := 2240) (n := 2224) (k := 16) (b' := T - 0x10#64) rfl (by bv_omega) (by decide),
    memRegion_split' (b := T - 0x10#64) (N := 16) (n := 8) (k := 8) (b' := T - 0x8#64) rfl (by bv_omega) (by decide)]

/-- The verify request bytes in the input buffer (SHAKE-128f sizes). -/
theorem vinp_split_128f (S : BitVec 8) (pk sig ctx msg : List (BitVec 8)) (hpk : pk.length = 32)
    (hsig : sig.length = 17088) :
    (0x1244640#64 ↦ₛ vIn S pk sig ctx msg) =
      (0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ S) ∗ (0x1244642#64 ↦ₛ pk) ∗ (0x1244662#64 ↦ₛ sig) ∗
      (0x1248922#64 ↦₈ BitVec.ofNat 8 ctx.length) ∗ (0x1248923#64 ↦ₛ ctx) ∗
      ((0x1248923#64 + BitVec.ofNat 64 ctx.length) ↦ₛ msg) := by
  simp only [vIn, List.append_assoc, List.cons_append, List.nil_append, pointsToBytes_cons,
    pointsToBytes_append, hpk, hsig, BitVec.reduceAdd]

theorem vpost_reorder (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 m1 m2 m3 f1 f2 f3 f4 f5 f6 f7 f8 f9 : SepProp) :
    (a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ a6 ∗ a7 ∗ a8 ∗ a9 ∗ a10 ∗ a11 ∗ (m1 ∗ m2 ∗ m3)) ∗
      (f1 ∗ f2 ∗ f3 ∗ f4 ∗ f5 ∗ f6 ∗ f7 ∗ f8 ∗ f9) =
    m2 ∗ f7 ∗ (a1 ∗ a2 ∗ a3 ∗ a4 ∗ a5 ∗ a6 ∗ a7 ∗ a8 ∗ a9 ∗ a10 ∗ a11 ∗ m1 ∗ m3 ∗
      f1 ∗ f2 ∗ f3 ∗ f4 ∗ f5 ∗ f6 ∗ f8 ∗ f9) := by
  ac_rfl

/-- The SHAKE-128f parameter structure at `0x200618`. -/
abbrev Prm128f : SepProp := Harness.Shake.Vfy16.PrmR 0x200618#64 16 _root_.Spec.shake_128f.m
  _root_.Spec.shake_128f.h _root_.Spec.shake_128f.d _root_.Spec.shake_128f.hp
  _root_.Spec.shake_128f.a _root_.Spec.shake_128f.k

/-- What the verify path holds at the ELF entry (sizes for SHAKE-128f). -/
abbrev VPre128f (S : BitVec 64) : SepProp :=
  ROSet 0x2001ac#64 0x264#32 ∗ (Prm128f ∗ (Harness.Shake.Vfy16.ForsTyp ∗
    (memRegion (S - 2448#64) 2448 ∗ (HeapAt 0 ∗ (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8)))))

set_option maxHeartbeats 16000000 in
/-- From the ELF entry (`0x212de0`) to the `exit_group(0)` `svc` at `0x214138`, for the
SHAKE-128f verify request on stdin: the verify result byte has just been written to stdout. -/
theorem main_wp_v128f (s : State) (pk sig ctx msg : List (BitVec 8)) (hpk : pk.length = 32)
    (hsig : sig.length = 17088) (hctx : ctx.length < 256)
    (hlen : 17123 + ctx.length + msg.length < 0x100000)
    (hpc : s.pc = 0x212de0#64) (hrun : s.status = .Running) (hal : s.sp.toNat % 16 = 0)
    (hlo : 2448 ≤ s.sp.toNat) (hhi : s.sp.toNat ≤ 2 ^ 48)
    (hfd : s.fs.fds 0#64 = some stdinFd) (hin : s.fs.stdin = vIn 7#8 pk sig ctx msg) :
    SepWP Harness.Text.mainProg 0x214138#64 s (VPre128f s.sp)
      (fun sf _ => sf.status = .Running ∧ sf.pc = 0x214138#64 ∧
        sf.readReg64 (.gpr 0#5) = 0#64 ∧ sf.readReg64 (.gpr 8#5) = 94#64 ∧
        sf.trace = s.trace ++ TraceEvent.ofBytes .stdout
          [vByte (_root_.Spec.slhVerify _root_.Spec.shake_128f msg sig ctx pk)]) := by
  have halS : s.spAligned = true := by
    have h := aligned_of s.sp 0#64 hal rfl
    rwa [BitVec.sub_zero] at h
  simp only [VPre128f, ROSet]
  rw [vstack_split s.sp]
  generalize hPr : Prm128f = Pr
  generalize hFT : Harness.Shake.Vfy16.ForsTyp = FT
  generalize hK : (Harness.Adrs.Tables ∗ Harness.Shake.Thash16.Tables2 ∗ Harness.Shake.Xmss16.TreeTyp ∗
    Harness.Sponge.Finish.rc ∗ Pr ∗ FT ∗ HeapAt 0 ∗ stackFrameAt (s.sp - 0xd0#64) 2240 ∗
    memRegion (s.sp - 0xd0#64) 1 ∗ memRegion (s.sp - 0xcf#64) 191 ∗ memRegion (s.sp - 0x8#64) 8) = K
  refine sepWP_of_pre_eq (P' := memRegion (s.sp - 0x10#64) 8 ∗
      ((0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗ (0x2001ac#64 ↦₃₂ᵣ 0x264#32) ∗ K))
    (by rw [← hK]; ac_rfl) ?_
  refine start_wp s _ _ _ hpc hrun halS ?_
  intro s1 hpc1 hrun1 hsp1 h0 h1 h2 h8 h9 h10 h11 hfs1 htr1
  refine sepWP_of_pre_eq (P' := (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8) ∗
      (((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ (0x2001ac#64 ↦₃₂ᵣ 0x264#32) ∗ K))
    (by ac_rfl) ?_
  have hinlen : (vIn 7#8 pk sig ctx msg).length = 17123 + ctx.length + msg.length := by
    simp [vIn, hpk, hsig]; omega
  refine read_wp s1 (vIn 7#8 pk sig ctx msg) _ (by rw [hinlen]; omega) (by rw [hinlen]; omega)
    List.length_replicate _ _ _ hpc1 hrun1 h0 h1 h2 h8 h9 h10 h11 (by rw [hfs1]; exact hfd)
    (by rw [hfs1]; exact hin) ?_
  intro s2 hpc2 hrun2 hsp2 h9' htr2
  rw [vinp_split_128f 7#8 pk sig ctx msg hpk hsig]
  generalize hD : ((0x1244640#64 + BitVec.ofNat 64 (vIn 7#8 pk sig ctx msg).length) ↦ₛ
    List.drop (vIn 7#8 pk sig ctx msg).length (List.replicate 0x100000 0#8)) = D
  generalize hR : ((0x1244642#64 ↦ₛ pk) ∗ (0x1244662#64 ↦ₛ sig) ∗ (0x1248923#64 ↦ₛ ctx) ∗
    ((0x1248923#64 + BitVec.ofNat 64 ctx.length) ↦ₛ msg)) = Rq
  refine sepWP_of_pre_eq (P' := (0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 7#8) ∗
      (0x2001ac#64 ↦₃₂ᵣ 0x264#32) ∗ (0x1248922#64 ↦₈ BitVec.ofNat 8 ctx.length) ∗
      (Rq ∗ D ∗ ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ K))
    (by rw [← hR]; ac_rfl) ?_
  have hcl : (BitVec.ofNat 8 ctx.length).toNat = ctx.length := by
    rw [BitVec.toNat_ofNat]; omega
  have hLn : (BitVec.ofNat 64 (vIn 7#8 pk sig ctx msg).length).toNat = 17123 + ctx.length + msg.length := by
    rw [BitVec.toNat_ofNat, hinlen]; omega
  refine vdisp7_wp s2 (BitVec.ofNat 8 ctx.length) _ _ _ _ hpc2 hrun2 h9' (by rw [hcl, hLn]; omega)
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
  generalize hF : ((0x1244640#64 ↦₈ 2#8) ∗ (0x1244641#64 ↦₈ 7#8) ∗
      (0x2001ac#64 ↦₃₂ᵣ 0x264#32) ∗ (0x1248922#64 ↦₈ BitVec.ofNat 8 ctx.length) ∗ D ∗
      ((s.sp - 0x10#64) ↦₆₄ 0x212dec#64) ∗ memRegion (s.sp - 0xd0#64) 1 ∗
      memRegion (s.sp - 0xcf#64) 191 ∗ memRegion (s.sp - 0x8#64) 8) = F
  refine sepWP_of_pre_eq (P' := Prm128f ∗ ((0x1248923#64 + BitVec.ofNat 64 ctx.length) ↦ₛ msg) ∗
      (0x1248923#64 ↦ₛ ctx) ∗ (0x1244642#64 ↦ₛ pk) ∗ (0x1244662#64 ↦ₛ sig) ∗
      Harness.Adrs.Tables ∗ Harness.Shake.Thash16.Tables2 ∗ Harness.Shake.Xmss16.TreeTyp ∗
      Harness.Shake.Vfy16.ForsTyp ∗ Harness.Sponge.Finish.rc ∗ HeapAt 0 ∗ stackFrameAt s3.sp 2240 ∗ F)
    (by rw [hS3, ← hF]; ac_rfl) ?_
  refine call_textProg_frame vfy16R_full
    (x := (_root_.Spec.shake_128f, 0x200618#64, 0x1248923#64 + BitVec.ofNat 64 ctx.length, 0x1248923#64,
      msg, ctx, sig, pk, 0)) (F := F) hpc3 hrun3 hal3 hx30 ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simp only [Harness.Shake.Vfy16.vfy16SpecR]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    refine ⟨⟨hx0, hx1, hx2', by rw [hx3, hsig], hx4, hx5, rfl, rfl,
      Harness.Shake.Vfy16.shake_128f_valid, hpk, hctx, by omega, by rw [hsig]; decide, ?_⟩,
      by simpa only [sepConj_assoc] using hm⟩
    simp only [Harness.Shake.wcBudget]
    show 0 + (64 + 3 * ctx.length + msg.length) + 34 + 24 * 33 + 48 + 1200 * 22 ≤ 0x1000000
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
    rw [hS3, vframe_split, ← hF, vpost_reorder]
    have hspf' : sf.sp = s.sp - 0xd0#64 := by rw [hspf, hS3]
    have half : sf.spAligned = true := by
      simp only [State.spAligned, hspf']; exact aligned_of _ _ hal rfl
    have hva : sf.sp.toNat + 1 ≤ Arm64.USER_VA_LIMIT := by
      rw [hspf']; unfold Arm64.USER_VA_LIMIT; bv_omega
    rw [← hspf']
    refine vout_wp sf _ hva _ _ hpcf hrunf half hr ?_
    intro s4 hpc4 hrun4 _ htr4 hx04 hx84
    refine SepWP.done hpc4 hrun4 ⟨hrun4, hpc4, hx04, hx84, ?_⟩
    rw [htr4, htrf, htr3, htr2, htr1, vByte_eq]

set_option maxRecDepth 100000 in
/-- The verify path's memory at the ELF entry. -/
theorem init_v128f {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (hinfo : InitialStackInfo harnessElf inputs s0) :
    s0.mem ⊨ VPre128f s0.sp :=
  roSet_intro hload 0x2001ac#64 0x264#32 (by decide) (by decide) (by rfl_kernel)
    (prmR_128f_intro hload
      (ro64_intro hload 0x2001c0#64 0x300000000#64 (by decide) (by decide)
        Harness.Shake.Vfy16.forsTyp_eq_elf (bss_stack_intro hload hinfo 2448 (by decide))))

theorem stdout_ofBytes1 (t : List TraceEvent) (x : List (BitVec 8)) :
    ProcessOutcome.traceStreamBytes .stdout (t ++ TraceEvent.ofBytes .stdout x) =
      ProcessOutcome.traceStreamBytes .stdout t ++ x := by
  have h := stdout_ofBytes t x []
  rw [show TraceEvent.ofBytes .stdout ([] : List (BitVec 8)) = [] from rfl, List.append_nil,
    List.append_nil] at h
  exact h

/-- A verify request determines its fields (fixed key and signature sizes, a one-byte context
length). -/
theorem vIn_inj {S : BitVec 8} {pk sig ctx msg pk' sig' ctx' msg' : List (BitVec 8)}
    (hpk : pk.length = pk'.length) (hsig : sig.length = sig'.length) (hc : ctx.length < 256)
    (hc' : ctx'.length < 256)
    (h : vIn S pk sig ctx msg = vIn S pk' sig' ctx' msg') :
    pk = pk' ∧ sig = sig' ∧ ctx = ctx' ∧ msg = msg' := by
  simp only [vIn, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq,
    true_and] at h
  obtain ⟨h1, h⟩ := List.append_inj h hpk
  obtain ⟨h2, h⟩ := List.append_inj h hsig
  simp only [List.cons.injEq] at h
  obtain ⟨hb, h⟩ := h
  have hl : ctx.length = ctx'.length := by
    have := congrArg BitVec.toNat hb
    simp only [BitVec.toNat_ofNat] at this
    omega
  obtain ⟨h3, h4⟩ := List.append_inj h hl
  exact ⟨h1, h2, h3, h4⟩

/-- Inputs the SHAKE-128f verify proof covers: a valid process whose stdin is a verify request
`[2, 7] ++ pk ++ sig ++ [|ctx|] ++ ctx ++ msg` (32-byte key, 17088-byte signature, a context under
256 bytes) that fits the harness's 1 MiB input buffer. -/
abbrev VerifyPre128f (inputs : ProcessInputs) : Prop :=
  inputs.Valid ∧ ∃ pk sig ctx msg : List (BitVec 8), pk.length = 32 ∧ sig.length = 17088 ∧
    ctx.length < 256 ∧ 17123 + ctx.length + msg.length < 0x100000 ∧
    inputs.stdin = vIn 7#8 pk sig ctx msg

/-- What the harness prints for that request: one byte, `1` exactly when FIPS 205's `slh_verify`
for SLH-DSA-SHAKE-128f accepts, else `0`. -/
abbrev VerifySpecPost128f (inputs : ProcessInputs) (out : ProcessOutcome) : Prop :=
  ∀ pk sig ctx msg : List (BitVec 8), pk.length = 32 → sig.length = 17088 → ctx.length < 256 →
    inputs.stdin = vIn 7#8 pk sig ctx msg →
    out.stdout = [vByte (_root_.Spec.slhVerify _root_.Spec.shake_128f msg sig ctx pk)]

set_option maxHeartbeats 4000000 in
/-- **Whole-ELF verify correctness against FIPS 205 (SHAKE-128f)**: run from the ELF entry under
`Program.pureMem`, for every valid process whose stdin is a SHAKE-128f verify request, the
harness exits with code 0, no signal, and stdout exactly the one byte `slh_verify` returns. -/
theorem verify_correct_spec_128f : ElfCorrect Harness.elfBytes VerifyPre128f VerifySpecPost128f := by
  refine ElfCorrect.intro harness_parse ?_
  rintro inputs - ⟨hvalid, pk, sig, ctx, msg, hpk, hsig, hctx, hlen, hstdin⟩
  obtain ⟨s0, hload, hinfo⟩ :=
    loadState_ok_initialStackInfo harnessElf harnessElf_wf hvalid (by unfold STACK_BASE_MIN; decide)
  have hm := init_v128f hload hinfo
  have hal : s0.sp.toNat % 16 = 0 := by rw [hinfo.s0_sp]; exact hinfo.sp0_align16
  have hlo : 2448 ≤ s0.sp.toNat := by
    have h1 := hinfo.stackBase_floor
    have h2 := hinfo.sp0_headroom.2
    rw [hinfo.s0_sp]; unfold STACK_BASE_MIN at h1; omega
  have hhi : s0.sp.toNat ≤ 2 ^ 48 := by
    obtain ⟨_, _, h3, h4, h5, h6, _, _, h9⟩ := hinfo.addrs_nat
    have h10 := hinfo.stackTop_align.2.2
    rw [hinfo.s0_sp]; unfold TASK_SIZE at h10; omega
  have hwp := main_wp_v128f s0 pk sig ctx msg hpk hsig hctx hlen (by rw [hinfo.s0_pc]; rfl)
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

#print axioms verify_correct_spec_128f

end Harness.Main
