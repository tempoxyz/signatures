/-
Whole-ELF steps of the keygen path for SLH-DSA-SHA2-128s (set 0) and SHA2-128f (set 1): the
dispatch from `0x212e48` to each set's `api::keygen` wrapper, and the initial memory
those runs use: the read-only constants slh_keygen_internal::<Sha2, 16> reads (`ROSetS`), the
1 MiB input buffer and the stack scratch.
-/
import Harness.Main.InitAll
import Harness.Main.CodeSha2
import Harness.Main.WrapSha2_16
open Arm64 Arm64.Process ProofLib ProofLib.ProgramReflection ProofLib.StdStartup Harness.MemOps

namespace Harness.Main

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- The dispatch from `0x212e48` (50 bytes read, op 0 = keygen, set 0) to the `bl` of the
SHA2-128s keygen wrapper at `0x232834`. -/
theorem dispatchS0_wp (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = 50#64)
    (hnext : ∀ s1 : State, s1.pc = 0x232834#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp → s1.readReg64 (.gpr 1#5) = s.sp + 0x80#64 →
      s1.readReg64 (.gpr 30#5) = 0x213388#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 0#8) ∗ (0x200190#64 ↦₃₂ᵣ 0x14#32) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 0#8) ∗ (0x200190#64 ↦₃₂ᵣ 0x14#32) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := dispS0_hasCode
  have hk := kgcallS0_hasCode
  wp_sym_steps 13
  wp_sym_step
  wp_sym_steps 3
  wp_sym_step
  wp_sym_steps 8
  wp_sym_steps 5
  wp_sym_step
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- The dispatch from `0x212e48` (50 bytes read, op 0 = keygen, set 1) to the `bl` of the
SHA2-128f keygen wrapper at `0x2327b8`. -/
theorem dispatchS1_wp (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x212e48#64) (hrun : s.status = .Running)
    (hx9 : s.readReg64 (.gpr 9#5) = 50#64)
    (hnext : ∀ s1 : State, s1.pc = 0x2327b8#64 → s1.status = .Running → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp → s1.readReg64 (.gpr 1#5) = s.sp + 0x80#64 →
      s1.readReg64 (.gpr 30#5) = 0x21360c#64 → s1.trace = s.trace → s1.fs = s.fs →
      SepWP Harness.Text.mainProg target s1
        ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 1#8) ∗ (0x200194#64 ↦₃₂ᵣ 0x2c4#32) ∗ F) post) :
    SepWP Harness.Text.mainProg target s
      ((0x1244640#64 ↦₈ 0#8) ∗ (0x1244641#64 ↦₈ 1#8) ∗ (0x200194#64 ↦₃₂ᵣ 0x2c4#32) ∗ F) post := by
  have hcode := entry_hasCode
  have hd := dispS1_hasCode
  have hk := kgcallS1_hasCode
  wp_sym_steps 13
  wp_sym_step
  wp_sym_steps 3
  wp_sym_step
  wp_sym_steps 8
  wp_sym_steps 5
  wp_sym_step
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [wp_norm, arm64_norm, hrun]

/-- The read-only words the SHA2 n = 16 keygen path reads: its jump-table entry and everything
slh_keygen_internal::<Sha2, 16> reads from .rodata. -/
abbrev ROSetS (ja : BitVec 64) (jv : BitVec 32) : SepProp :=
  (ja ↦₃₂ᵣ jv) ∗ Harness.Sha2.Kg16.RoX

/-- An array of read-only words is the read-only bytes of their little-endian encoding. -/
theorem ro32Array_eq (ws : List (BitVec 32)) (a : BitVec 64) :
    pointsToArray 4 (· ↦₃₂ᵣ ·) a ws = (a ↦ᵣ Harness.Sha2.Sched.enc32 ws) := by
  induction ws generalizing a with
  | nil => simp only [pointsToArray_nil, Harness.Sha2.Sched.enc32, List.flatMap_nil, pointsToBytesRO_nil]
  | cons w ws ih =>
    rw [pointsToArray_cons, ih, pointsTo32RO_eq_pointsToBytesRO,
      show Harness.Sha2.Sched.enc32 (w :: ws) = unpack32 w ++ Harness.Sha2.Sched.enc32 ws from rfl,
      pointsToBytesRO_append]
    rfl

set_option maxRecDepth 100000 in
theorem roSetS_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (ja : BitVec 64) (jv : BitVec 32)
    (hlo : 0x200000 ≤ ja.toNat) (hhi : ja.toNat + 4 ≤ 0x203000)
    (hbs : (Harness.elfBytes.drop (ja.toNat - 0x200000)).take 4 = unpack32 jv)
    {P : SepProp} (hP : s0.mem ⊨ P) : s0.mem ⊨ ROSetS ja jv ∗ P := by
  simp only [ROSetS, Harness.Sha2.Kg16.RoX, Harness.Sha2.Kg16.RoW, Harness.Sha2.SF256.KTab,
    Harness.Adrs.Tables, Harness.Sha2.ThashVals16.Tab2, Harness.Sha2.Kg16.Zeros,
    Harness.Sha2.Kg16.Fifteens, Harness.Sha2.Kg16.Ones, Harness.Sha2.Kg16.TreeTyp,
    Harness.Sha2.Kg16.PairLen, sepConj_assoc]
  rw [ro32Array_eq]
  refine ro32_intro hload _ _ hlo hhi hbs ?_
  refine ro_bytes_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 14 refine ro64_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 3 refine ro_bytes_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 2 refine ro64_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  exact hP

/-- The loaded state holds the SHA2 read-only constants, `K` bytes of stack scratch and the
zeroed input buffer. -/
theorem init_memS {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (hinfo : InitialStackInfo harnessElf inputs s0)
    (ja : BitVec 64) (jv : BitVec 32)
    (hlo : 0x200000 ≤ ja.toNat) (hhi : ja.toNat + 4 ≤ 0x203000)
    (hbs : (Harness.elfBytes.drop (ja.toNat - 0x200000)).take 4 = unpack32 jv)
    (K : Nat) (hK : K ≤ 262144) :
    s0.mem ⊨ ROSetS ja jv ∗ (memRegion (s0.sp - BitVec.ofNat 64 K) K ∗
      (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8)) := by
  apply roSetS_intro hload ja jv hlo hhi hbs
  have hst := hinfo.scratch_supportedOn (K := K) (Nat.le_trans hK (Nat.le_max_left _ _))
  simp only at hst
  rw [← hinfo.s0_sp] at hst
  have hbss := holds_bss hload 0x1000640 0x100000 (by decide)
  rw [show 0x244000#64 + BitVec.ofNat 64 0x1000640 = 0x1244640#64 from rfl] at hbss
  have h1 : (0x1244640#64).toNat = 0x1244640 := rfl
  have h2 : (List.replicate 0x100000 (0#8)).length = 0x100000 := List.length_replicate
  have hbs := SupportedOn.of_holdsBytes_rw0 (by rw [h1, h2]; decide) hbss
  rw [h1, h2] at hbs
  have hfloor := hinfo.stackBase_floor
  have hhead := hinfo.sp0_headroom.2
  rw [← hinfo.s0_sp] at hhead
  unfold STACK_BASE_MIN at hfloor
  have hsp := s0.sp.isLt
  exact (SupportedOn.sepConj_interval (lo := 0) (hi := 2 ^ 64) hst hbs
    (Or.inr (by omega)) ⟨Nat.zero_le _, Nat.zero_le _⟩ ⟨Nat.le_of_lt hsp, by decide⟩).satisfies

end Harness.Main
