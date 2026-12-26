/-
The initial memory of the harness keygen run for any SHAKE parameter set: the read-only constants
its path reads (`ROSet`), the 1 MiB input buffer in `.bss` and `K` bytes of stack scratch below the
initial `sp`; plus small lemmas shared by the per-set keygen proofs.
-/
import Harness.Main.Keygen
open Arm64 Arm64.Process ProofLib ProofLib.ProgramReflection ProofLib.StdStartup KeccakBin
  KeccakBin.Round Harness.MemOps

namespace Harness.Main

arm64_proof_prelude

/-- The read-only words a keygen path reads: its jump-table entry and the shared tables. -/
abbrev ROSet (ja : BitVec 64) (jv : BitVec 32) : SepProp :=
  (ja ↦₃₂ᵣ jv) ∗ Harness.Adrs.Tables ∗ Harness.Shake.Thash16.Tables2 ∗
    Harness.Shake.Xmss16.TreeTyp ∗ Harness.Sponge.Finish.rc

set_option maxRecDepth 100000 in
theorem roSet_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (ja : BitVec 64) (jv : BitVec 32)
    (hlo : 0x200000 ≤ ja.toNat) (hhi : ja.toNat + 4 ≤ 0x203000)
    (hbs : (Harness.elfBytes.drop (ja.toNat - 0x200000)).take 4 = unpack32 jv)
    {P : SepProp} (hP : s0.mem ⊨ P) : s0.mem ⊨ ROSet ja jv ∗ P := by
  simp only [ROSet, Harness.Adrs.Tables, Harness.Shake.Thash16.Tables2,
    Harness.Shake.Xmss16.TreeTyp, sepConj_assoc]
  refine ro32_intro hload _ _ hlo hhi hbs ?_
  iterate 19 refine ro64_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  exact rc_intro hload hP

/-- The loaded state holds the read-only constants, `K` bytes of stack scratch and the zeroed
input buffer. -/
theorem init_memK {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (hinfo : InitialStackInfo harnessElf inputs s0)
    (ja : BitVec 64) (jv : BitVec 32)
    (hlo : 0x200000 ≤ ja.toNat) (hhi : ja.toNat + 4 ≤ 0x203000)
    (hbs : (Harness.elfBytes.drop (ja.toNat - 0x200000)).take 4 = unpack32 jv)
    (K : Nat) (hK : K ≤ 262144) :
    s0.mem ⊨ ROSet ja jv ∗ (memRegion (s0.sp - BitVec.ofNat 64 K) K ∗
      (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8)) := by
  apply roSet_intro hload ja jv hlo hhi hbs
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

theorem wp_mem8_elim4 {target : BitVec 64} {s : State} {a0 a1 a2 a3 : BitVec 64} {P : SepProp}
    {post : State → SepProp → Prop}
    (h : ∀ v0 v1 v2 v3, SepWP Harness.Text.mainProg target s
      ((a0 ↦₆₄ v0) ∗ (a1 ↦₆₄ v1) ∗ (a2 ↦₆₄ v2) ∗ (a3 ↦₆₄ v3) ∗ P) post) :
    SepWP Harness.Text.mainProg target s
      (memRegion a0 8 ∗ memRegion a1 8 ∗ memRegion a2 8 ∗ memRegion a3 8 ∗ P) post := by
  refine wp_mem8_elim fun v0 => ?_
  refine sepWP_of_pre_eq (P' := memRegion a1 8 ∗ memRegion a2 8 ∗ memRegion a3 8 ∗
    ((a0 ↦₆₄ v0) ∗ P)) (by ac_rfl) ?_
  refine wp_mem8_elim3 fun v1 v2 v3 => ?_
  refine sepWP_of_pre_eq ?_ (h v0 v1 v2 v3)
  ac_rfl

theorem wp_mem8_elim5 {target : BitVec 64} {s : State} {a0 a1 a2 a3 a4 : BitVec 64} {P : SepProp}
    {post : State → SepProp → Prop}
    (h : ∀ v0 v1 v2 v3 v4, SepWP Harness.Text.mainProg target s
      ((a0 ↦₆₄ v0) ∗ (a1 ↦₆₄ v1) ∗ (a2 ↦₆₄ v2) ∗ (a3 ↦₆₄ v3) ∗ (a4 ↦₆₄ v4) ∗ P) post) :
    SepWP Harness.Text.mainProg target s
      (memRegion a0 8 ∗ memRegion a1 8 ∗ memRegion a2 8 ∗ memRegion a3 8 ∗ memRegion a4 8 ∗ P)
      post := by
  refine wp_mem8_elim fun v0 => ?_
  refine sepWP_of_pre_eq (P' := memRegion a1 8 ∗ memRegion a2 8 ∗ memRegion a3 8 ∗
    memRegion a4 8 ∗ ((a0 ↦₆₄ v0) ∗ P)) (by ac_rfl) ?_
  refine wp_mem8_elim4 fun v1 v2 v3 v4 => ?_
  refine sepWP_of_pre_eq ?_ (h v0 v1 v2 v3 v4)
  ac_rfl

theorem stdin_splitN {a b c a' b' c' : List (BitVec 8)} {S : BitVec 8}
    (ha : a.length = a'.length) (hb : b.length = b'.length)
    (h : [0#8, S] ++ a ++ b ++ c = [0#8, S] ++ a' ++ b' ++ c') : a = a' ∧ b = b' ∧ c = c' := by
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
  obtain ⟨h1, h2⟩ := List.append_inj h ha
  obtain ⟨h3, h4⟩ := List.append_inj h2 hb
  exact ⟨h1, h3, h4⟩

end Harness.Main
