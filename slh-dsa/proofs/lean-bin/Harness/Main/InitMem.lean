/-
The initial memory of the harness keygen run: the read-only constants it reads (`ROAll`), the
1 MiB input buffer in `.bss` and 4848 bytes of stack scratch below the initial `sp`.
-/
import Harness.Main.Init
import Harness.Main.Wrap
open Arm64 Arm64.Process ProofLib ProofLib.ProgramReflection ProofLib.StdStartup

namespace Harness.Main

/-- The read-only words the keygen path reads. -/
abbrev ROAll : SepProp :=
  (0x2001ac#64 ↦₃₂ᵣ 0x264#32) ∗ Harness.Adrs.Tables ∗ Harness.Shake.Thash16.Tables2 ∗
    Harness.Shake.Xmss16.TreeTyp ∗ Harness.Sponge.Finish.rc

set_option maxRecDepth 100000 in
theorem ro_bytes_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (a : BitVec 64) (bs : List (BitVec 8))
    (hlo : 0x200000 ≤ a.toNat) (hhi : a.toNat + bs.length ≤ 0x203000)
    (hbs : (Harness.elfBytes.drop (a.toNat - 0x200000)).take bs.length = bs)
    {P : SepProp} (hP : s0.mem ⊨ P) : s0.mem ⊨ (a ↦ᵣ bs) ∗ P := by
  have hb := holds_ro hload (a.toNat - 0x200000) bs (by omega) hbs
  have ha : 0x200000#64 + BitVec.ofNat 64 (a.toNat - 0x200000) = a := by
    bv_omega
  rw [ha] at hb
  obtain ⟨hro, hread⟩ := ObjectLoad.holdsBytes_ro hb
  exact Satisfies.rodata_intro hro hread (by have := a.isLt; omega) hP

theorem ro64_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (a v : BitVec 64)
    (hlo : 0x200000 ≤ a.toNat) (hhi : a.toNat + 8 ≤ 0x203000)
    (hbs : (Harness.elfBytes.drop (a.toNat - 0x200000)).take 8 = unpack64 v)
    {P : SepProp} (hP : s0.mem ⊨ P) : s0.mem ⊨ (a ↦₆₄ᵣ v) ∗ P := by
  rw [pointsTo64RO_eq_pointsToBytesRO]
  exact ro_bytes_intro hload a _ hlo (by simpa using hhi) (by simpa using hbs) hP

theorem ro32_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (a : BitVec 64) (v : BitVec 32)
    (hlo : 0x200000 ≤ a.toNat) (hhi : a.toNat + 4 ≤ 0x203000)
    (hbs : (Harness.elfBytes.drop (a.toNat - 0x200000)).take 4 = unpack32 v)
    {P : SepProp} (hP : s0.mem ⊨ P) : s0.mem ⊨ (a ↦₃₂ᵣ v) ∗ P := by
  rw [pointsTo32RO_eq_pointsToBytesRO]
  exact ro_bytes_intro hload a _ hlo (by simpa [unpack32] using hhi) (by simpa [unpack32] using hbs) hP

theorem rc_bytes : (Harness.elfBytes.drop 0xa88).take 192 = KeccakBin.Ref.rc.flatMap (Obj.bytesLE 8) := by
  rw [Harness.Permute.Code.rcTable_eq_elf]; rfl

theorem rc_bytes_len : (KeccakBin.Ref.rc.flatMap (Obj.bytesLE 8)).length = 192 := by
  rw [← rc_bytes, List.length_take, List.length_drop, elfBytes_length]; decide

theorem rc_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0)
    {P : SepProp} (hP : s0.mem ⊨ P) : s0.mem ⊨ Harness.Sponge.Finish.rc ∗ P := by
  show s0.mem ⊨ (Harness.Permute.Code.rcBase ↦₆₄ᵣ* KeccakBin.Ref.rc) ∗ P
  rw [pointsToWords64RO_eq_pointsToBytesRO]
  exact ro_bytes_intro hload _ _ (by decide) (by rw [rc_bytes_len]; decide)
    (by rw [rc_bytes_len]; exact rc_bytes) hP

set_option maxRecDepth 100000 in
theorem roAll_intro {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0)
    {P : SepProp} (hP : s0.mem ⊨ P) : s0.mem ⊨ ROAll ∗ P := by
  simp only [ROAll, Harness.Adrs.Tables, Harness.Shake.Thash16.Tables2,
    Harness.Shake.Xmss16.TreeTyp, sepConj_assoc]
  refine ro32_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  iterate 19 refine ro64_intro hload _ _ (by decide) (by decide) (by rfl_kernel) ?_
  exact rc_intro hload hP

/-- The loaded state holds the read-only constants, the stack scratch and the zeroed input buffer. -/
theorem init_mem {inputs : ProcessInputs} {s0 : State}
    (hload : harnessElf.loadState inputs = .ok s0) (hinfo : InitialStackInfo harnessElf inputs s0) :
    s0.mem ⊨ ROAll ∗ (memRegion (s0.sp - 4848#64) 4848 ∗
      (0x1244640#64 ↦ₛ List.replicate 0x100000 0#8)) := by
  apply roAll_intro hload
  have hst := hinfo.scratch_supportedOn (K := 4848) (Nat.le_trans (by decide) (Nat.le_max_left _ _))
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
