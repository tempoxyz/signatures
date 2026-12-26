import Bridge.Rel
import Bridge.Arith

open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary

/-!
# Branch-proof preliminaries

Branches go through 'BranchTo' / 'AArch64_BranchAddr', which read the feature vector, SCR_EL3,
TCR_EL1 and PSTATE.nRW.  'Cfg' records the values 'config' (Bridge/Sim.lean) writes there; it is
an extra precondition of 'StepSimC' and is preserved by every step proved with it.
-/

namespace Bridge
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

structure Cfg (st : St) : Prop where
  feat : st.regs.get? FeatureImpl = some featureVec
  scr : st.regs.get? SCR_EL3 = some (bit 0 ||| bit 10)
  tcr : st.regs.get? TCR_EL1 = some 0#64
  nrw : ∀ ps : ProcState, st.regs.get? PSTATE = some ps → ps.nRW = 0#1

def StepSimC (w : BitVec 32) : Prop :=
  ∀ (s : S) (st : St), Rel s st → Cfg st → ∃ s' st',
    ((decode w).bind fun i => exec i s) = some s' ∧
    (bridge_step w).run st = .ok () st' ∧ Rel s' st' ∧ Cfg st' ∧
    s'.mem = s.mem ∧ s'.q = s.q ∧ st'.mem = st.mem

theorem fv_brbe : featureVec[num_of_Feature Feature.FEAT_BRBE]! = false := by decide +kernel
theorem fv_spe : featureVec[num_of_Feature Feature.FEAT_SPE]! = false := by decide +kernel
theorem fv_gcs : featureVec[num_of_Feature Feature.FEAT_GCS]! = false := by decide +kernel
theorem fv_vhe : featureVec[num_of_Feature Feature.FEAT_VHE]! = false := by decide +kernel
theorem fv_sel2 : featureVec[num_of_Feature Feature.FEAT_SEL2]! = false := by decide +kernel
theorem fv_pauth : featureVec[num_of_Feature Feature.FEAT_PAuth]! = false := by decide +kernel
theorem fv_aa64el0 : featureVec[num_of_Feature Feature.FEAT_AA64EL0]! = true := by decide +kernel

theorem fv_aa64el1 : featureVec[num_of_Feature Feature.FEAT_AA64EL1]! = true := by decide +kernel
theorem fv_aa64el2 : featureVec[num_of_Feature Feature.FEAT_AA64EL2]! = true := by decide +kernel
theorem fv_aa64el3 : featureVec[num_of_Feature Feature.FEAT_AA64EL3]! = true := by decide +kernel

theorem isFeat (f : Feature) (st : St) (h : st.regs.get? FeatureImpl = some featureVec) :
    (IsFeatureImplemented f) st = .ok (featureVec[num_of_Feature f]!) st := by
  simp [IsFeatureImplemented, bind, EStateM.bind, PreSail.readReg, PreSail.writeReg, get, getThe, MonadStateOf.get, EStateM.get, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, toBool, andM, orM, PreSail.sail_assert, h]

theorem scr_ns : _get_SCRType_NS (Mk_SCRType (bit 0 ||| bit 10)) = 1#1 := by decide +kernel
theorem scr_rw : _get_SCR_EL3_Type_RW (bit 0 ||| bit 10) = 1#1 := by decide +kernel
theorem scr_eel2 : _get_SCR_EL3_Type_EEL2 (bit 0 ||| bit 10) = 0#1 := by decide +kernel
theorem hcr_rw : _get_HCR_EL2_Type_RW (bit 31) = 1#1 := by decide +kernel
theorem hcr_e2h : _get_HCR_EL2_Type_E2H (bit 31) = 0#1 := by decide +kernel
theorem hcr_tge : _get_HCR_EL2_Type_TGE (bit 31) = 0#1 := by decide +kernel

theorem bt_DIR_DIR : (BranchType.BranchType_DIR == BranchType.BranchType_DIR) = true := by decide
theorem bt_DIR_INDIR : (BranchType.BranchType_DIR == BranchType.BranchType_INDIR) = false := by decide
theorem bt_DIR_DIRCALL : (BranchType.BranchType_DIR == BranchType.BranchType_DIRCALL) = false := by decide
theorem bt_DIR_INDCALL : (BranchType.BranchType_DIR == BranchType.BranchType_INDCALL) = false := by decide
theorem bt_DIR_RET : (BranchType.BranchType_DIR == BranchType.BranchType_RET) = false := by decide
theorem bt_INDIR_DIR : (BranchType.BranchType_INDIR == BranchType.BranchType_DIR) = false := by decide
theorem bt_INDIR_INDIR : (BranchType.BranchType_INDIR == BranchType.BranchType_INDIR) = true := by decide
theorem bt_INDIR_DIRCALL : (BranchType.BranchType_INDIR == BranchType.BranchType_DIRCALL) = false := by decide
theorem bt_INDIR_INDCALL : (BranchType.BranchType_INDIR == BranchType.BranchType_INDCALL) = false := by decide
theorem bt_INDIR_RET : (BranchType.BranchType_INDIR == BranchType.BranchType_RET) = false := by decide
theorem bt_DIRCALL_DIR : (BranchType.BranchType_DIRCALL == BranchType.BranchType_DIR) = false := by decide
theorem bt_DIRCALL_INDIR : (BranchType.BranchType_DIRCALL == BranchType.BranchType_INDIR) = false := by decide
theorem bt_DIRCALL_DIRCALL : (BranchType.BranchType_DIRCALL == BranchType.BranchType_DIRCALL) = true := by decide
theorem bt_DIRCALL_INDCALL : (BranchType.BranchType_DIRCALL == BranchType.BranchType_INDCALL) = false := by decide
theorem bt_DIRCALL_RET : (BranchType.BranchType_DIRCALL == BranchType.BranchType_RET) = false := by decide
theorem bt_INDCALL_DIR : (BranchType.BranchType_INDCALL == BranchType.BranchType_DIR) = false := by decide
theorem bt_INDCALL_INDIR : (BranchType.BranchType_INDCALL == BranchType.BranchType_INDIR) = false := by decide
theorem bt_INDCALL_DIRCALL : (BranchType.BranchType_INDCALL == BranchType.BranchType_DIRCALL) = false := by decide
theorem bt_INDCALL_INDCALL : (BranchType.BranchType_INDCALL == BranchType.BranchType_INDCALL) = true := by decide
theorem bt_INDCALL_RET : (BranchType.BranchType_INDCALL == BranchType.BranchType_RET) = false := by decide
theorem bt_RET_DIR : (BranchType.BranchType_RET == BranchType.BranchType_DIR) = false := by decide
theorem bt_RET_INDIR : (BranchType.BranchType_RET == BranchType.BranchType_INDIR) = false := by decide
theorem bt_RET_DIRCALL : (BranchType.BranchType_RET == BranchType.BranchType_DIRCALL) = false := by decide
theorem bt_RET_INDCALL : (BranchType.BranchType_RET == BranchType.BranchType_INDCALL) = false := by decide
theorem bt_RET_RET : (BranchType.BranchType_RET == BranchType.BranchType_RET) = true := by decide

theorem tcr_tbi0 : _get_TCR_EL1_Type_TBI0 0#64 = 0#1 := by decide +kernel
theorem tcr_tbi1 : _get_TCR_EL1_Type_TBI1 0#64 = 0#1 := by decide +kernel
theorem tcr_tbid0 : _get_TCR_EL1_Type_TBID0 0#64 = 0#1 := by decide +kernel
theorem tcr_tbid1 : _get_TCR_EL1_Type_TBID1 0#64 = 0#1 := by decide +kernel

theorem branchAddr (v : BitVec 64) (st : St) (ps : ProcState) (hf : st.regs.get? FeatureImpl = some featureVec)
    (hs : st.regs.get? SCR_EL3 = some (bit 0 ||| bit 10)) (ht : st.regs.get? TCR_EL1 = some 0#64) (hps : st.regs.get? PSTATE = some ps) (hn : ps.nRW = 0#1) : AArch64_BranchAddr v 0#2 st = .ok v st := by
  by_cases hb : BitVec.join1 [BitVec.access v 55] = 1#1 <;>
  simp [AArch64_BranchAddr, UsingAArch32, HaveAArch32, fv_aa64el1, fv_aa64el2, fv_aa64el3, AddrTop, S1TranslationRegime, EffectiveTBI, ELUsingAArch32, ELStateUsingAArch32, ELStateUsingAArch32K, IsSecureBelowEL3, SCR_GEN_read, HaveAArch64, HaveAArch32EL, HaveEL, HaveVirtHostExt, HaveSecureEL2Ext, HavePACExt, ELIsInHost, EL2Enabled, IsSecureEL2Enabled, bind, EStateM.bind, PreSail.readReg, PreSail.writeReg, get, getThe, MonadStateOf.get, EStateM.get, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, pure, EStateM.pure, toBool, andM, orM, PreSail.sail_assert, hps, hn, hs, ht, IsFeatureImplemented, hf, fv_aa64el0, fv_vhe, fv_sel2, fv_pauth, orM, andM, PreSail.sail_assert, scr_ns, scr_rw, scr_eel2, hcr_rw, hcr_e2h, hcr_tge, undefined_bitvector, PreSail.undefined_bitvector, PreSail.choose, trivialChoiceSource, undefined_bool, PreSail.undefined_bool, __UNKNOWN_boolean, EL0, EL1, EL2, EL3, tcr_tbi0, tcr_tbi1, tcr_tbid0, tcr_tbid1, hb] <;> rfl

/-- The unused 'undefined' GCS instruction type in the register-branch execute: the trivial
choice source picks the first constructor. -/
theorem ugcs (st : St) : undefined_GCSInstruction () st = EStateM.Result.ok GCSInstruction.GCSInstType_PRET st := by
  rfl

end Bridge
