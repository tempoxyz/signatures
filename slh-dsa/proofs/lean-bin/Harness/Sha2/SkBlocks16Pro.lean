/-
sk_blocks::<16> (0x217f2c): prologue to the return of the first memset (block 1).
-/
import Harness.Sha2.SkBlocks16Ms
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SkBlocks16
open Harness.Sha2.Kg16

arm64_proof_prelude

/-- The twelve registers the prologue saves below the entry sp. -/
abbrev Sv (sp x29 x30 x28 x27 x26 x25 x24 x23 x22 x21 x20 x19 : BitVec 64) : SepProp :=
  ((sp - 96#64) ↦₆₄ x29) ∗ ((sp - 88#64) ↦₆₄ x30) ∗ ((sp - 80#64) ↦₆₄ x28) ∗
  ((sp - 72#64) ↦₆₄ x27) ∗ ((sp - 64#64) ↦₆₄ x26) ∗ ((sp - 56#64) ↦₆₄ x25) ∗
  ((sp - 48#64) ↦₆₄ x24) ∗ ((sp - 40#64) ↦₆₄ x23) ∗ ((sp - 32#64) ↦₆₄ x22) ∗
  ((sp - 24#64) ↦₆₄ x21) ∗ ((sp - 16#64) ↦₆₄ x20) ∗ ((sp - 8#64) ↦₆₄ x19)

/-- The saved registers of the entry state. -/
abbrev SvS (s : State) : SepProp :=
  Sv s.sp (s.readReg64 (.gpr 29#5)) (s.readReg64 (.gpr 30#5)) (s.readReg64 (.gpr 28#5))
    (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 26#5)) (s.readReg64 (.gpr 25#5))
    (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 22#5))
    (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 19#5))

/-- The argument slots. -/
abbrev Loc (S seed a out skp : BitVec 64) (layer : BitVec 32) : SepProp :=
  ((S + 8#64) ↦₆₄ seed) ∗ ((S + 16#64) ↦₆₄ a) ∗ ((S + 24#64) ↦₆₄ out) ∗
  ((S + 100#64) ↦₃₂ layer) ∗ ((S + 104#64) ↦₆₄ skp)

theorem zeros64 (a : BitVec 64) :
    (a ↦ₛ List.replicate 64 0#8) = (a ↦₆₄ 0#64) ∗ ((a + 8#64) ↦₆₄ 0#64) ∗ ((a + 16#64) ↦₆₄ 0#64) ∗ ((a + 24#64) ↦₆₄ 0#64) ∗ ((a + 32#64) ↦₆₄ 0#64) ∗ ((a + 40#64) ↦₆₄ 0#64) ∗ ((a + 48#64) ↦₆₄ 0#64) ∗ ((a + 56#64) ↦₆₄ 0#64) := by
  rw [show List.replicate 64 0#8 = unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64 ++ (unpack64 0#64))))))) from rfl]
  simp only [pointsToBytes_append, unpack64_length, BitVec.add_assoc, BitVec.reduceAdd, ← pointsTo64_eq_pointsToBytes]

theorem z1_eq (S : BitVec 64) :
    Z (S + 112#64) 1 = (((S + 112#64) ↦₆₄ 0#64) ∗ ((S + 120#64) ↦₆₄ 0#64) ∗ ((S + 128#64) ↦₆₄ 0#64) ∗
      ((S + 136#64) ↦₆₄ 0#64) ∗ ((S + 144#64) ↦₆₄ 0#64) ∗ ((S + 152#64) ↦₆₄ 0#64) ∗
      ((S + 160#64) ↦₆₄ 0#64) ∗ ((S + 168#64) ↦₆₄ 0#64)) ∗ (memRegion (S + 176#64) 128 ∗
      memRegion (S + 304#64) 8 ∗ memRegion (S + 312#64) 4088) := by
  simp only [Z]
  rw [zeros64, memRegion_split' (n := 128) (k := 4096) (b' := S + 304#64) (by decide)
      (by simp only [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := S + 304#64) (n := 8) (k := 4088) (b' := S + 312#64) (by decide)
      (by simp only [BitVec.add_assoc]; rfl) (by decide)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceMul]

theorem blk0_fold (S : BitVec 64) (R : SepProp) :
    ((S + 112#64) ↦₆₄ 0#64) ∗ ((S + 120#64) ↦₆₄ 0#64) ∗ ((S + 128#64) ↦₆₄ 0#64) ∗
      ((S + 136#64) ↦₆₄ 0#64) ∗ ((S + 144#64) ↦₆₄ 0#64) ∗ ((S + 152#64) ↦₆₄ 0#64) ∗
      ((S + 160#64) ↦₆₄ 0#64) ∗ ((S + 168#64) ↦₆₄ 0#64) ∗ memRegion (S + 176#64) 128 ∗
      ((S + 304#64) ↦₆₄ 0#64) ∗ memRegion (S + 312#64) 4088 ∗ R ⊢ Z (S + 112#64) 1 ∗ R := by
  rw [z1_eq]
  simp only [sepConj_assoc]
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_right (sepConj_mono_left (pointsTo64_entails_memRegion _ _))))))))))

set_option maxHeartbeats 8000000 in
/-- Entry to the return of the memset of block 1. -/
theorem proA (hms : MemsetOk) (s : State) (out skp seed a tree : BitVec 64) (layer kp : BitVec 32)
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 p c8 c16 c24 c104 b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 64)
    (c100 : BitVec 32) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217f2c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = out) (hx1 : s.readReg64 (.gpr 1#5) = skp)
    (hx2 : s.readReg64 (.gpr 2#5) = seed) (hx3 : s.readReg64 (.gpr 3#5) = a)
    (hnext : ∀ s' : State, s'.pc = 0x217f8c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp - 4496#64 → s'.readReg64 (.gpr 19#5) = s.sp - 4496#64 + 112#64 →
      s'.readReg64 (.gpr 26#5) = tree → s'.readReg64 (.gpr 25#5) = BitVec.zeroExtend 64 kp →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (Z (s.sp - 4496#64 + 112#64) 2 ∗ (SvS s ∗ Loc (s.sp - 4496#64) seed a out skp layer ∗
          ((a ↦₆₄ tree) ∗ ((a + 8#64) ↦₃₂ layer) ∗ ((a + 16#64) ↦₃₂ kp)) ∗ F)) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 96#64) ↦₆₄ e0) ∗ ((s.sp - 88#64) ↦₆₄ e1) ∗ ((s.sp - 80#64) ↦₆₄ e2) ∗
       ((s.sp - 72#64) ↦₆₄ e3) ∗ ((s.sp - 64#64) ↦₆₄ e4) ∗ ((s.sp - 56#64) ↦₆₄ e5) ∗
       ((s.sp - 48#64) ↦₆₄ e6) ∗ ((s.sp - 40#64) ↦₆₄ e7) ∗ ((s.sp - 32#64) ↦₆₄ e8) ∗
       ((s.sp - 24#64) ↦₆₄ e9) ∗ ((s.sp - 16#64) ↦₆₄ e10) ∗ ((s.sp - 8#64) ↦₆₄ e11) ∗
       ((s.sp - 4496#64 + 304#64) ↦₆₄ p) ∗
       ((s.sp - 4496#64 + 8#64) ↦₆₄ c8) ∗ ((s.sp - 4496#64 + 16#64) ↦₆₄ c16) ∗
       ((s.sp - 4496#64 + 24#64) ↦₆₄ c24) ∗ ((s.sp - 4496#64 + 100#64) ↦₃₂ c100) ∗
       ((s.sp - 4496#64 + 104#64) ↦₆₄ c104) ∗
       ((s.sp - 4496#64 + 112#64) ↦₆₄ b0) ∗ ((s.sp - 4496#64 + 120#64) ↦₆₄ b1) ∗
       ((s.sp - 4496#64 + 128#64) ↦₆₄ b2) ∗ ((s.sp - 4496#64 + 136#64) ↦₆₄ b3) ∗
       ((s.sp - 4496#64 + 144#64) ↦₆₄ b4) ∗ ((s.sp - 4496#64 + 152#64) ↦₆₄ b5) ∗
       ((s.sp - 4496#64 + 160#64) ↦₆₄ b6) ∗ ((s.sp - 4496#64 + 168#64) ↦₆₄ b7) ∗
       (a ↦₆₄ tree) ∗ ((a + 8#64) ↦₃₂ layer) ∗ ((a + 16#64) ↦₃₂ kp) ∗
       memRegion (s.sp - 4496#64 + 176#64) 128 ∗ memRegion (s.sp - 4496#64 + 312#64) 4088 ∗ F) post := by
  have hcode := skb_hasCode
  wp_sym_steps 24
  refine SepWP.weaken_pre (Entails.trans (Entails.of_eq (by simp only [SvS, Sv, Loc]; ac_rfl)) (blk0_fold (s.sp - 4496#64)
    (SvS s ∗ Loc (s.sp - 4496#64) seed a out skp layer ∗
      ((a ↦₆₄ tree) ∗ ((a + 8#64) ↦₃₂ layer) ∗ ((a + 16#64) ↦₃₂ kp)) ∗ F))) ?_
  refine ms_gen hms _ _ 1 (by decide) _ 0x217f8c#64 target post (by simp [wp_norm])
    (by simp [wp_norm, hrun]) (by unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  intro sf h1 h2 h3 h4 hcs
  obtain ⟨c19, _, _, _, _, _, c25, c26, _, _, _, cv⟩ := hcs
  refine hnext sf h1 h2 h3 (by rw [h4]; simp [wp_norm]) (by rw [c19]; simp [wp_norm])
    (by rw [c26]; simp [wp_norm]) (by rw [c25]; simp [wp_norm]) (by rw [cv]; simp [wp_norm])

end Harness.Sha2.SkBlocks16

