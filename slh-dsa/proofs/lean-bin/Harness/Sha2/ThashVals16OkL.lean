/-
Helper lemmas for thash_vals_ok: the frame, the input cells and the padding split.
-/
import Harness.Sha2.ThashVals16Spec
import Harness.Sha2.ThashVals16Pro
import Harness.Sha2.ThashVals16Neon
import Harness.Sha2.ThashVals16Mc
import Harness.Sha2.ThashVals16Pad
import Harness.Sha2.ThashVals16Fin
import Harness.Sha2.ThashPair16Ok
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.ThashVals16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

/-- The 1312-byte frame: the sched callee's 304 bytes below, and thash_values' own 1008. -/
theorem frame1312 (sp : BitVec 64) :
    stackFrameAt sp 1312 = stackFrameAt (sp - 1008#64) 304 ∗ memRegion (sp - 1008#64) 8 ∗
      memRegion (sp - 1008#64 + 8#64) 8 ∗ memRegion (sp - 1008#64 + 16#64) 22 ∗
      memRegion (sp - 1008#64 + 38#64) 618 ∗ memRegion (sp - 1008#64 + 656#64) 256 ∗
      memRegion (sp - 1008#64 + 912#64) 96 := by
  rw [memRegion_merge (sp - 1008#64 + 656#64) (sp - 1008#64 + 912#64) 256 96 352 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 1008#64 + 38#64) (sp - 1008#64 + 656#64) 618 352 970 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 1008#64 + 16#64) (sp - 1008#64 + 38#64) 22 970 992 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 1008#64 + 8#64) (sp - 1008#64 + 16#64) 8 992 1000 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 1008#64) (sp - 1008#64 + 8#64) 8 1000 1008 (by bv_omega) rfl (by decide),
    stackFrameAt_eq_memRegion (sp - 1008#64) 304 (by decide),
    memRegion_merge (sp - 1008#64 - BitVec.ofNat 64 304) (sp - 1008#64) 304 1008 1312 (by bv_omega) rfl (by decide),
    stackFrameAt_eq_memRegion sp 1312 (by decide)]
  congr 1
  bv_omega

theorem split640 (S : BitVec 64) :
    memRegion (S + 16#64) 640 = memRegion (S + 16#64) 22 ∗ memRegion (S + 38#64) 618 := by
  rw [memRegion_merge (S + 16#64) (S + 38#64) 22 618 640 (by bv_omega) rfl (by decide)]

theorem list22 {α : Type} (l : List α) (h : l.length = 22) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21, l = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] := by
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ | (simp at h)

theorem mem22 (a : BitVec 64) :
    memRegion a 22 = ∃∗ b0, ∃∗ b1, ∃∗ b2, ∃∗ b3, ∃∗ b4, ∃∗ b5, ∃∗ b6, ∃∗ b7, ∃∗ b8, ∃∗ b9, ∃∗ b10, ∃∗ b11, ∃∗ b12, ∃∗ b13, ∃∗ b14, ∃∗ b15, ∃∗ b16, ∃∗ b17, ∃∗ b18, ∃∗ b19, ∃∗ b20, ∃∗ b21, (a ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21]) := by
  rw [memRegion_eq_exists_bytes a 22 (by decide)]
  refine Entails.antisymm ?_ ?_
  · refine Entails.sepExists_elim fun l => Entails.pure_left fun hl => ?_
    obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, rfl⟩ := list22 l hl
    exact Entails.sepExists_right b0 (Entails.sepExists_right b1 (Entails.sepExists_right b2 (Entails.sepExists_right b3 (Entails.sepExists_right b4 (Entails.sepExists_right b5 (Entails.sepExists_right b6 (Entails.sepExists_right b7 (Entails.sepExists_right b8 (Entails.sepExists_right b9 (Entails.sepExists_right b10 (Entails.sepExists_right b11 (Entails.sepExists_right b12 (Entails.sepExists_right b13 (Entails.sepExists_right b14 (Entails.sepExists_right b15 (Entails.sepExists_right b16 (Entails.sepExists_right b17 (Entails.sepExists_right b18 (Entails.sepExists_right b19 (Entails.sepExists_right b20 (Entails.sepExists_right b21 (Entails.refl _))))))))))))))))))))))
  · exact Entails.sepExists_elim fun b0 => Entails.sepExists_elim fun b1 => Entails.sepExists_elim fun b2 => Entails.sepExists_elim fun b3 => Entails.sepExists_elim fun b4 => Entails.sepExists_elim fun b5 => Entails.sepExists_elim fun b6 => Entails.sepExists_elim fun b7 => Entails.sepExists_elim fun b8 => Entails.sepExists_elim fun b9 => Entails.sepExists_elim fun b10 => Entails.sepExists_elim fun b11 => Entails.sepExists_elim fun b12 => Entails.sepExists_elim fun b13 => Entails.sepExists_elim fun b14 => Entails.sepExists_elim fun b15 => Entails.sepExists_elim fun b16 => Entails.sepExists_elim fun b17 => Entails.sepExists_elim fun b18 => Entails.sepExists_elim fun b19 => Entails.sepExists_elim fun b20 => Entails.sepExists_elim fun b21 => Entails.sepExists_right [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21] (Entails.pure_right rfl (Entails.refl _))

theorem save96 (S v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : BitVec 64) :
    ((S + 912#64) ↦₆₄ v0) ∗ ((S + 920#64) ↦₆₄ v1) ∗ ((S + 928#64) ↦₆₄ v2) ∗ ((S + 936#64) ↦₆₄ v3) ∗ ((S + 944#64) ↦₆₄ v4) ∗ ((S + 952#64) ↦₆₄ v5) ∗ ((S + 960#64) ↦₆₄ v6) ∗ ((S + 968#64) ↦₆₄ v7) ∗ ((S + 976#64) ↦₆₄ v8) ∗ ((S + 984#64) ↦₆₄ v9) ∗ ((S + 992#64) ↦₆₄ v10) ∗ ((S + 1000#64) ↦₆₄ v11) ⊢ memRegion (S + 912#64) 96 := by
  refine Entails.trans (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _) (pointsTo64_entails_memRegion _ _)))))))))))) ?_
  rw [memRegion_merge (S + 992#64) (S + 1000#64) 8 8 16 (by bv_omega) rfl (by decide),
    memRegion_merge (S + 984#64) (S + 992#64) 8 16 24 (by bv_omega) rfl (by decide),
    memRegion_merge (S + 976#64) (S + 984#64) 8 24 32 (by bv_omega) rfl (by decide),
    memRegion_merge (S + 968#64) (S + 976#64) 8 32 40 (by bv_omega) rfl (by decide),
    memRegion_merge (S + 960#64) (S + 968#64) 8 40 48 (by bv_omega) rfl (by decide),
    memRegion_merge (S + 952#64) (S + 960#64) 8 48 56 (by bv_omega) rfl (by decide),
    memRegion_merge (S + 944#64) (S + 952#64) 8 56 64 (by bv_omega) rfl (by decide),
    memRegion_merge (S + 936#64) (S + 944#64) 8 64 72 (by bv_omega) rfl (by decide),
    memRegion_merge (S + 928#64) (S + 936#64) 8 72 80 (by bv_omega) rfl (by decide),
    memRegion_merge (S + 920#64) (S + 928#64) 8 80 88 (by bv_omega) rfl (by decide),
    memRegion_merge (S + 912#64) (S + 920#64) 8 88 96 (by bv_omega) rfl (by decide)]
  exact Entails.refl _

theorem rep58 (S : BitVec 64) (R : SepProp) :
    (((S + 598#64) ↦ₛ List.replicate 58 0#8) ∗ R) =
      (((S + 598#64) ↦₈ 0#8) ∗ ((S + 599#64) ↦ₛ List.replicate 55 0#8) ∗ ((S + 654#64) ↦₁₆ 0#16) ∗ R) := by
  rw [show List.replicate 58 (0#8) = [0#8] ++ List.replicate 55 0#8 ++ unpack16 0#16 from rfl,
    pointsToBytes_append, pointsToBytes_append, pointsTo16_eq_pointsToBytes]
  simp only [List.length_append, List.length_singleton, List.length_replicate, pointsToBytes_cons,
    pointsToBytes_nil, sepConj_emp, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem buf_cells (S : BitVec 64) (ac bs : List (BitVec 8)) (hac : ac.length = 22)
    (hbs : bs.length = 2240) (R : SepProp) :
    (((S + 16#64) ↦ₛ (ac ++ vpre bs 35)) ∗ ((S + 598#64) ↦₈ 0x80#8) ∗
      ((S + 599#64) ↦ₛ List.replicate 55 0#8) ∗ ((S + 654#64) ↦₁₆ 0x3014#16) ∗ R) =
      (((S + 16#64) ↦ₛ buf ac bs) ∗ R) := by
  have hv := vpre_length bs hbs 35 (Nat.le_refl _)
  rw [pointsTo16_eq_pointsToBytes, show unpack16 0x3014#16 = [0x14#8, 0x30#8] from rfl]
  simp only [buf, pointsToBytes_append, List.length_append, hac, hv, List.length_singleton,
    List.length_replicate, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, Nat.reduceAdd,
    Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem take16 (out : BitVec 64) (t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 32) :
    (out ↦ₛ (digest [t0, t1, t2, t3, t4, t5, t6, t7]).take 16) =
      (out ↦ₛ [t0.extractLsb' 24 8, t0.extractLsb' 16 8, t0.extractLsb' 8 8, t0.extractLsb' 0 8,
        t1.extractLsb' 24 8, t1.extractLsb' 16 8, t1.extractLsb' 8 8, t1.extractLsb' 0 8,
        t2.extractLsb' 24 8, t2.extractLsb' 16 8, t2.extractLsb' 8 8, t2.extractLsb' 0 8,
        t3.extractLsb' 24 8, t3.extractLsb' 16 8, t3.extractLsb' 8 8, t3.extractLsb' 0 8]) := by
  rw [digest8]; rfl

end Harness.Sha2.ThashVals16
