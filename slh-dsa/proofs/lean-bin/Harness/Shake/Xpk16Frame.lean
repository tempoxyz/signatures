/-
`xmss_pk_from_sig::<16>`'s frame: the epilogue (`0x22cbb0`), the copy of the root to `out`
(`0x22cba0`), and the transition from the outer loop to the climb (`0x22c99c` to `0x22cb5c`).
-/
import Harness.Shake.Xpk16Climb
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16

namespace Harness.Shake.Xpk16

arm64_proof_prelude

/-- The epilogue: close the 928-byte frame, restore, return. -/
theorem pepi (s : State) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22cbb0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 928#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Saved (s.sp + 928#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F)) :
    SepWP Harness.Text.textProg x30 s
      (Saved (s.sp + 928#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) post := by
  have hcode := xpk16_hasCode
  have hS : Saved (s.sp + 928#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 =
      (((s.sp + 832#64) ↦₆₄ x29) ∗ ((s.sp + 840#64) ↦₆₄ x30) ∗ ((s.sp + 848#64) ↦₆₄ x28) ∗
       ((s.sp + 856#64) ↦₆₄ x27) ∗ ((s.sp + 864#64) ↦₆₄ x26) ∗ ((s.sp + 872#64) ↦₆₄ x25) ∗
       ((s.sp + 880#64) ↦₆₄ x24) ∗ ((s.sp + 888#64) ↦₆₄ x23) ∗ ((s.sp + 896#64) ↦₆₄ x22) ∗
       ((s.sp + 904#64) ↦₆₄ x21) ∗ ((s.sp + 912#64) ↦₆₄ x20) ∗ ((s.sp + 920#64) ↦₆₄ x19)) := by
    simp only [Saved, sepConj_assoc]
    rw [show s.sp + 928#64 - 96#64 = s.sp + 832#64 from by bv_omega,
      show s.sp + 928#64 - 88#64 = s.sp + 840#64 from by bv_omega,
      show s.sp + 928#64 - 80#64 = s.sp + 848#64 from by bv_omega,
      show s.sp + 928#64 - 72#64 = s.sp + 856#64 from by bv_omega,
      show s.sp + 928#64 - 64#64 = s.sp + 864#64 from by bv_omega,
      show s.sp + 928#64 - 56#64 = s.sp + 872#64 from by bv_omega,
      show s.sp + 928#64 - 48#64 = s.sp + 880#64 from by bv_omega,
      show s.sp + 928#64 - 40#64 = s.sp + 888#64 from by bv_omega,
      show s.sp + 928#64 - 32#64 = s.sp + 896#64 from by bv_omega,
      show s.sp + 928#64 - 24#64 = s.sp + 904#64 from by bv_omega,
      show s.sp + 928#64 - 16#64 = s.sp + 912#64 from by bv_omega,
      show s.sp + 928#64 - 8#64 = s.sp + 920#64 from by bv_omega]
  rw [hS]
  wp_sym_steps 8
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hS]; try ac_rfl
  all_goals simp [wp_norm, hrun]

set_option maxHeartbeats 16000000 in
/-- `0x22cba0`: the root copied to `out = [sp + 8]`, then the epilogue. -/
theorem xexit (hmc : MemcpyOk) (s : State) (out : BitVec 64) (node : List (BitVec 8))
    (hnode : node.length = 16) (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22cba0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 928#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Saved (s.sp + 928#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
        ((out ↦ₛ node) ∗ ((s.sp + 384#64) ↦ₛ node) ∗ ((s.sp + 8#64) ↦₆₄ out) ∗ F))) :
    SepWP Harness.Text.textProg x30 s
      (memRegion out 16 ∗ ((s.sp + 384#64) ↦ₛ node) ∗ ((s.sp + 8#64) ↦₆₄ out) ∗
       Saved (s.sp + 928#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F) post := by
  have hcode := xpk16_hasCode
  wp_sym_steps 4
  rw [← hnode]
  refine call_memcpy hmc _ out (s.sp + 384#64) node (by omega)
    (((s.sp + 8#64) ↦₆₄ out) ∗ Saved (s.sp + 928#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗ F)
    0x22cbb0#64 x30 post (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hnode]) ?_
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← hspf]
  refine sepWP_of_pre_eq ?_ (pepi sf x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
    ((out ↦ₛ node) ∗ ((sf.sp + 384#64) ↦ₛ node) ∗ ((sf.sp + 8#64) ↦₆₄ out) ∗ F) post hpcf hrunf half ?_)
  · ac_rfl
  intro s' hpc' hrun' hsp' e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 ev
  rw [hspf] at hsp' ⊢
  exact hnext s' hpc' hrun' hsp' e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 (ev.trans cv)

/-- The copy at `sp + 624` after the squeeze, as a 208-byte region. -/
theorem area624 (x c0 c1 v : BitVec 64) (t : List (BitVec 64)) (ht : t.length = 23) :
    ((x + 624#64) ↦₆₄ c0) ∗ ((x + 632#64) ↦₆₄ c1) ∗ ((x + 640#64) ↦₆₄* t) ∗
      ((x + 824#64) ↦₆₄ v) ⊢ memRegion (x + 624#64) 208 := by
  have e : ((x + 624#64) ↦₆₄ c0) ∗ ((x + 632#64) ↦₆₄ c1) ∗ ((x + 640#64) ↦₆₄* t) ∗
      ((x + 824#64) ↦₆₄ v) = ((x + 624#64) ↦ₛ unpackL ((c0 :: c1 :: t) ++ [v])) := by
    rw [← sponge_bytes _ _ (by simp [ht]) v, pointsToWords64_cons, pointsToWords64_cons]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [e]
  exact pointsToBytes_entails_memRegion_of_length (by simp [unpackL_length, ht])

theorem zero64_hbytes (a : BitVec 64) :
    (a ↦₆₄ 0#64) = ((a ↦₁₆ 0#16) ∗ ((a + 2#64) ↦₈ 0#8) ∗ ((a + 3#64) ↦₈ 0#8) ∗
      ((a + 4#64) ↦₈ 0#8) ∗ ((a + 5#64) ↦₈ 0#8) ∗ ((a + 6#64) ↦₈ 0#8) ∗ ((a + 7#64) ↦₈ 0#8)) := by
  rw [pointsTo64_eq_pointsToBytes, show unpack64 0#64 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8]
    from by decide, pointsTo16_split8 a 0#16]
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd,
    sepConj_assoc]
  rfl

set_option maxRecDepth 40000 in
set_option maxHeartbeats 64000000 in
/-- `0x22c99c` to the climb loop: `finish` of the public-key sponge, the node's bytes, the climb's
registers. -/
theorem pmid (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (k : Nat)
    (hk : k < 136) (sigp : BitVec 64) (siglen hp : Nat) (hsl575 : 575 < siglen)
    (hsl : siglen < 2 ^ 32) (hhp : hp < 2 ^ 28) (hp0 : 0 < hp)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c99c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22cb5c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 21#5) = 2#64 → s'.readReg64 (.gpr 27#5) = 0#64 →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 hp → s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 1 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((siglen - 560) / 16) →
      s'.readReg64 (.gpr 23#5) = sigp + 560#64 →
      KeepRegs [19#5, 20#5, 22#5, 26#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 384#64) ↦ₛ Sponge.finishRef A k 16) ∗ memRegion (s.sp + 624#64) 208 ∗
         ((s.sp + 160#64) ↦ₛ unpackL (A ++ [BitVec.ofNat 64 k])) ∗
         ((s.sp + 20#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
         ((s.sp + 56#64) ↦₆₄ sigp) ∗ TreeTyp ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 160#64) ↦₆₄* A) ∗ ((s.sp + 360#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       memRegion (s.sp + 624#64) 208 ∗ memRegion (s.sp + 384#64) 16 ∗
       ((s.sp + 20#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
       ((s.sp + 56#64) ↦₆₄ sigp) ∗ TreeTyp ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  have hkk : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  wp_reframe [memRegion (s.sp + 384#64) 16]
  refine sepWP_mem16 fun z0 z1 => ?_
  rw [show s.sp + 384#64 + 8#64 = s.sp + 392#64 from by bv_omega]
  refine sepWP_of_pre_eq ?_ (tfin hmc s A hA (BitVec.ofNat 64 k) (by rw [hkk]; exact hk) z0 z1
    (((s.sp + 20#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
     ((s.sp + 56#64) ↦₆₄ sigp) ∗ TreeTyp ∗ F) target post hpc hrun hal ?_)
  · rw [← sponge_bytes (s.sp + 160#64) A hA, show s.sp + 160#64 + 200#64 = s.sp + 360#64 from by bv_omega]
    ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 hk1
  rw [hkk]
  have hA2 : (Ref.keccakF (Sponge.pad A k)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA])
  obtain ⟨c0, c1, t, hlt⟩ : ∃ c0 c1 t, Ref.keccakF (Sponge.pad A k) = c0 :: c1 :: t := by
    match Ref.keccakF (Sponge.pad A k), hA2 with
    | c0 :: c1 :: t, _ => exact ⟨c0, c1, t, rfl⟩
  have ht23 : t.length = 23 := by rw [hlt] at hA2; simpa using hA2
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, zero64_hbytes (s.sp + 384#64),
    zero64_hbytes (s.sp + 392#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [← hsp1]
  refine sepWP_of_pre_eq ?_ (tout s1 c0 c1 hp (by omega) 0#16 0#16 0#8 0#8 0#8 0#8 0#8 0#8 0#8 0#8 0#8 0#8 0#8 0#8
    (((s1.sp + 640#64) ↦₆₄* t) ∗ ((s1.sp + 824#64) ↦₆₄ BitVec.ofNat 64 k) ∗
     ((s1.sp + 160#64) ↦ₛ unpackL (A ++ [BitVec.ofNat 64 k])) ∗
     ((s1.sp + 24#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗ ((s1.sp + 56#64) ↦₆₄ sigp) ∗
     TreeTyp ∗ rc ∗ stackFrameAt s1.sp 176 ∗ F) target post hpc1 hrun1 hal1 ?_)
  · ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 e10 hk2
  have hne : hp ≠ 0 := by omega
  simp only [hne, ite_false] at hpc2
  rw [← Climb16.fin16_bytes A k c0 c1 t hlt]
  wp_reframe [(s1.sp + 624#64) ↦₆₄ c0, (s1.sp + 632#64) ↦₆₄ c1, (s1.sp + 640#64) ↦₆₄* t,
    (s1.sp + 824#64) ↦₆₄ BitVec.ofNat 64 k]
  refine atom_weaken (area624 s1.sp c0 c1 (BitVec.ofNat 64 k) t ht23) ?_
  rw [← hsp2]
  refine sepWP_of_pre_eq ?_ (xinit s2 sigp siglen hp hsl575 hsl (by omega)
    (memRegion (s2.sp + 624#64) 208 ∗ ((s2.sp + 384#64) ↦ₛ Sponge.finishRef A k 16) ∗
     ((s2.sp + 160#64) ↦ₛ unpackL (A ++ [BitVec.ofNat 64 k])) ∗
     ((s2.sp + 20#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ rc ∗ stackFrameAt s2.sp 176 ∗ F)
    target post hpc2 hrun2 hal2 e10 ?_)
  · ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 e21 e27 e25 e28 e24 e23 hk3
  rw [hsp2, hsp1] at *
  refine sepWP_of_pre_eq ?_ (hnext s3 hpc3 hrun3 hal3 (hsp3.trans (hsp2.trans hsp1))
    e21 e27 e25 e28 e24 e23 ?_)
  · ac_rfl
  refine ⟨fun r hr => ?_, hk3.2.1.trans (hk2.2.1.trans hk1.2.1), hk3.2.2.trans (hk2.2.2.trans hk1.2.2)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h <;> subst h
    · exact (hk3.1 19#5 (by decide)).trans ((hk2.1 19#5 (by decide)).trans (hk1.1 19#5 (by decide)))
    · exact (hk3.1 20#5 (by decide)).trans ((hk2.1 20#5 (by decide)).trans (hk1.1 20#5 (by decide)))
    · exact (hk3.1 22#5 (by decide)).trans ((hk2.1 22#5 (by decide)).trans (hk1.1 22#5 (by decide)))
    · exact (hk3.1 26#5 (by decide)).trans ((hk2.1 26#5 (by decide)).trans (hk1.1 26#5 (by decide)))

end Harness.Shake.Xpk16
