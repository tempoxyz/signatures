/-
`fors_pk_from_sig::<32>`'s output (`0x2310fc` to `0x2311bc`): `finish` over the roots sponge, the
32-byte squeeze into `sp + 0x1a0`, and the copy to `out`.
-/
import Harness.Shake.Fpk32Trees
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start16 Harness.Shake.Xmss16

namespace Harness.Shake.Fpk32

arm64_proof_prelude

set_option maxHeartbeats 64000000 in
/-- `0x231154` from a zeroed buffer, the 32 squeezed bytes as a block. -/
theorem sqfZ (s : State) (p l0 l1 l2 l3 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231154#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hp : s.readReg64 (.gpr 19#5) = p)
    (hnext : ∀ s' : State, s'.pc = 0x2311ac#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs [19#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((p ↦₆₄ l0) ∗ ((p + 8#64) ↦₆₄ l1) ∗ ((p + 16#64) ↦₆₄ l2) ∗ ((p + 24#64) ↦₆₄ l3)) ∗
         ((s.sp + 416#64) ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((p ↦₆₄ l0) ∗ ((p + 8#64) ↦₆₄ l1) ∗ ((p + 16#64) ↦₆₄ l2) ∗ ((p + 24#64) ↦₆₄ l3)) ∗
       ((s.sp + 416#64) ↦₆₄ 0#64) ∗ ((s.sp + 424#64) ↦₆₄ 0#64) ∗ ((s.sp + 432#64) ↦₆₄ 0#64) ∗
       ((s.sp + 440#64) ↦₆₄ 0#64) ∗ F) post := by
  rw [Thash32.tword (s.sp + 416#64) 0#64, Thash32.tword (s.sp + 424#64) 0#64,
    Thash32.tword (s.sp + 432#64) 0#64, Thash32.tword (s.sp + 440#64) 0#64]
  refine sepWP_of_pre_eq ?_ (sqf s p l0 l1 l2 l3 ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8)
    F target post hpc hrun hal hp ?_)
  · simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  intro s' d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 hpc' hrun' hal' hsp' hk'
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp' hk')
  rw [words4R, Thash32.tword (s.sp + 416#64) l0, Thash32.tword (s.sp + 416#64 + 8#64) l1,
    Thash32.tword (s.sp + 416#64 + 16#64) l2, Thash32.tword (s.sp + 416#64 + 24#64) l3]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- `0x2310fc` to the epilogue: `out = finish(roots sponge)`, 32 bytes. -/
theorem fin_out (hmc : MemcpyOk) (s : State) (out : BitVec 64) (L : Sponge.Lanes)
    (hL : L.length = 25) (k : Nat) (hk : k < 136) (z0 z1 : BitVec 128)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2310fc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x2311bc#64 → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        ((out ↦ₛ Sponge.finishRef L k 32) ∗ memRegion (s.sp + 112#64) 208 ∗
         memRegion (s.sp + 624#64) 208 ∗ ((s.sp + 416#64) ↦ₛ Sponge.finishRef L k 32) ∗
         ((s.sp + 16#64) ↦₆₄ out) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 32 ∗ ((s.sp + 112#64) ↦₆₄* L) ∗ ((s.sp + 312#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       memRegion (s.sp + 624#64) 208 ∗ ((s.sp + 416#64) ↦₁₂₈ z0) ∗ ((s.sp + 432#64) ↦₁₂₈ z1) ∗
       ((s.sp + 16#64) ↦₆₄ out) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := fpk32_hasCode
  have hkk : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine sepWP_of_pre_eq ?_ (ffinF hmc s L hL (BitVec.ofNat 64 k) (by rw [hkk]; exact hk) z0 z1
    (memRegion out 32 ∗ ((s.sp + 16#64) ↦₆₄ out) ∗ F) target post hpc hrun hal ?_)
  · rw [← sponge_bytes (s.sp + 112#64) L hL, BitVec.add_assoc]; simp only [BitVec.reduceAdd]; ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 h19 hk1
  rw [hkk]
  have hA3 : (Ref.keccakF (Sponge.pad L k)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hL])
  obtain ⟨l0, l1, l2, l3, t, hlt⟩ : ∃ l0 l1 l2 l3 t, Ref.keccakF (Sponge.pad L k) = l0 :: l1 :: l2 :: l3 :: t := by
    match Ref.keccakF (Sponge.pad L k), hA3 with
    | l0 :: l1 :: l2 :: l3 :: t, _ => exact ⟨l0, l1, l2, l3, t, rfl⟩
  have ht21 : t.length = 21 := by rw [hlt] at hA3; simpa using hA3
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  rw [← hsp1] at h19
  refine sepWP_of_pre_eq ?_ (sqfZ s1 (s1.sp + 624#64) l0 l1 l2 l3
    (((s.sp + 656#64) ↦₆₄* t) ∗ ((s.sp + 824#64) ↦₆₄ BitVec.ofNat 64 k) ∗
      ((s.sp + 112#64) ↦ₛ unpackL (L ++ [BitVec.ofNat 64 k])) ∗ rc ∗ stackFrameAt s.sp 176 ∗
      memRegion out 32 ∗ ((s.sp + 16#64) ↦₆₄ out) ∗ F) target post hpc1 hrun1 hal1 h19 ?_)
  · rw [hsp1]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 hk2
  have hs2 : s2.sp = s.sp := hsp2.trans hsp1
  have hb : (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3).length = 32 := by
    simp [unpack64]
  rw [show memRegion out 32 = memRegion out (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3).length
    from by rw [hb], hsp1]
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpy hmc _ out (s.sp + 416#64) (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3) (by rw [hb]; omega)
    (((s.sp + 624#64) ↦₆₄ l0) ∗ ((s.sp + 624#64 + 8#64) ↦₆₄ l1) ∗ ((s.sp + 624#64 + 16#64) ↦₆₄ l2) ∗
      ((s.sp + 624#64 + 24#64) ↦₆₄ l3) ∗ ((s.sp + 656#64) ↦₆₄* t) ∗
      ((s.sp + 824#64) ↦₆₄ BitVec.ofNat 64 k) ∗
      ((s.sp + 112#64) ↦ₛ unpackL (L ++ [BitVec.ofNat 64 k])) ∗ rc ∗ stackFrameAt s.sp 176 ∗
      ((s.sp + 16#64) ↦₆₄ out) ∗ F) 0x2311bc#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [hb]; (try simp only [hsp1, hs2]); ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm] using hal2
  · simp [wp_norm]
  · simp [wp_norm, hs2]
  · simp [wp_norm]
  · simp [wp_norm, hb]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf cv
  have hsf : sf.sp = s.sp := by rw [hspf, hs2]
  refine SepWP.weaken_pre ?_ (hnext sf hpcf hrunf half hsf (by rw [cv, hk2.2.2, hk1.2.2]))
  rw [fin32_bytes L k l0 l1 l2 l3 t hlt]
  have hv : (unpackL (L ++ [BitVec.ofNat 64 k])).length = 208 := by simp [unpackL_length, hL]
  refine Entails.trans (Entails.of_eq (?_ : _ =
    ((((s.sp + 624#64) ↦₆₄ l0) ∗ ((s.sp + 624#64 + 8#64) ↦₆₄ l1) ∗ ((s.sp + 624#64 + 16#64) ↦₆₄ l2) ∗
      ((s.sp + 624#64 + 24#64) ↦₆₄ l3) ∗
      ((s.sp + 656#64) ↦₆₄* t) ∗ ((s.sp + 824#64) ↦₆₄ BitVec.ofNat 64 k)) ∗
     ((s.sp + 112#64) ↦ₛ unpackL (L ++ [BitVec.ofNat 64 k])) ∗
     ((out ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3)) ∗
      ((s.sp + 416#64) ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3)) ∗
      ((s.sp + 16#64) ↦₆₄ out) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F))))
    (Entails.trans (sepConj_mono_left (area624 s.sp l0 l1 l2 l3 _ t ht21))
      (Entails.trans (sepConj_mono_right (sepConj_mono_left
        (pointsToBytes_entails_memRegion_of_length hv))) (Entails.of_eq ?_)))
  · ac_rfl
  · ac_rfl

end Harness.Shake.Fpk32



