/-
`fors_pk_from_sig::<24>`'s climb loop (`0x22e360`): one level of a FORS authentication path per
pass: the path block gathered into `sp + 336`, the pair address at `sp + 360`, then the inlined
`thash` (`start::<24>`, two 24-byte absorbs in the order the index bit gives, `finish` into
`sp + 808`) and the new node copied back to `sp + 312`.
-/
import Harness.Shake.Fpk24Fin
import Harness.Shake.Climb24
import Harness.Shake.Xpk24Load
import Harness.Shake.Xmss16Wots
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start24
open Harness.Shake.Xmss16 (Cells cells_at at_mem sepWP_mem28)

namespace Harness.Shake.Fpk24

arm64_proof_prelude

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
theorem chead (s : State) (sigp tree o0 z0 z1 z2 : BitVec 64) (layer typ kp o1 o2 o3 o4 o5 : BitVec 32)
    (b j ti siglen : Nat) (hbnd : 24 * (b + j) + 24 ≤ siglen) (hsl : siglen < 2 ^ 32)
    (hti : ti < 2 ^ 32) (hj : j + 1 < 2 ^ 32)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e360#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 j)
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 ti)
    (hnext : ∀ s1 : State, s1.pc = (if ti % 2 = 1 then 0x22e50c#64 else 0x22e4a0#64) →
      s1.status = .Running → s1.spAligned = true → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp + 392#64 → s1.readReg64 (.gpr 2#5) = s.sp + 360#64 →
      s1.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (j + 1) →
      s1.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5] s s1 →
      SepWP Harness.Text.textProg target s1
        (((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 b) ∗ ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
         ((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 72#64) ↦₆₄ tree) ∗ ((s.sp + 68#64) ↦₃₂ layer) ∗
         ((s.sp + 60#64) ↦₃₂ typ) ∗ ((s.sp + 64#64) ↦₃₂ kp) ∗
         ((s.sp + 336#64) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15,
            d16, d17, d18, d19, d20, d21, d22, d23]) ∗
         At (s.sp + 360#64) layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗
         ((sigp + BitVec.ofNat 64 (24 * (b + j))) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11,
            d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 b) ∗ ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
       ((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 72#64) ↦₆₄ tree) ∗ ((s.sp + 68#64) ↦₃₂ layer) ∗
       ((s.sp + 60#64) ↦₃₂ typ) ∗ ((s.sp + 64#64) ↦₃₂ kp) ∗
       ((s.sp + 336#64) ↦₆₄ z0) ∗ ((s.sp + 344#64) ↦₆₄ z1) ∗ ((s.sp + 352#64) ↦₆₄ z2) ∗
       Cells (s.sp + 360#64) o0 o1 o2 o3 o4 o5 ∗
       ((sigp + BitVec.ofNat 64 (24 * (b + j))) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11,
          d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) ∗ F) post := by
  have hcode := fpk24_hasCode
  rw [Xpk24.bytes24]
  simp only [Cells, BitVec.add_assoc, BitVec.reduceAdd]
  have hx8 : (BitVec.ofNat 64 b + BitVec.ofNat 64 j + (BitVec.ofNat 64 b + BitVec.ofNat 64 j) <<< 1) <<< 3 =
      BitVec.ofNat 64 (24 * (b + j)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  wp_sym_steps 5
  simp only [hx8]
  have hlo : (BitVec.ofNat 64 siglen).ult (BitVec.ofNat 64 (24 * (b + j)) + 24#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  wp_sym_steps 3
  wp_sym_steps 72
  have htr : BitVec.truncate 32 (BitVec.ofNat 64 j + 1#64) = BitVec.ofNat 32 (j + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat]; omega
  rw [htr, Climb16.lsr1_64 ti hti, Climb16.lsr1_32 ti hti, Climb16.lsb0,
    pointsTo64_eq_pointsToBytes (s.sp + 336#64), Climb24.gather_lo,
    pointsTo64_eq_pointsToBytes (s.sp + 344#64), Climb24.gather_lo,
    pointsTo64_eq_pointsToBytes (s.sp + 352#64), Climb24.gather_hi]
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_ (by simp [wp_norm]) ?_)
  · rw [← cells_at, Climb24.split24 (s.sp + 336#64), Xpk24.bytes24]
    simp only [Cells, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  · by_cases h : ti % 2 = 1 <;> simp [wp_norm, h]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq; simp
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

/-- What the pair hash carries besides the output buffer, the node and the path block. -/
abbrev PairG (sp seedp : BitVec 64) (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp w2 w3 : BitVec 32) (F : SepProp) : SepProp :=
  ((sp + 96#64) ↦₆₄ seedp) ∗ (seedp ↦ₛ seed) ∗ At (sp + 360#64) layer tree typ kp w2 w3 ∗
  memRegion (sp + 392#64) 208 ∗ memRegion (sp + 600#64) 208 ∗ Tables ∗ rc ∗ stackFrameAt sp 512 ∗ F

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- The even pair hash (`0x22e4a0`): `start::<24>`, absorb node then auth,
`finish` into `sp + 808`. -/
theorem ceven (hmc : MemcpyOk) (hst : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (s : State) (seedp : BitVec 64) (seed node auth : List (BitVec 8)) (hseed : seed.length = 24)
    (hnode : node.length = 24) (hauth : auth.length = 24)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e4a0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 392#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 360#64)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 336#64) (h22 : s.readReg64 (.gpr 22#5) = s.sp + 312#64)
    (h24 : s.readReg64 (.gpr 24#5) = s.sp + 392#64) (h21 : s.readReg64 (.gpr 21#5) = s.sp + 808#64)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 600#64)
    (hnext : ∀ s' : State, s'.pc = 0x22e33c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegsV KC s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 808#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++
            (node ++ auth)) 24) ∗
         ((s.sp + 312#64) ↦ₛ node) ∗ ((s.sp + 336#64) ↦ₛ auth) ∗
         PairG s.sp seedp seed layer tree typ kp w2 w3 F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 808#64) 24 ∗ ((s.sp + 312#64) ↦ₛ node) ∗ ((s.sp + 336#64) ↦ₛ auth) ∗
        PairG s.sp seedp seed layer tree typ kp w2 w3 F) post := by
  have hcode := fpk24_hasCode
  simp only [PairG]
  wp_sym_steps 2
  refine sepWP_of_pre_eq ?_ (Thash24.call_start hst _ (s.sp + 392#64) seedp (s.sp + 360#64)
    seed hseed layer tree typ kp w2 w3
    (memRegion (s.sp + 808#64) 24 ∗ ((s.sp + 312#64) ↦ₛ node) ∗ ((s.sp + 336#64) ↦ₛ auth) ∗
      ((s.sp + 96#64) ↦₆₄ seedp) ∗ memRegion (s.sp + 600#64) 208 ∗ F)
    0x22e4a8#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact hal
  · simp [wp_norm]
  · simp [wp_norm, hx0]
  · simp [wp_norm]
  · simp [wp_norm, hx2]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  have hsw : ∀ v1 v2 : BitVec 64, (((s.writeReg64 (Reg.gpr 1#5) v1).writeReg64 (Reg.gpr 30#5) v2).setPC
      0x22e8e8#64).sp = sf.sp := by intro v1 v2; simp [wp_norm, hspf]
  rw [hsw]
  rw [← hspf, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split sf.sp 176 336]
  have e592 : sf.sp + 392#64 + 200#64 = sf.sp + 592#64 := by bv_omega
  rw [e592]
  wp_sym_steps 3
  have hA0 := result_length seed layer tree typ kp w2 w3
  have hk0 : (result seed layer tree typ kp w2 w3).2 < 136 := Sponge.absorbL_pos _ _ (by decide)
  refine sepWP_of_pre_eq ?_ (ea_loop node hnode 23 _ (sf.sp + 392#64) (sf.sp + 312#64)
    (result seed layer tree typ kp w2 w3).1 (result seed layer tree typ kp w2 w3).2 0
    (((sf.sp + 336#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ At (sf.sp + 360#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 96#64) ↦₆₄ seedp) ∗
      memRegion (sf.sp + 600#64) 208 ∗ memRegion (sf.sp + 808#64) 24 ∗ F)
    _ _ hA0 hk0 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_ea, wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; rw [c22, h22, hspf]
  · simp only [wp_norm]; rw [c24, h24, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hx82 hx222 hx242 hk2
  simp only [wp_norm, List.drop_zero] at hsp2 hx82
  simp only [List.drop_zero]
  generalize hres : result seed layer tree typ kp w2 w3 = res at *
  generalize hf1 : Sponge.absorbL (res.1, res.2) node = f1 at *
  simp only [Prod.eta] at hf1
  have hA1 : f1.1.length = 25 := by rw [← hf1]; exact Sponge.absorbL_length _ _ hA0
  have hk1 : f1.2 < 136 := by rw [← hf1]; exact Sponge.absorbL_pos _ _ hk0
  wp_sym_steps 2
  refine sepWP_of_pre_eq ?_ (eb_loop auth hauth 23 _ (sf.sp + 392#64) (sf.sp + 336#64) f1.1 f1.2 0
    (((sf.sp + 312#64) ↦ₛ node) ∗ (seedp ↦ₛ seed) ∗ At (sf.sp + 360#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 96#64) ↦₆₄ seedp) ∗
      memRegion (sf.sp + 600#64) 208 ∗ memRegion (sf.sp + 808#64) 24 ∗ F)
    _ _ hA1 hk1 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_ea, Inv_eb, wp_norm]; rw [hsp2]; ac_rfl
  · simp [wp_norm, hsp2]
  · simp [wp_norm]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm] using hal2
  · simp [wp_norm, hx82]
  · simp [wp_norm]
  · simp only [wp_norm]; rw [hk2.1 20#5 (by decide)]; simp only [wp_norm]; rw [c20, h20, hspf]
  · simp only [wp_norm]; rw [hx242]
  intro s3 hpc3 hrun3 hal3 hsp3 hx83 hx203 hx243 hk3
  simp only [wp_norm, List.drop_zero] at hsp3 hx83 hx203 hx243
  simp only [List.drop_zero]
  generalize hf2 : Sponge.absorbL (f1.1, f1.2) auth = f2 at *
  simp only [Prod.eta] at hf2
  have hA2 : f2.1.length = 25 := by rw [← hf2]; exact Sponge.absorbL_length _ _ hA1
  have hfp2 : f2.2 < 136 := by rw [← hf2]; exact Sponge.absorbL_pos _ _ hk1
  have hs3 : s3.sp = sf.sp := by rw [hsp3, hsp2]
  have h28' : s3.readReg64 (.gpr 28#5) = s3.sp + 600#64 := by
    rw [hk3.1 28#5 (by decide)]; simp only [wp_norm]; rw [hk2.1 28#5 (by decide)]; simp only [wp_norm]
    rw [c28, h28, hs3, hspf]
  have h21' : s3.readReg64 (.gpr 21#5) = s3.sp + 808#64 := by
    rw [hk3.1 21#5 (by decide)]; simp only [wp_norm]; rw [hk2.1 21#5 (by decide)]; simp only [wp_norm]
    rw [c21, h21, hs3, hspf]
  refine sepWP_of_pre_eq ?_ (pairA hmc s3 f2.1 hA2 f2.2 hfp2
    (((sf.sp + 312#64) ↦ₛ node) ∗ ((sf.sp + 336#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗
      At (sf.sp + 360#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 96#64) ↦₆₄ seedp) ∗ F)
    target post hpc3 hrun3 hal3 h28' h21' ?_)
  · simp only [Inv_eb, wp_norm]
    rw [hs3, hsp2]; try rw [e592]
    ac_rfl
  intro s4 hpc4 hrun4 hal4 hsp4 hk4
  have hr : ∀ r ∈ [19#5, 21#5, 23#5, 25#5, 26#5, 27#5, 28#5],
      s4.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h <;> subst h <;>
      (rw [hk4.1 _ (by decide), hk3.1 _ (by decide)]; simp only [wp_norm];
       rw [hk2.1 _ (by decide)]; simp only [wp_norm]; assumption)
  have hkeep : KeepRegsV KC s s4 := by
    refine ⟨fun r hr' => ?_, trivial, ?_⟩
    · simp only [KC, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with h | h | h | h | h | h | h | h | h | h <;> subst h
      · exact hr _ (by decide)
      · rw [hk4.1 _ (by decide), hx203, h20, hspf]
      · exact hr _ (by decide)
      · rw [hk4.1 _ (by decide), hk3.1 _ (by decide)]; simp only [wp_norm]
        rw [hx222, h22, hspf]
      · exact hr _ (by decide)
      · rw [hk4.1 _ (by decide), hx243, h24, hspf]
      · exact hr _ (by decide)
      · exact hr _ (by decide)
      · exact hr _ (by decide)
      · exact hr _ (by decide)
    · rw [hk4.2.2, hk3.2.2]; simp only [wp_norm]; rw [hk2.2.2]; simp only [wp_norm]
      exact cv
  have hbytes : Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ (node ++ auth)) 24 =
      Sponge.finishRef f2.1 f2.2 24 := by
    have hr0 : Sponge.absorbL (Sponge.zeroLanes, 0) (seed ++ (toSpec layer tree typ kp w2 w3).bytes) =
      res := hres
    rw [Sponge.shake256_eq, Sponge.absorbL_append, Sponge.absorbL_append, hr0, hf1, hf2]
  refine sepWP_of_pre_eq ?_ (hnext s4 hpc4 hrun4 hal4 (by rw [hsp4, hs3, hspf]) hkeep)
  simp only [PairG]
  rw [hbytes, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split s.sp 176 336, ← hspf, hs3]
  ac_rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- The odd pair hash (`0x22e50c`): `start::<24>`, absorb auth then node,
`finish` into `sp + 808`. -/
theorem codd (hmc : MemcpyOk) (hst : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (s : State) (seedp : BitVec 64) (seed node auth : List (BitVec 8)) (hseed : seed.length = 24)
    (hnode : node.length = 24) (hauth : auth.length = 24)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e50c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 392#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 360#64)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 336#64) (h22 : s.readReg64 (.gpr 22#5) = s.sp + 312#64)
    (h24 : s.readReg64 (.gpr 24#5) = s.sp + 392#64) (h21 : s.readReg64 (.gpr 21#5) = s.sp + 808#64)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 600#64)
    (hnext : ∀ s' : State, s'.pc = 0x22e33c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegsV KC s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 808#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++
            (auth ++ node)) 24) ∗
         ((s.sp + 312#64) ↦ₛ node) ∗ ((s.sp + 336#64) ↦ₛ auth) ∗
         PairG s.sp seedp seed layer tree typ kp w2 w3 F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 808#64) 24 ∗ ((s.sp + 312#64) ↦ₛ node) ∗ ((s.sp + 336#64) ↦ₛ auth) ∗
        PairG s.sp seedp seed layer tree typ kp w2 w3 F) post := by
  have hcode := fpk24_hasCode
  simp only [PairG]
  wp_sym_steps 2
  refine sepWP_of_pre_eq ?_ (Thash24.call_start hst _ (s.sp + 392#64) seedp (s.sp + 360#64)
    seed hseed layer tree typ kp w2 w3
    (memRegion (s.sp + 808#64) 24 ∗ ((s.sp + 312#64) ↦ₛ node) ∗ ((s.sp + 336#64) ↦ₛ auth) ∗
      ((s.sp + 96#64) ↦₆₄ seedp) ∗ memRegion (s.sp + 600#64) 208 ∗ F)
    0x22e514#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact hal
  · simp [wp_norm]
  · simp [wp_norm, hx0]
  · simp [wp_norm]
  · simp [wp_norm, hx2]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  have hsw : ∀ v1 v2 : BitVec 64, (((s.writeReg64 (Reg.gpr 1#5) v1).writeReg64 (Reg.gpr 30#5) v2).setPC
      0x22e8e8#64).sp = sf.sp := by intro v1 v2; simp [wp_norm, hspf]
  rw [hsw]
  rw [← hspf, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split sf.sp 176 336]
  have e592 : sf.sp + 392#64 + 200#64 = sf.sp + 592#64 := by bv_omega
  rw [e592]
  wp_sym_steps 3
  have hA0 := result_length seed layer tree typ kp w2 w3
  have hk0 : (result seed layer tree typ kp w2 w3).2 < 136 := Sponge.absorbL_pos _ _ (by decide)
  refine sepWP_of_pre_eq ?_ (oa_loop auth hauth 23 _ (sf.sp + 392#64) (sf.sp + 336#64)
    (result seed layer tree typ kp w2 w3).1 (result seed layer tree typ kp w2 w3).2 0
    (((sf.sp + 312#64) ↦ₛ node) ∗ (seedp ↦ₛ seed) ∗ At (sf.sp + 360#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 96#64) ↦₆₄ seedp) ∗
      memRegion (sf.sp + 600#64) 208 ∗ memRegion (sf.sp + 808#64) 24 ∗ F)
    _ _ hA0 hk0 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_oa, wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; rw [c20, h20, hspf]
  · simp only [wp_norm]; rw [c24, h24, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hx82 hx202 hx242 hk2
  simp only [wp_norm, List.drop_zero] at hsp2 hx82
  simp only [List.drop_zero]
  generalize hres : result seed layer tree typ kp w2 w3 = res at *
  generalize hf1 : Sponge.absorbL (res.1, res.2) auth = f1 at *
  simp only [Prod.eta] at hf1
  have hA1 : f1.1.length = 25 := by rw [← hf1]; exact Sponge.absorbL_length _ _ hA0
  have hk1 : f1.2 < 136 := by rw [← hf1]; exact Sponge.absorbL_pos _ _ hk0
  wp_sym_steps 2
  refine sepWP_of_pre_eq ?_ (ob_loop node hnode 23 _ (sf.sp + 392#64) (sf.sp + 312#64) f1.1 f1.2 0
    (((sf.sp + 336#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ At (sf.sp + 360#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 96#64) ↦₆₄ seedp) ∗
      memRegion (sf.sp + 600#64) 208 ∗ memRegion (sf.sp + 808#64) 24 ∗ F)
    _ _ hA1 hk1 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_oa, Inv_ob, wp_norm]; rw [hsp2]; ac_rfl
  · simp [wp_norm, hsp2]
  · simp [wp_norm]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm] using hal2
  · simp [wp_norm, hx82]
  · simp [wp_norm]
  · simp only [wp_norm]; rw [hk2.1 22#5 (by decide)]; simp only [wp_norm]; rw [c22, h22, hspf]
  · simp only [wp_norm]; rw [hx242]
  intro s3 hpc3 hrun3 hal3 hsp3 hx83 hx223 hx243 hk3
  simp only [wp_norm, List.drop_zero] at hsp3 hx83 hx223 hx243
  simp only [List.drop_zero]
  generalize hf2 : Sponge.absorbL (f1.1, f1.2) node = f2 at *
  simp only [Prod.eta] at hf2
  have hA2 : f2.1.length = 25 := by rw [← hf2]; exact Sponge.absorbL_length _ _ hA1
  have hfp2 : f2.2 < 136 := by rw [← hf2]; exact Sponge.absorbL_pos _ _ hk1
  have hs3 : s3.sp = sf.sp := by rw [hsp3, hsp2]
  have h28' : s3.readReg64 (.gpr 28#5) = s3.sp + 600#64 := by
    rw [hk3.1 28#5 (by decide)]; simp only [wp_norm]; rw [hk2.1 28#5 (by decide)]; simp only [wp_norm]
    rw [c28, h28, hs3, hspf]
  have h21' : s3.readReg64 (.gpr 21#5) = s3.sp + 808#64 := by
    rw [hk3.1 21#5 (by decide)]; simp only [wp_norm]; rw [hk2.1 21#5 (by decide)]; simp only [wp_norm]
    rw [c21, h21, hs3, hspf]
  refine sepWP_of_pre_eq ?_ (pairB hmc s3 f2.1 hA2 f2.2 hfp2
    (((sf.sp + 312#64) ↦ₛ node) ∗ ((sf.sp + 336#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗
      At (sf.sp + 360#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 96#64) ↦₆₄ seedp) ∗ F)
    target post hpc3 hrun3 hal3 h28' h21' ?_)
  · simp only [Inv_ob, wp_norm]
    rw [hs3, hsp2]; try rw [e592]
    ac_rfl
  intro s4 hpc4 hrun4 hal4 hsp4 hk4
  have hr : ∀ r ∈ [19#5, 21#5, 23#5, 25#5, 26#5, 27#5, 28#5],
      s4.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h <;> subst h <;>
      (rw [hk4.1 _ (by decide), hk3.1 _ (by decide)]; simp only [wp_norm];
       rw [hk2.1 _ (by decide)]; simp only [wp_norm]; assumption)
  have hkeep : KeepRegsV KC s s4 := by
    refine ⟨fun r hr' => ?_, trivial, ?_⟩
    · simp only [KC, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with h | h | h | h | h | h | h | h | h | h <;> subst h
      · exact hr _ (by decide)
      · rw [hk4.1 _ (by decide), hk3.1 _ (by decide)]; simp only [wp_norm]
        rw [hx202, h20, hspf]
      · exact hr _ (by decide)
      · rw [hk4.1 _ (by decide), hx223, h22, hspf]
      · exact hr _ (by decide)
      · rw [hk4.1 _ (by decide), hx243, h24, hspf]
      · exact hr _ (by decide)
      · exact hr _ (by decide)
      · exact hr _ (by decide)
      · exact hr _ (by decide)
    · rw [hk4.2.2, hk3.2.2]; simp only [wp_norm]; rw [hk2.2.2]; simp only [wp_norm]
      exact cv
  have hbytes : Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ (auth ++ node)) 24 =
      Sponge.finishRef f2.1 f2.2 24 := by
    have hr0 : Sponge.absorbL (Sponge.zeroLanes, 0) (seed ++ (toSpec layer tree typ kp w2 w3).bytes) =
      res := hres
    rw [Sponge.shake256_eq, Sponge.absorbL_append, Sponge.absorbL_append, hr0, hf1, hf2]
  refine sepWP_of_pre_eq ?_ (hnext s4 hpc4 hrun4 hal4 (by rw [hsp4, hs3, hspf]) hkeep)
  simp only [PairG]
  rw [hbytes, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split s.sp 176 336, ← hspf, hs3]
  ac_rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22e33c`: the new node copied from `sp + 808` back to `sp + 312`, the index halved into
`x29`, and the loop test against the height at `sp + 40`. -/
theorem ctail (s : State) (out node : List (BitVec 8)) (hout : out.length = 24)
    (hnode : node.length = 24) (a : BitVec 64) (j ti : Nat) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e33c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (j + 1))
    (h26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (ti / 2))
    (hnext : ∀ s' : State,
      s'.pc = (if BitVec.ofNat 64 (j + 1) = a then 0x22e788#64 else 0x22e360#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegsV KC s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 808#64) ↦ₛ out) ∗ ((s.sp + 312#64) ↦ₛ out) ∗ ((s.sp + 40#64) ↦₆₄ a) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 808#64) ↦ₛ out) ∗ ((s.sp + 312#64) ↦ₛ node) ∗ ((s.sp + 40#64) ↦₆₄ a) ∗ F) post := by
  have hcode := fpk24_hasCode
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, rfl⟩ := Climb24.len24 out hout
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, rfl⟩ := Climb24.len24 node hnode
  rw [Climb24.split24 (s.sp + 808#64), Climb24.split24 (s.sp + 312#64), pointsToBytes8_eq_pointsTo64,
    pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
    pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 9
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) ?_ ?_)
  · rw [Climb24.split24 (s.sp + 808#64), Climb24.split24 (s.sp + 312#64), pointsToBytes8_eq_pointsTo64,
      pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
      pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  · by_cases h : BitVec.ofNat 64 (j + 1) = a <;> simp [wp_norm, h]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq; simp; omega
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KC, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

/-- What a climb pass keeps. -/
abbrev KS : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5]

/-- The climb's memory at `0x22e360`: the signature fields, the node, the previous path block,
the squeeze buffer, and the pair hash's frame. -/
abbrev CInv (sp sigp seedp a : BitVec 64) (sig seed : List (BitVec 8)) (b : Nat) (tree : BitVec 64)
    (layer typ kp : BitVec 32) (node junk : List (BitVec 8)) (l : BitVec 32) (t : BitVec 64)
    (ty k w2 w3 : BitVec 32) (F : SepProp) : SepProp :=
  ((sp + 48#64) ↦₆₄ BitVec.ofNat 64 b) ∗ ((sp + 88#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
  ((sp + 80#64) ↦₆₄ sigp) ∗ ((sp + 72#64) ↦₆₄ tree) ∗ ((sp + 68#64) ↦₃₂ layer) ∗
  ((sp + 60#64) ↦₃₂ typ) ∗ ((sp + 64#64) ↦₃₂ kp) ∗ ((sp + 40#64) ↦₆₄ a) ∗
  ((sp + 312#64) ↦ₛ node) ∗ ((sp + 336#64) ↦ₛ junk) ∗ memRegion (sp + 808#64) 24 ∗ (sigp ↦ₛ sig) ∗
  PairG sp seedp seed l t ty k w2 w3 F

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- One climb pass: level `j` of the path, block read from `sig` at `24·b + 24·j`. -/
theorem cstep (hmc : MemcpyOk) (hst : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (s : State) (sigp seedp a tree : BitVec 64) (sig seed node junk : List (BitVec 8))
    (hseed : seed.length = 24) (hnode : node.length = 24) (hjunk : junk.length = 24)
    (layer typ kp : BitVec 32) (l0 : BitVec 32) (t0 : BitVec 64) (ty0 k0 h0 i0 : BitVec 32)
    (b j ti : Nat) (hbnd : 24 * b + 24 * j + 24 ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (hti : ti < 2 ^ 32) (hj : j + 1 < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e360#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 j)
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 ti)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 336#64) (h22 : s.readReg64 (.gpr 22#5) = s.sp + 312#64)
    (h24 : s.readReg64 (.gpr 24#5) = s.sp + 392#64) (h21 : s.readReg64 (.gpr 21#5) = s.sp + 808#64)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 600#64)
    (hnext : ∀ s' : State,
      s'.pc = (if BitVec.ofNat 64 (j + 1) = a then 0x22e788#64 else 0x22e360#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (j + 1) →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegsV KS s s' →
      SepWP Harness.Text.textProg target s'
        (CInv s.sp sigp seedp a sig seed b tree layer typ kp
          (Climb24.up seed layer tree typ kp j ti node
            (ProofLib.ByteSlice.slice sig (24 * b + 24 * j) 24))
          (ProofLib.ByteSlice.slice sig (24 * b + 24 * j) 24)
          layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) F) post) :
    SepWP Harness.Text.textProg target s
      (CInv s.sp sigp seedp a sig seed b tree layer typ kp node junk l0 t0 ty0 k0 h0 i0 F) post := by
  have hblk : 24 * b + 24 * j = 24 * (b + j) := by omega
  rw [hblk] at hnext
  have hauth := ProofLib.ByteSlice.slice_length sig (24 * (b + j)) 24 (by omega)
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, hd⟩ := Climb24.len24 _ hauth
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, z22, z23, rfl⟩ := Climb24.len24 junk hjunk
  simp only [CInv, PairG]
  rw [pointsToBytes_focus sigp sig (24 * (b + j)) 24 (by omega), hd, Climb24.split24 (s.sp + 336#64),
    pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64, ← cells_at]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine sepWP_of_pre_eq ?_ (chead s sigp tree t0 (z7 ++ z6 ++ z5 ++ z4 ++ z3 ++ z2 ++ z1 ++ z0) (z15 ++ z14 ++ z13 ++ z12 ++ z11 ++ z10 ++ z9 ++ z8) (z23 ++ z22 ++ z21 ++ z20 ++ z19 ++ z18 ++ z17 ++ z16)
    layer typ kp l0 ty0 k0 h0 i0 b j ti sig.length (by omega) hsl hti hj d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23
    (((s.sp + 40#64) ↦₆₄ a) ∗ ((s.sp + 312#64) ↦ₛ node) ∗ memRegion (s.sp + 808#64) 24 ∗
      (sigp ↦ₛ sig.take (24 * (b + j))) ∗
      ((sigp + BitVec.ofNat 64 (24 * (b + j) + 24)) ↦ₛ sig.drop (24 * (b + j) + 24)) ∗
      ((s.sp + 96#64) ↦₆₄ seedp) ∗ (seedp ↦ₛ seed) ∗ memRegion (s.sp + 392#64) 208 ∗
      memRegion (s.sp + 600#64) 208 ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F)
    target post hpc hrun hal h25 h29 ?_)
  · ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 h01 h21' h251 h261 hk1
  have e20 : s1.readReg64 (.gpr 20#5) = s1.sp + 336#64 := by rw [hk1.1 20#5 (by decide), h20, hsp1]
  have e22 : s1.readReg64 (.gpr 22#5) = s1.sp + 312#64 := by rw [hk1.1 22#5 (by decide), h22, hsp1]
  have e24 : s1.readReg64 (.gpr 24#5) = s1.sp + 392#64 := by rw [hk1.1 24#5 (by decide), h24, hsp1]
  have e21 : s1.readReg64 (.gpr 21#5) = s1.sp + 808#64 := by rw [hk1.1 21#5 (by decide), h21, hsp1]
  have e28 : s1.readReg64 (.gpr 28#5) = s1.sp + 600#64 := by rw [hk1.1 28#5 (by decide), h28, hsp1]
  by_cases hodd : ti % 2 = 1
  ·
    rw [if_pos hodd] at hpc1
    refine sepWP_of_pre_eq ?_ (codd hmc hst s1 seedp seed node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23] hseed hnode rfl
      layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))
      (((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 b) ∗ ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
        ((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 72#64) ↦₆₄ tree) ∗ ((s.sp + 68#64) ↦₃₂ layer) ∗
        ((s.sp + 60#64) ↦₃₂ typ) ∗ ((s.sp + 64#64) ↦₃₂ kp) ∗ ((s.sp + 40#64) ↦₆₄ a) ∗
        ((sigp + BitVec.ofNat 64 (24 * (b + j))) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) ∗
        (sigp ↦ₛ sig.take (24 * (b + j))) ∗
        ((sigp + BitVec.ofNat 64 (24 * (b + j) + 24)) ↦ₛ sig.drop (24 * (b + j) + 24)) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [h01, hsp1]) (by rw [h21', hsp1]) e20 e22 e24 e21 e28 ?_)
    · simp only [PairG]; rw [hsp1]; ac_rfl
    intro s2 hpc2 hrun2 hal2 hsp2 hk2
    have hup : Spec.shake256 (seed ++ (toSpec layer tree typ kp (BitVec.ofNat 32 (j + 1))
        (BitVec.ofNat 32 (ti / 2))).bytes ++ ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23] ++ node)) 24 = (Climb24.up seed layer tree typ kp j ti node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) := by
      simp [Climb24.up, hodd]
    rw [hup]
    refine sepWP_of_pre_eq ?_ (ctail s2 (Climb24.up seed layer tree typ kp j ti node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) node (Climb24.up_length seed layer tree typ kp j ti node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) hnode a j ti hti
      (((s.sp + 336#64) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) ∗ PairG s.sp seedp seed layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))
        (((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 b) ∗ ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
        ((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 72#64) ↦₆₄ tree) ∗ ((s.sp + 68#64) ↦₃₂ layer) ∗
        ((s.sp + 60#64) ↦₃₂ typ) ∗ ((s.sp + 64#64) ↦₃₂ kp) ∗
        ((sigp + BitVec.ofNat 64 (24 * (b + j))) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) ∗
        (sigp ↦ₛ sig.take (24 * (b + j))) ∗
        ((sigp + BitVec.ofNat 64 (24 * (b + j) + 24)) ↦ₛ sig.drop (24 * (b + j) + 24)) ∗ F))
      target post hpc2 hrun2 hal2
      (by rw [hk2.1 25#5 (by decide), h251]) (by rw [hk2.1 26#5 (by decide), h261]) ?_)
    · simp only [PairG]; rw [hsp2, hsp1]; ac_rfl
    intro s3 hpc3 hrun3 hal3 hsp3 h293 hk3
    refine SepWP.weaken_pre ?_ (hnext s3 hpc3 hrun3 hal3 (hsp3.trans (hsp2.trans hsp1))
      (by rw [hk3.1 25#5 (by decide), hk2.1 25#5 (by decide), h251]) h293
      (hk1.toV.trans (KeepRegsV.mono (by decide) (hk2.trans hk3))))
    simp only [CInv, PairG]
    rw [hsp2, hsp1, pointsToBytes_focus sigp sig (24 * (b + j)) 24 (by omega), hd]
    exact Entails.trans (Entails.of_eq (by ac_rfl : _ = (((s.sp + 808#64) ↦ₛ (Climb24.up seed layer tree typ kp j ti node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23])) ∗ (((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 b) ∗ ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
        ((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 72#64) ↦₆₄ tree) ∗ ((s.sp + 68#64) ↦₃₂ layer) ∗
        ((s.sp + 60#64) ↦₃₂ typ) ∗ ((s.sp + 64#64) ↦₃₂ kp) ∗ ((s.sp + 40#64) ↦₆₄ a) ∗
        ((s.sp + 312#64) ↦ₛ (Climb24.up seed layer tree typ kp j ti node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23])) ∗ ((s.sp + 336#64) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) ∗
        ((sigp + BitVec.ofNat 64 (24 * (b + j))) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) ∗
        (sigp ↦ₛ sig.take (24 * (b + j))) ∗
        ((sigp + BitVec.ofNat 64 (24 * (b + j) + 24)) ↦ₛ sig.drop (24 * (b + j) + 24)) ∗
        ((s.sp + 96#64) ↦₆₄ seedp) ∗ (seedp ↦ₛ seed) ∗
        At (s.sp + 360#64) layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗
        memRegion (s.sp + 392#64) 208 ∗ memRegion (s.sp + 600#64) 208 ∗ Tables ∗ rc ∗
        stackFrameAt s.sp 512 ∗ F))))
      (Entails.trans (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length
        (Climb24.up_length seed layer tree typ kp j ti node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]))) (Entails.of_eq (by ac_rfl)))
  ·
    rw [if_neg hodd] at hpc1
    refine sepWP_of_pre_eq ?_ (ceven hmc hst s1 seedp seed node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23] hseed hnode rfl
      layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))
      (((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 b) ∗ ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
        ((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 72#64) ↦₆₄ tree) ∗ ((s.sp + 68#64) ↦₃₂ layer) ∗
        ((s.sp + 60#64) ↦₃₂ typ) ∗ ((s.sp + 64#64) ↦₃₂ kp) ∗ ((s.sp + 40#64) ↦₆₄ a) ∗
        ((sigp + BitVec.ofNat 64 (24 * (b + j))) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) ∗
        (sigp ↦ₛ sig.take (24 * (b + j))) ∗
        ((sigp + BitVec.ofNat 64 (24 * (b + j) + 24)) ↦ₛ sig.drop (24 * (b + j) + 24)) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [h01, hsp1]) (by rw [h21', hsp1]) e20 e22 e24 e21 e28 ?_)
    · simp only [PairG]; rw [hsp1]; ac_rfl
    intro s2 hpc2 hrun2 hal2 hsp2 hk2
    have hup : Spec.shake256 (seed ++ (toSpec layer tree typ kp (BitVec.ofNat 32 (j + 1))
        (BitVec.ofNat 32 (ti / 2))).bytes ++ (node ++ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23])) 24 = (Climb24.up seed layer tree typ kp j ti node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) := by
      simp [Climb24.up, hodd]
    rw [hup]
    refine sepWP_of_pre_eq ?_ (ctail s2 (Climb24.up seed layer tree typ kp j ti node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) node (Climb24.up_length seed layer tree typ kp j ti node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) hnode a j ti hti
      (((s.sp + 336#64) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) ∗ PairG s.sp seedp seed layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))
        (((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 b) ∗ ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
        ((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 72#64) ↦₆₄ tree) ∗ ((s.sp + 68#64) ↦₃₂ layer) ∗
        ((s.sp + 60#64) ↦₃₂ typ) ∗ ((s.sp + 64#64) ↦₃₂ kp) ∗
        ((sigp + BitVec.ofNat 64 (24 * (b + j))) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) ∗
        (sigp ↦ₛ sig.take (24 * (b + j))) ∗
        ((sigp + BitVec.ofNat 64 (24 * (b + j) + 24)) ↦ₛ sig.drop (24 * (b + j) + 24)) ∗ F))
      target post hpc2 hrun2 hal2
      (by rw [hk2.1 25#5 (by decide), h251]) (by rw [hk2.1 26#5 (by decide), h261]) ?_)
    · simp only [PairG]; rw [hsp2, hsp1]; ac_rfl
    intro s3 hpc3 hrun3 hal3 hsp3 h293 hk3
    refine SepWP.weaken_pre ?_ (hnext s3 hpc3 hrun3 hal3 (hsp3.trans (hsp2.trans hsp1))
      (by rw [hk3.1 25#5 (by decide), hk2.1 25#5 (by decide), h251]) h293
      (hk1.toV.trans (KeepRegsV.mono (by decide) (hk2.trans hk3))))
    simp only [CInv, PairG]
    rw [hsp2, hsp1, pointsToBytes_focus sigp sig (24 * (b + j)) 24 (by omega), hd]
    exact Entails.trans (Entails.of_eq (by ac_rfl : _ = (((s.sp + 808#64) ↦ₛ (Climb24.up seed layer tree typ kp j ti node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23])) ∗ (((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 b) ∗ ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗
        ((s.sp + 80#64) ↦₆₄ sigp) ∗ ((s.sp + 72#64) ↦₆₄ tree) ∗ ((s.sp + 68#64) ↦₃₂ layer) ∗
        ((s.sp + 60#64) ↦₃₂ typ) ∗ ((s.sp + 64#64) ↦₃₂ kp) ∗ ((s.sp + 40#64) ↦₆₄ a) ∗
        ((s.sp + 312#64) ↦ₛ (Climb24.up seed layer tree typ kp j ti node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23])) ∗ ((s.sp + 336#64) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) ∗
        ((sigp + BitVec.ofNat 64 (24 * (b + j))) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]) ∗
        (sigp ↦ₛ sig.take (24 * (b + j))) ∗
        ((sigp + BitVec.ofNat 64 (24 * (b + j) + 24)) ↦ₛ sig.drop (24 * (b + j) + 24)) ∗
        ((s.sp + 96#64) ↦₆₄ seedp) ∗ (seedp ↦ₛ seed) ∗
        At (s.sp + 360#64) layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗
        memRegion (s.sp + 392#64) 208 ∗ memRegion (s.sp + 600#64) 208 ∗ Tables ∗ rc ∗
        stackFrameAt s.sp 512 ∗ F))))
      (Entails.trans (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length
        (Climb24.up_length seed layer tree typ kp j ti node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23]))) (Entails.of_eq (by ac_rfl)))

theorem climbR_ti (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (base j m : Nat) (node : List (BitVec 8)) (ti : Nat) :
    (Climb24.climbR seed layer tree typ kp sig base j m node ti).2 ≤ ti := by
  induction m generalizing j node ti with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [Climb24.climbR_succ]; exact Nat.le_trans (ih _ _ _) (Nat.div_le_self _ _)

theorem climbR_len (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (base j m : Nat) (node : List (BitVec 8)) (ti : Nat) (h : node.length = 24) :
    (Climb24.climbR seed layer tree typ kp sig base j m node ti).1.length = 24 :=
  Climb24.climbF_length seed layer tree typ kp sig base _ _ h

set_option maxHeartbeats 16000000 in
/-- The climb loop from `0x22e360` for `rem ≥ 1` levels starting at height `j`. -/
theorem cloop (hmc : MemcpyOk) (hst : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (s : State) (sigp seedp a tree : BitVec 64) (sig seed node junk : List (BitVec 8))
    (hseed : seed.length = 24) (hnode : node.length = 24) (hjunk : junk.length = 24)
    (layer typ kp : BitVec 32) (l0 : BitVec 32) (t0 : BitVec 64) (ty0 k0 h0 i0 : BitVec 32)
    (b j rem ti : Nat) (hrem : 0 < rem) (ha : a = BitVec.ofNat 64 (j + rem))
    (hj : j + rem < 2 ^ 32)
    (hbnd : 24 * b + 24 * (j + rem) ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e360#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 j)
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 ti)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 336#64) (h22 : s.readReg64 (.gpr 22#5) = s.sp + 312#64)
    (h24 : s.readReg64 (.gpr 24#5) = s.sp + 392#64) (h21 : s.readReg64 (.gpr 21#5) = s.sp + 808#64)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 600#64)
    (hnext : ∀ s' : State, ∀ junk' : List (BitVec 8), junk'.length = 24 →
      s'.pc = 0x22e788#64 →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (j + rem) →
      s'.readReg64 (.gpr 29#5) =
        BitVec.ofNat 64 (Climb24.climbR seed layer tree typ kp sig (24 * b) j rem node ti).2 →
      KeepRegsV KS s s' →
      SepWP Harness.Text.textProg target s'
        (CInv s.sp sigp seedp a sig seed b tree layer typ kp
          (Climb24.climbR seed layer tree typ kp sig (24 * b) j rem node ti).1 junk'
          layer tree typ kp (BitVec.ofNat 32 (j + rem))
          (BitVec.ofNat 32 (Climb24.climbR seed layer tree typ kp sig (24 * b) j rem node ti).2) F)
        post) :
    SepWP Harness.Text.textProg target s
      (CInv s.sp sigp seedp a sig seed b tree layer typ kp node junk l0 t0 ty0 k0 h0 i0 F) post := by
  obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
  refine cstep hmc hst s sigp seedp a tree sig seed node junk hseed hnode hjunk layer typ kp
    l0 t0 ty0 k0 h0 i0 b j ti (by omega) hsl hti (by omega) F target post hpc hrun hal h25 h29
    h20 h22 h24 h21 h28 ?_
  intro s' hpc' hrun' hal' hsp' h25' h29' hk'
  have hup := Climb24.up_length seed layer tree typ kp j ti node
    (ProofLib.ByteSlice.slice sig (24 * b + 24 * j) 24)
  have hsl' := ProofLib.ByteSlice.slice_length sig (24 * b + 24 * j) 24 (by omega)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [if_pos (by rw [ha])] at hpc'
    refine sepWP_of_pre_eq ?_ (hnext s' _ hsl' hpc' hrun' hal' hsp'
      (by rw [h25'])
      (by rw [h29', Climb24.climbR_succ]; rfl) hk')
    rw [Climb24.climbR_succ]
    rfl
  · rw [if_neg (by
      rw [ha]; intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega)] at hpc'
    have hti' : ti / 2 < 2 ^ 32 := by omega
    refine cloop hmc hst s' sigp seedp a tree sig seed _ _ hseed hup hsl' layer typ kp
      layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) b (j + 1) r (ti / 2) hr
      (by rw [ha, show j + 1 + r = j + (r + 1) by omega]) (by omega) (by omega) hsl hti'
      F target post hpc' hrun' hal' h25' h29'
      (by rw [hk'.1 20#5 (by decide), h20, hsp'])
      (by rw [hk'.1 22#5 (by decide), h22, hsp'])
      (by rw [hk'.1 24#5 (by decide), h24, hsp'])
      (by rw [hk'.1 21#5 (by decide), h21, hsp'])
      (by rw [hk'.1 28#5 (by decide), h28, hsp']) ?_ |> sepWP_of_pre_eq (by rw [hsp'])
    intro s'' junk'' hj'' hpc'' hrun'' hal'' hsp'' h25'' h29'' hk''
    refine sepWP_of_pre_eq ?_ (hnext s'' junk'' hj'' hpc'' hrun'' hal'' (hsp''.trans hsp')
      (by rw [h25'', show j + 1 + r = j + (r + 1) by omega])
      (by rw [h29'', Climb24.climbR_succ])
      (hk'.trans hk''))
    rw [hsp', Climb24.climbR_succ, show j + 1 + r = j + (r + 1) by omega]
termination_by rem
decreasing_by omega

end Harness.Shake.Fpk24
