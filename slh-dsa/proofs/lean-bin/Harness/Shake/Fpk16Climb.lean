/-
`fors_pk_from_sig::<16>`'s climb loop (`0x22ba90`): one level of a FORS authentication path per
pass: the path block loaded into `sp + 0x1a0`, the pair address at `sp + 0x1b0`, then the inlined
`thash` (`start::<16>`, two 16-byte absorbs in the order the index bit gives, `finish`) and the
new node back at `sp + 0x190`.
-/
import Harness.Shake.Fpk16Fin
import Harness.Shake.Fpk16Loops
import Harness.Shake.Fpk16Arith
import Harness.Shake.Xpk16Load
import Harness.Shake.Xmss16Wots
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start16 Harness.Shake.Xmss16

namespace Harness.Shake.Fpk16

arm64_proof_prelude

theorem ult_bnd (x siglen : Nat) (h1 : x < siglen) (h2 : siglen < 2 ^ 32) :
    (BitVec.ofNat 64 x).ult (BitVec.ofNat 64 siglen) = true := by
  unfold BitVec.ult; simp only [decide_eq_true_eq, BitVec.toNat_ofNat]; omega

theorem sw32 (d : BitVec 8) : BitVec.setWidth 32 (BitVec.zeroExtend 64 d) = BitVec.zeroExtend 32 d := by
  apply BitVec.eq_of_toNat_eq; simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22ba90` to the `tbnz`: the path bounds check, the path block copied to `sp + 0x1a0`, the
level's address at `sp + 0x1b0`. -/
theorem chead (s : State) (sigp tree o0 z0 z1 : BitVec 64) (typ o1 o2 o3 o4 o5 : BitVec 32)
    (b j ti siglen : Nat) (hbnd : 16 * (b + j) + 15 < siglen) (hsl : siglen < 2 ^ 32)
    (hti : ti < 2 ^ 32)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ba90#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j)
    (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 b)
    (h26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ti)
    (hnext : ∀ s1 : State, s1.pc = (if ti % 2 = 1 then 0x22bbe4#64 else 0x22bb78#64) →
      s1.status = .Running → s1.spAligned = true → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp + 464#64 → s1.readReg64 (.gpr 2#5) = s.sp + 432#64 →
      s1.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (j + 1) →
      s1.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegs [20#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s s1 →
      SepWP Harness.Text.textProg target s1
        (((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗ ((s.sp + 144#64) ↦₆₄ sigp) ∗
         ((s.sp + 136#64) ↦₆₄ tree) ∗ ((s.sp + 132#64) ↦₃₂ typ) ∗
         ((s.sp + 416#64) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]) ∗
         At (s.sp + 432#64) ((s.readReg64 (.gpr 25#5)).truncate 32) tree typ
           ((s.readReg64 (.gpr 29#5)).truncate 32) (BitVec.ofNat 32 (j + 1))
           (BitVec.ofNat 32 (ti / 2)) ∗
         ((sigp + BitVec.ofNat 64 (b + j) <<< 4) ↦ₛ
           [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗ ((s.sp + 144#64) ↦₆₄ sigp) ∗
       ((s.sp + 136#64) ↦₆₄ tree) ∗ ((s.sp + 132#64) ↦₃₂ typ) ∗
       ((s.sp + 416#64) ↦₆₄ z0) ∗ ((s.sp + 424#64) ↦₆₄ z1) ∗ Cells (s.sp + 432#64) o0 o1 o2 o3 o4 o5 ∗
       ((sigp + BitVec.ofNat 64 (b + j) <<< 4) ↦ₛ
         [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]) ∗ F) post := by
  have hcode := fpk16_hasCode
  have hadd : BitVec.ofNat 64 b + BitVec.ofNat 64 j = BitVec.ofNat 64 (b + j) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [Thash16.bytes16]
  simp only [Cells, BitVec.add_assoc, BitVec.reduceAdd]
  have hule : (BitVec.ofNat 64 siglen).ule (BitVec.ofNat 64 (16 * (b + j) + 15)) = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  wp_sym_steps 5
  simp only [hadd]
  wp_sym_steps 1
  rw [bfi_val _ (by omega), hule]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 53
  have htr : BitVec.truncate 32 (BitVec.ofNat 64 j + 1#64) = BitVec.ofNat 32 (j + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat]; omega
  rw [Climb16.lsr1_64 ti hti, Climb16.lsr1_32 ti hti, Climb16.lsb0, htr]
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_ ?_ ?_)
  · rw [← cells_at, ← Xpk16.pair_bytes (s.sp + 416#64), Thash16.bytes16]
    simp only [Cells, BitVec.add_assoc, sepConj_assoc, wp_norm, sw32, Xpk16.pk8]
  · by_cases h : ti % 2 = 1 <;> simp [wp_norm, h]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq; simp
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

/-- The registers the pair hash keeps. -/
abbrev KP : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 27#5, 28#5]

/-- What the pair hash carries besides the node and the path block. -/
abbrev PairF (sp seedp a : BitVec 64) (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp w2 w3 : BitVec 32) (F : SepProp) : SepProp :=
  ((sp + 168#64) ↦₆₄ seedp) ∗ (seedp ↦ₛ seed) ∗ At (sp + 432#64) layer tree typ kp w2 w3 ∗
  memRegion (sp + 464#64) 208 ∗ memRegion (sp + 672#64) 208 ∗ TabF sp ∗ ((sp + 120#64) ↦₆₄ a) ∗
  Tables ∗ rc ∗ stackFrameAt sp 512 ∗ F

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- The even pair hash (\`0x22bb78\`): \`start::<16>\`, absorb node then path block, \`finish\`, the new
node back at \`sp + 400\`. -/
theorem ceven (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (seedp a : BitVec 64) (seed node auth : List (BitVec 8)) (hseed : seed.length = 16)
    (hnode : node.length = 16) (hauth : auth.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22bb78#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 464#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 432#64)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 416#64) (h22 : s.readReg64 (.gpr 22#5) = s.sp + 400#64)
    (h27 : s.readReg64 (.gpr 27#5) = s.sp + 464#64)
    (hnext : ∀ s' : State,
      s'.pc = (if s.readReg64 (.gpr 19#5) = a then 0x22bdc4#64 else 0x22ba90#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 26#5) = ((s.readReg64 (.gpr 21#5)).setWidth 32).setWidth 64 →
      KeepRegs KP s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 400#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++
            (node ++ auth)) 16) ∗
         ((s.sp + 416#64) ↦ₛ auth) ∗ PairF s.sp seedp a seed layer tree typ kp w2 w3 F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 400#64) ↦ₛ node) ∗ ((s.sp + 416#64) ↦ₛ auth) ∗
        PairF s.sp seedp a seed layer tree typ kp w2 w3 F) post := by
  have hcode := fpk16_hasCode
  simp only [PairF]
  wp_sym_steps 2
  refine sepWP_of_pre_eq ?_ (Thash16.call_start16 h16 _ (s.sp + 464#64) seedp (s.sp + 432#64)
    seed hseed layer tree typ kp w2 w3
    (((s.sp + 400#64) ↦ₛ node) ∗ ((s.sp + 416#64) ↦ₛ auth) ∗ ((s.sp + 168#64) ↦₆₄ seedp) ∗
      memRegion (s.sp + 672#64) 208 ∗ TabF s.sp ∗ ((s.sp + 120#64) ↦₆₄ a) ∗ F)
    0x22bb80#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
  rw [show (((s.writeReg64 (Reg.gpr 1#5) seedp).writeReg64 (Reg.gpr 30#5) 2276224#64).setPC
    2277304#64).sp = sf.sp from by simp [wp_norm, hspf]]
  rw [← hspf, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split sf.sp 176 336]
  have e664 : sf.sp + 464#64 + 200#64 = sf.sp + 664#64 := by bv_omega
  rw [e664]
  wp_sym_steps 3
  have hA0 := result_length seed layer tree typ kp w2 w3
  have hk0 : (result seed layer tree typ kp w2 w3).2 < 136 := Sponge.absorbL_pos _ _ (by decide)
  refine sepWP_of_pre_eq ?_ (ea_loop node hnode 15 _ (sf.sp + 464#64) (sf.sp + 400#64)
    (result seed layer tree typ kp w2 w3).1 (result seed layer tree typ kp w2 w3).2 0
    (((sf.sp + 416#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ At (sf.sp + 432#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 168#64) ↦₆₄ seedp) ∗
      memRegion (sf.sp + 672#64) 208 ∗ TabF sf.sp ∗ ((sf.sp + 120#64) ↦₆₄ a) ∗ F)
    _ _ hA0 hk0 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_ea, wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; rw [c22, h22, hspf]
  · simp only [wp_norm]; rw [c27, h27, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hx82 hx222 hx272 hk2
  simp only [wp_norm, List.drop_zero] at hsp2 hx82
  simp only [List.drop_zero]
  generalize hres : result seed layer tree typ kp w2 w3 = res at *
  generalize hf1 : Sponge.absorbL (res.1, res.2) node = f1 at *
  simp only [Prod.eta] at hf1
  have hA1 : f1.1.length = 25 := by rw [← hf1]; exact Sponge.absorbL_length _ _ hA0
  have hk1 : f1.2 < 136 := by rw [← hf1]; exact Sponge.absorbL_pos _ _ hk0
  wp_sym_steps 2
  refine sepWP_of_pre_eq ?_ (eb_loop auth hauth 15 _ (sf.sp + 464#64) (sf.sp + 416#64) f1.1 f1.2 0
    (((sf.sp + 400#64) ↦ₛ node) ∗ (seedp ↦ₛ seed) ∗ At (sf.sp + 432#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 168#64) ↦₆₄ seedp) ∗
      memRegion (sf.sp + 672#64) 208 ∗ TabF sf.sp ∗ ((sf.sp + 120#64) ↦₆₄ a) ∗ F)
    _ _ hA1 hk1 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_ea, Inv_eb, wp_norm]; rw [hsp2]; ac_rfl
  · simp [wp_norm, hsp2]
  · simp [wp_norm]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm] using hal2
  · simp [wp_norm, hx82]
  · simp [wp_norm]
  · simp only [wp_norm]; rw [hk2.1 20#5 (by decide)]; simp only [wp_norm]; rw [c20, h20, hspf]
  · simp only [wp_norm]; rw [hx272]
  intro s3 hpc3 hrun3 hal3 hsp3 hx83 hx203 hx273 hk3
  simp only [wp_norm, List.drop_zero] at hsp3 hx83 hx203 hx273
  simp only [List.drop_zero]
  generalize hf2 : Sponge.absorbL (f1.1, f1.2) auth = f2 at *
  simp only [Prod.eta] at hf2
  have hA2 : f2.1.length = 25 := by rw [← hf2]; exact Sponge.absorbL_length _ _ hA1
  have hfp2 : f2.2 < 136 := by rw [← hf2]; exact Sponge.absorbL_pos _ _ hk1
  have hkk : (BitVec.ofNat 64 f2.2).toNat = f2.2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine sepWP_of_pre_eq ?_ (ffin hmc s3 f2.1 hA2 (BitVec.ofNat 64 f2.2) (by rw [hkk]; exact hfp2)
    (((sf.sp + 400#64) ↦ₛ node) ∗ ((sf.sp + 416#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗
      At (sf.sp + 432#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 168#64) ↦₆₄ seedp) ∗
      TabF sf.sp ∗ ((sf.sp + 120#64) ↦₆₄ a) ∗ F) target post hpc3 hrun3 hal3 ?_)
  · simp only [Inv_eb, wp_norm]
    rw [hsp3, hsp2, ← sponge_bytes (sf.sp + 464#64) f2.1 hA2, e664]; ac_rfl
  intro s4 hpc4 hrun4 hal4 hsp4 hk4
  rw [hkk, hsp3, hsp2]
  have hA3 : (Ref.keccakF (Sponge.pad f2.1 f2.2)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA2])
  obtain ⟨l0, l1, t, hlt⟩ : ∃ l0 l1 t, Ref.keccakF (Sponge.pad f2.1 f2.2) = l0 :: l1 :: t := by
    match Ref.keccakF (Sponge.pad f2.1 f2.2), hA3 with
    | l0 :: l1 :: t, _ => exact ⟨l0, l1, t, rfl⟩
  have ht23 : t.length = 23 := by rw [hlt] at hA3; simpa using hA3
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, BitVec.add_assoc, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  obtain ⟨z0, z1, hz, hzm⟩ := exists_unpack64_of_length_16 hnode
  rw [hzm (sf.sp + 400#64),
    show sf.sp + 400#64 + 8#64 = sf.sp + 408#64 from by rw [BitVec.add_assoc]; rfl]
  have hs4 : s4.sp = sf.sp := by rw [hsp4, hsp3, hsp2]
  refine sepWP_of_pre_eq ?_ (pout s4 l0 l1 z0 z1 a
    (((sf.sp + 688#64) ↦₆₄* t) ∗ ((sf.sp + 872#64) ↦₆₄ BitVec.ofNat 64 f2.2) ∗
      ((sf.sp + 464#64) ↦ₛ unpackL (f2.1 ++ [BitVec.ofNat 64 f2.2])) ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      ((sf.sp + 416#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ At (sf.sp + 432#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 168#64) ↦₆₄ seedp) ∗ F)
    target post hpc4 hrun4 hal4 ?_)
  · rw [hs4]; ac_rfl
  intro s5 c0 c1 hc0 hc1 hpc5 hrun5 hal5 hsp5 hx265 hk5
  subst hc0 hc1
  have hr : ∀ r ∈ [19#5, 21#5, 23#5, 24#5, 25#5, 28#5],
      s5.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h <;> subst h <;>
      (rw [hk5.1 _ (by decide), hk4.1 _ (by decide), hk3.1 _ (by decide)]; simp only [wp_norm];
       rw [hk2.1 _ (by decide)]; simp only [wp_norm]; assumption)
  have h419 : s4.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) := by
    rw [← hk5.1 19#5 (by decide)]; exact hr _ (by decide)
  have h421 : s4.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 21#5) := by
    rw [← hk5.1 21#5 (by decide)]; exact hr _ (by decide)
  have hkeep : KeepRegs KP s s5 := by
    refine ⟨fun r hr' => ?_, ?_, ?_⟩
    · simp only [KP, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with h | h | h | h | h | h | h | h | h <;> subst h
      · exact hr _ (by decide)
      · rw [hk5.1 _ (by decide), hk4.1 _ (by decide), hx203, h20, hspf]
      · exact hr _ (by decide)
      · rw [hk5.1 _ (by decide), hk4.1 _ (by decide), hk3.1 _ (by decide)]; simp only [wp_norm]
        rw [hx222, h22, hspf]
      · exact hr _ (by decide)
      · exact hr _ (by decide)
      · exact hr _ (by decide)
      · rw [hk5.1 _ (by decide), hk4.1 _ (by decide), hx273, h27, hspf]
      · exact hr _ (by decide)
    · rw [hk5.2.1, hk4.2.1, hk3.2.1]; simp only [wp_norm]; rw [hk2.2.1]; simp only [wp_norm]
      exact cfp
    · rw [hk5.2.2, hk4.2.2, hk3.2.2]; simp only [wp_norm]; rw [hk2.2.2]; simp only [wp_norm]
      exact cv
  have hbytes : Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ (node ++ auth)) 16 =
      unpack64 c0 ++ unpack64 c1 := by
    have hr0 : Sponge.absorbL (Sponge.zeroLanes, 0) (seed ++ (toSpec layer tree typ kp w2 w3).bytes) =
      res := hres
    rw [Sponge.shake256_eq, Sponge.absorbL_append, Sponge.absorbL_append, hr0, hf1, hf2]
    exact Climb16.fin16_bytes _ _ _ _ _ hlt
  have hv : (unpackL (f2.1 ++ [BitVec.ofNat 64 f2.2])).length = 208 := by
    simp [unpackL_length, hA2]
  refine SepWP.weaken_pre ?_ (hnext s5
    (by rw [hpc5, h419]) hrun5 hal5 (by rw [hsp5, hs4, hspf])
    (by rw [hx265, h421]) hkeep)
  simp only [PairF]
  rw [hbytes, words2, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split s.sp 176 336,
    ← hspf, hs4]
  refine Entails.trans (Entails.of_eq (?_ : _ =
    ((((sf.sp + 672#64) ↦₆₄ c0) ∗ ((sf.sp + 672#64 + 8#64) ↦₆₄ c1) ∗
      ((sf.sp + 672#64 + 8#64 + 8#64) ↦₆₄* t) ∗ ((sf.sp + 872#64) ↦₆₄ BitVec.ofNat 64 f2.2)) ∗
     ((sf.sp + 464#64) ↦ₛ unpackL (f2.1 ++ [BitVec.ofNat 64 f2.2])) ∗
     (((sf.sp + 400#64) ↦₆₄ c0) ∗ ((sf.sp + 408#64) ↦₆₄ c1) ∗ ((sf.sp + 416#64) ↦ₛ auth) ∗
      ((sf.sp + 168#64) ↦₆₄ seedp) ∗ (seedp ↦ₛ seed) ∗ At (sf.sp + 432#64) layer tree typ kp w2 w3 ∗
      TabF sf.sp ∗ ((sf.sp + 120#64) ↦₆₄ a) ∗ Tables ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ F))))
    (Entails.trans (sepConj_mono_left (area672 sf.sp c0 c1 _ t ht23))
      (Entails.trans (sepConj_mono_right (sepConj_mono_left
        (pointsToBytes_entails_memRegion_of_length hv))) (Entails.of_eq ?_)))
  · rw [show sf.sp + 672#64 + 8#64 = sf.sp + 680#64 from by rw [BitVec.add_assoc]; rfl,
      show sf.sp + 680#64 + 8#64 = sf.sp + 688#64 from by rw [BitVec.add_assoc]; rfl]
    ac_rfl
  · rw [show sf.sp + 400#64 + 8#64 = sf.sp + 408#64 from by rw [BitVec.add_assoc]; rfl]
    ac_rfl


set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- The even pair hash (\`0x22bb78\`): \`start::<16>\`, absorb node then path block, \`finish\`, the new
node back at \`sp + 400\`. -/
theorem codd (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (seedp a : BitVec 64) (seed node auth : List (BitVec 8)) (hseed : seed.length = 16)
    (hnode : node.length = 16) (hauth : auth.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22bbe4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 464#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 432#64)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 416#64) (h22 : s.readReg64 (.gpr 22#5) = s.sp + 400#64)
    (h27 : s.readReg64 (.gpr 27#5) = s.sp + 464#64)
    (hnext : ∀ s' : State,
      s'.pc = (if s.readReg64 (.gpr 19#5) = a then 0x22bdc4#64 else 0x22ba90#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 26#5) = ((s.readReg64 (.gpr 21#5)).setWidth 32).setWidth 64 →
      KeepRegs KP s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 400#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++
            (auth ++ node)) 16) ∗
         ((s.sp + 416#64) ↦ₛ auth) ∗ PairF s.sp seedp a seed layer tree typ kp w2 w3 F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 400#64) ↦ₛ node) ∗ ((s.sp + 416#64) ↦ₛ auth) ∗
        PairF s.sp seedp a seed layer tree typ kp w2 w3 F) post := by
  have hcode := fpk16_hasCode
  simp only [PairF]
  wp_sym_steps 2
  refine sepWP_of_pre_eq ?_ (Thash16.call_start16 h16 _ (s.sp + 464#64) seedp (s.sp + 432#64)
    seed hseed layer tree typ kp w2 w3
    (((s.sp + 400#64) ↦ₛ node) ∗ ((s.sp + 416#64) ↦ₛ auth) ∗ ((s.sp + 168#64) ↦₆₄ seedp) ∗
      memRegion (s.sp + 672#64) 208 ∗ TabF s.sp ∗ ((s.sp + 120#64) ↦₆₄ a) ∗ F)
    0x22bbec#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
  rw [show (((s.writeReg64 (Reg.gpr 1#5) seedp).writeReg64 (Reg.gpr 30#5) 2276332#64).setPC
    2277304#64).sp = sf.sp from by simp [wp_norm, hspf]]
  rw [← hspf, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split sf.sp 176 336]
  have e664 : sf.sp + 464#64 + 200#64 = sf.sp + 664#64 := by bv_omega
  rw [e664]
  wp_sym_steps 3
  have hA0 := result_length seed layer tree typ kp w2 w3
  have hk0 : (result seed layer tree typ kp w2 w3).2 < 136 := Sponge.absorbL_pos _ _ (by decide)
  refine sepWP_of_pre_eq ?_ (oa_loop auth hauth 15 _ (sf.sp + 464#64) (sf.sp + 416#64)
    (result seed layer tree typ kp w2 w3).1 (result seed layer tree typ kp w2 w3).2 0
    (((sf.sp + 400#64) ↦ₛ node) ∗ (seedp ↦ₛ seed) ∗ At (sf.sp + 432#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 168#64) ↦₆₄ seedp) ∗
      memRegion (sf.sp + 672#64) 208 ∗ TabF sf.sp ∗ ((sf.sp + 120#64) ↦₆₄ a) ∗ F)
    _ _ hA0 hk0 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_oa, wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; rw [c20, h20, hspf]
  · simp only [wp_norm]; rw [c27, h27, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hx82 hx202 hx272 hk2
  simp only [wp_norm, List.drop_zero] at hsp2 hx82
  simp only [List.drop_zero]
  generalize hres : result seed layer tree typ kp w2 w3 = res at *
  generalize hf1 : Sponge.absorbL (res.1, res.2) auth = f1 at *
  simp only [Prod.eta] at hf1
  have hA1 : f1.1.length = 25 := by rw [← hf1]; exact Sponge.absorbL_length _ _ hA0
  have hk1 : f1.2 < 136 := by rw [← hf1]; exact Sponge.absorbL_pos _ _ hk0
  wp_sym_steps 2
  refine sepWP_of_pre_eq ?_ (ob_loop node hnode 15 _ (sf.sp + 464#64) (sf.sp + 400#64) f1.1 f1.2 0
    (((sf.sp + 416#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ At (sf.sp + 432#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 168#64) ↦₆₄ seedp) ∗
      memRegion (sf.sp + 672#64) 208 ∗ TabF sf.sp ∗ ((sf.sp + 120#64) ↦₆₄ a) ∗ F)
    _ _ hA1 hk1 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_oa, Inv_ob, wp_norm]; rw [hsp2]; ac_rfl
  · simp [wp_norm, hsp2]
  · simp [wp_norm]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm] using hal2
  · simp [wp_norm, hx82]
  · simp [wp_norm]
  · simp only [wp_norm]; rw [hk2.1 22#5 (by decide)]; simp only [wp_norm]; rw [c22, h22, hspf]
  · simp only [wp_norm]; rw [hx272]
  intro s3 hpc3 hrun3 hal3 hsp3 hx83 hx223 hx273 hk3
  simp only [wp_norm, List.drop_zero] at hsp3 hx83 hx223 hx273
  simp only [List.drop_zero]
  generalize hf2 : Sponge.absorbL (f1.1, f1.2) node = f2 at *
  simp only [Prod.eta] at hf2
  have hA2 : f2.1.length = 25 := by rw [← hf2]; exact Sponge.absorbL_length _ _ hA1
  have hfp2 : f2.2 < 136 := by rw [← hf2]; exact Sponge.absorbL_pos _ _ hk1
  have hkk : (BitVec.ofNat 64 f2.2).toNat = f2.2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine sepWP_of_pre_eq ?_ (ffin hmc s3 f2.1 hA2 (BitVec.ofNat 64 f2.2) (by rw [hkk]; exact hfp2)
    (((sf.sp + 400#64) ↦ₛ node) ∗ ((sf.sp + 416#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗
      At (sf.sp + 432#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 168#64) ↦₆₄ seedp) ∗
      TabF sf.sp ∗ ((sf.sp + 120#64) ↦₆₄ a) ∗ F) target post hpc3 hrun3 hal3 ?_)
  · simp only [Inv_ob, wp_norm]
    rw [hsp3, hsp2, ← sponge_bytes (sf.sp + 464#64) f2.1 hA2, e664]; ac_rfl
  intro s4 hpc4 hrun4 hal4 hsp4 hk4
  rw [hkk, hsp3, hsp2]
  have hA3 : (Ref.keccakF (Sponge.pad f2.1 f2.2)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA2])
  obtain ⟨l0, l1, t, hlt⟩ : ∃ l0 l1 t, Ref.keccakF (Sponge.pad f2.1 f2.2) = l0 :: l1 :: t := by
    match Ref.keccakF (Sponge.pad f2.1 f2.2), hA3 with
    | l0 :: l1 :: t, _ => exact ⟨l0, l1, t, rfl⟩
  have ht23 : t.length = 23 := by rw [hlt] at hA3; simpa using hA3
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, BitVec.add_assoc, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  obtain ⟨z0, z1, hz, hzm⟩ := exists_unpack64_of_length_16 hnode
  rw [hzm (sf.sp + 400#64),
    show sf.sp + 400#64 + 8#64 = sf.sp + 408#64 from by rw [BitVec.add_assoc]; rfl]
  have hs4 : s4.sp = sf.sp := by rw [hsp4, hsp3, hsp2]
  refine sepWP_of_pre_eq ?_ (pout s4 l0 l1 z0 z1 a
    (((sf.sp + 688#64) ↦₆₄* t) ∗ ((sf.sp + 872#64) ↦₆₄ BitVec.ofNat 64 f2.2) ∗
      ((sf.sp + 464#64) ↦ₛ unpackL (f2.1 ++ [BitVec.ofNat 64 f2.2])) ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      ((sf.sp + 416#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ At (sf.sp + 432#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 168#64) ↦₆₄ seedp) ∗ F)
    target post hpc4 hrun4 hal4 ?_)
  · rw [hs4]; ac_rfl
  intro s5 c0 c1 hc0 hc1 hpc5 hrun5 hal5 hsp5 hx265 hk5
  subst hc0 hc1
  have hr : ∀ r ∈ [19#5, 21#5, 23#5, 24#5, 25#5, 28#5],
      s5.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h <;> subst h <;>
      (rw [hk5.1 _ (by decide), hk4.1 _ (by decide), hk3.1 _ (by decide)]; simp only [wp_norm];
       rw [hk2.1 _ (by decide)]; simp only [wp_norm]; assumption)
  have h419 : s4.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) := by
    rw [← hk5.1 19#5 (by decide)]; exact hr _ (by decide)
  have h421 : s4.readReg64 (.gpr 21#5) = s.readReg64 (.gpr 21#5) := by
    rw [← hk5.1 21#5 (by decide)]; exact hr _ (by decide)
  have hkeep : KeepRegs KP s s5 := by
    refine ⟨fun r hr' => ?_, ?_, ?_⟩
    · simp only [KP, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rcases hr' with h | h | h | h | h | h | h | h | h <;> subst h
      · exact hr _ (by decide)
      · rw [hk5.1 _ (by decide), hk4.1 _ (by decide), hk3.1 _ (by decide)]; simp only [wp_norm]
        rw [hx202, h20, hspf]
      · exact hr _ (by decide)
      · rw [hk5.1 _ (by decide), hk4.1 _ (by decide), hx223, h22, hspf]
      · exact hr _ (by decide)
      · exact hr _ (by decide)
      · exact hr _ (by decide)
      · rw [hk5.1 _ (by decide), hk4.1 _ (by decide), hx273, h27, hspf]
      · exact hr _ (by decide)
    · rw [hk5.2.1, hk4.2.1, hk3.2.1]; simp only [wp_norm]; rw [hk2.2.1]; simp only [wp_norm]
      exact cfp
    · rw [hk5.2.2, hk4.2.2, hk3.2.2]; simp only [wp_norm]; rw [hk2.2.2]; simp only [wp_norm]
      exact cv
  have hbytes : Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ (auth ++ node)) 16 =
      unpack64 c0 ++ unpack64 c1 := by
    have hr0 : Sponge.absorbL (Sponge.zeroLanes, 0) (seed ++ (toSpec layer tree typ kp w2 w3).bytes) =
      res := hres
    rw [Sponge.shake256_eq, Sponge.absorbL_append, Sponge.absorbL_append, hr0, hf1, hf2]
    exact Climb16.fin16_bytes _ _ _ _ _ hlt
  have hv : (unpackL (f2.1 ++ [BitVec.ofNat 64 f2.2])).length = 208 := by
    simp [unpackL_length, hA2]
  refine SepWP.weaken_pre ?_ (hnext s5
    (by rw [hpc5, h419]) hrun5 hal5 (by rw [hsp5, hs4, hspf])
    (by rw [hx265, h421]) hkeep)
  simp only [PairF]
  rw [hbytes, words2, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split s.sp 176 336,
    ← hspf, hs4]
  refine Entails.trans (Entails.of_eq (?_ : _ =
    ((((sf.sp + 672#64) ↦₆₄ c0) ∗ ((sf.sp + 672#64 + 8#64) ↦₆₄ c1) ∗
      ((sf.sp + 672#64 + 8#64 + 8#64) ↦₆₄* t) ∗ ((sf.sp + 872#64) ↦₆₄ BitVec.ofNat 64 f2.2)) ∗
     ((sf.sp + 464#64) ↦ₛ unpackL (f2.1 ++ [BitVec.ofNat 64 f2.2])) ∗
     (((sf.sp + 400#64) ↦₆₄ c0) ∗ ((sf.sp + 408#64) ↦₆₄ c1) ∗ ((sf.sp + 416#64) ↦ₛ auth) ∗
      ((sf.sp + 168#64) ↦₆₄ seedp) ∗ (seedp ↦ₛ seed) ∗ At (sf.sp + 432#64) layer tree typ kp w2 w3 ∗
      TabF sf.sp ∗ ((sf.sp + 120#64) ↦₆₄ a) ∗ Tables ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ F))))
    (Entails.trans (sepConj_mono_left (area672 sf.sp c0 c1 _ t ht23))
      (Entails.trans (sepConj_mono_right (sepConj_mono_left
        (pointsToBytes_entails_memRegion_of_length hv))) (Entails.of_eq ?_)))
  · rw [show sf.sp + 672#64 + 8#64 = sf.sp + 680#64 from by rw [BitVec.add_assoc]; rfl,
      show sf.sp + 680#64 + 8#64 = sf.sp + 688#64 from by rw [BitVec.add_assoc]; rfl]
    ac_rfl
  · rw [show sf.sp + 400#64 + 8#64 = sf.sp + 408#64 from by rw [BitVec.add_assoc]; rfl]
    ac_rfl



/-- What a climb pass keeps. -/
abbrev KS : List (BitVec 5) := [20#5, 22#5, 23#5, 24#5, 25#5, 27#5, 28#5]

/-- The climb's memory at \`0x22ba90\`: the signature fields, the node, the previous path block, and
the pair hash's frame. -/
abbrev CInv (sp sigp seedp a : BitVec 64) (sig seed : List (BitVec 8)) (tree : BitVec 64)
    (typ : BitVec 32) (node junk : List (BitVec 8)) (l : BitVec 32) (t : BitVec 64)
    (ty k w2 w3 : BitVec 32) (F : SepProp) : SepProp :=
  ((sp + 152#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ ((sp + 144#64) ↦₆₄ sigp) ∗
  ((sp + 136#64) ↦₆₄ tree) ∗ ((sp + 132#64) ↦₃₂ typ) ∗ ((sp + 400#64) ↦ₛ node) ∗
  ((sp + 416#64) ↦ₛ junk) ∗ (sigp ↦ₛ sig) ∗ PairF sp seedp a seed l t ty k w2 w3 F

theorem shl4 (b j : Nat) (h : 16 * b + 16 * j < 2 ^ 64) :
    BitVec.ofNat 64 (b + j) <<< 4 = BitVec.ofNat 64 (16 * b + 16 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := b + j) (by omega)]
  rw [show (b + j) * 2 ^ 4 = 16 * b + 16 * j by omega]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- One climb pass: level \`j\` of the path, block read from \`sig\` at \`16·b + 16·j\`. -/
theorem cstep (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (sigp seedp a tree : BitVec 64) (sig seed node junk : List (BitVec 8))
    (hseed : seed.length = 16) (hnode : node.length = 16) (hjunk : junk.length = 16)
    (layer typ kp : BitVec 32) (l0 : BitVec 32) (t0 : BitVec 64) (ty0 k0 h0 i0 : BitVec 32)
    (b j ti : Nat) (hbnd : 16 * b + 16 * j + 16 ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ba90#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j)
    (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 b)
    (h26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ti)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 416#64) (h22 : s.readReg64 (.gpr 22#5) = s.sp + 400#64)
    (h27 : s.readReg64 (.gpr 27#5) = s.sp + 464#64)
    (h25 : (s.readReg64 (.gpr 25#5)).truncate 32 = layer)
    (h29 : (s.readReg64 (.gpr 29#5)).truncate 32 = kp)
    (hnext : ∀ s' : State,
      s'.pc = (if BitVec.ofNat 64 (j + 1) = a then 0x22bdc4#64 else 0x22ba90#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (j + 1) →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegs KS s s' →
      SepWP Harness.Text.textProg target s'
        (CInv s.sp sigp seedp a sig seed tree typ
          (Climb16.up seed layer tree typ kp j ti node
            (ProofLib.ByteSlice.slice sig (16 * b + 16 * j) 16))
          (ProofLib.ByteSlice.slice sig (16 * b + 16 * j) 16)
          layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) F) post) :
    SepWP Harness.Text.textProg target s
      (CInv s.sp sigp seedp a sig seed tree typ node junk l0 t0 ty0 k0 h0 i0 F) post := by
  have hauth := ProofLib.ByteSlice.slice_length sig (16 * b + 16 * j) 16 (by omega)
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, hd⟩ := Climb16.len16 _ hauth
  obtain ⟨z0, z1, hz, hzm⟩ := exists_unpack64_of_length_16 hjunk
  have hsh := shl4 b j (by omega)
  simp only [CInv, PairF]
  rw [pointsToBytes_focus sigp sig (16 * b + 16 * j) 16 (by omega), hd, ← hsh, hzm (s.sp + 416#64),
    show s.sp + 416#64 + 8#64 = s.sp + 424#64 from by rw [BitVec.add_assoc]; rfl, ← cells_at]
  refine sepWP_of_pre_eq ?_ (chead s sigp tree t0 z0 z1 typ l0 ty0 k0 h0 i0 b j ti sig.length
    (by omega) hsl hti d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
    (((s.sp + 400#64) ↦ₛ node) ∗ (sigp ↦ₛ sig.take (16 * b + 16 * j)) ∗
      ((sigp + BitVec.ofNat 64 (16 * b + 16 * j + 16)) ↦ₛ sig.drop (16 * b + 16 * j + 16)) ∗
      ((s.sp + 168#64) ↦₆₄ seedp) ∗ (seedp ↦ₛ seed) ∗ memRegion (s.sp + 464#64) 208 ∗
      memRegion (s.sp + 672#64) 208 ∗ TabF s.sp ∗ ((s.sp + 120#64) ↦₆₄ a) ∗ Tables ∗ rc ∗
      stackFrameAt s.sp 512 ∗ F)
    target post hpc hrun hal h19 h24 h26 ?_)
  · simp only [TabF]; ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 h01 h21 h191 h211 hk1
  rw [h25, h29]
  have hx26 : ((s1.readReg64 (.gpr 21#5)).setWidth 32).setWidth 64 = BitVec.ofNat 64 (ti / 2) := by
    rw [h211]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hkS : KeepRegs KS s s1 := KeepRegs.mono (by decide) hk1
  have e20 : s1.readReg64 (.gpr 20#5) = s1.sp + 416#64 := by
    rw [hk1.1 20#5 (by decide), h20, hsp1]
  have e22 : s1.readReg64 (.gpr 22#5) = s1.sp + 400#64 := by
    rw [hk1.1 22#5 (by decide), h22, hsp1]
  have e27 : s1.readReg64 (.gpr 27#5) = s1.sp + 464#64 := by
    rw [hk1.1 27#5 (by decide), h27, hsp1]
  by_cases hodd : ti % 2 = 1
  · rw [if_pos hodd] at hpc1
    refine sepWP_of_pre_eq ?_ (codd hmc h16 s1 seedp a seed node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15] hseed hnode rfl
      layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))
      (((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ ((s.sp + 144#64) ↦₆₄ sigp) ∗
        ((s.sp + 136#64) ↦₆₄ tree) ∗ ((s.sp + 132#64) ↦₃₂ typ) ∗
        ((sigp + BitVec.ofNat 64 (b + j) <<< 4) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]) ∗
        (sigp ↦ₛ sig.take (16 * b + 16 * j)) ∗
        ((sigp + BitVec.ofNat 64 (16 * b + 16 * j + 16)) ↦ₛ sig.drop (16 * b + 16 * j + 16)) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [h01, hsp1]) (by rw [h21, hsp1]) e20 e22 e27 ?_)
    · simp only [PairF, TabF]; rw [hsp1]; ac_rfl
    intro s' hpc' hrun' hal' hsp' hx26' hk'
    refine sepWP_of_pre_eq ?_ (hnext s' (by rw [hpc', h191]) hrun' hal' (hsp'.trans hsp1)
      (by rw [hk'.1 19#5 (by decide), h191]) (by rw [hx26', hx26])
      (hkS.trans (KeepRegs.mono (by decide) hk')))
    simp only [CInv, PairF, TabF, Climb16.up, hodd, ↓reduceIte]
    rw [hsp1, pointsToBytes_focus sigp sig (16 * b + 16 * j) 16 (by omega), hd, ← hsh]
    ac_rfl
  · rw [if_neg hodd] at hpc1
    refine sepWP_of_pre_eq ?_ (ceven hmc h16 s1 seedp a seed node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15] hseed hnode rfl
      layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))
      (((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ ((s.sp + 144#64) ↦₆₄ sigp) ∗
        ((s.sp + 136#64) ↦₆₄ tree) ∗ ((s.sp + 132#64) ↦₃₂ typ) ∗
        ((sigp + BitVec.ofNat 64 (b + j) <<< 4) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]) ∗
        (sigp ↦ₛ sig.take (16 * b + 16 * j)) ∗
        ((sigp + BitVec.ofNat 64 (16 * b + 16 * j + 16)) ↦ₛ sig.drop (16 * b + 16 * j + 16)) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [h01, hsp1]) (by rw [h21, hsp1]) e20 e22 e27 ?_)
    · simp only [PairF, TabF]; rw [hsp1]; ac_rfl
    intro s' hpc' hrun' hal' hsp' hx26' hk'
    refine sepWP_of_pre_eq ?_ (hnext s' (by rw [hpc', h191]) hrun' hal' (hsp'.trans hsp1)
      (by rw [hk'.1 19#5 (by decide), h191]) (by rw [hx26', hx26])
      (hkS.trans (KeepRegs.mono (by decide) hk')))
    simp only [CInv, PairF, TabF, Climb16.up, hodd, ↓reduceIte]
    rw [hsp1, pointsToBytes_focus sigp sig (16 * b + 16 * j) 16 (by omega), hd, ← hsh]
    ac_rfl

theorem climbR_ti (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (base j m : Nat) (node : List (BitVec 8)) (ti : Nat) :
    (Climb16.climbR seed layer tree typ kp sig base j m node ti).2 ≤ ti := by
  induction m generalizing j node ti with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [Climb16.climbR_succ]; exact Nat.le_trans (ih _ _ _) (Nat.div_le_self _ _)

set_option maxHeartbeats 16000000 in
/-- The climb loop from `0x22ba90` for `rem ≥ 1` levels starting at height `j`. -/
theorem cloop (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (sigp seedp a tree : BitVec 64) (sig seed node junk : List (BitVec 8))
    (hseed : seed.length = 16) (hnode : node.length = 16) (hjunk : junk.length = 16)
    (layer typ kp : BitVec 32) (l0 : BitVec 32) (t0 : BitVec 64) (ty0 k0 h0 i0 : BitVec 32)
    (b j rem ti : Nat) (hrem : 0 < rem) (ha : a = BitVec.ofNat 64 (j + rem))
    (hj : j + rem < 2 ^ 32)
    (hbnd : 16 * b + 16 * (j + rem) ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ba90#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j)
    (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 b)
    (h26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ti)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 416#64) (h22 : s.readReg64 (.gpr 22#5) = s.sp + 400#64)
    (h27 : s.readReg64 (.gpr 27#5) = s.sp + 464#64)
    (h25 : (s.readReg64 (.gpr 25#5)).truncate 32 = layer)
    (h29 : (s.readReg64 (.gpr 29#5)).truncate 32 = kp)
    (hnext : ∀ s' : State, ∀ junk' : List (BitVec 8), junk'.length = 16 →
      s'.pc = 0x22bdc4#64 →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (j + rem) →
      s'.readReg64 (.gpr 26#5) =
        BitVec.ofNat 64 (Climb16.climbR seed layer tree typ kp sig (16 * b) j rem node ti).2 →
      KeepRegs KS s s' →
      SepWP Harness.Text.textProg target s'
        (CInv s.sp sigp seedp a sig seed tree typ
          (Climb16.climbR seed layer tree typ kp sig (16 * b) j rem node ti).1 junk'
          layer tree typ kp (BitVec.ofNat 32 (j + rem))
          (BitVec.ofNat 32 (Climb16.climbR seed layer tree typ kp sig (16 * b) j rem node ti).2) F)
        post) :
    SepWP Harness.Text.textProg target s
      (CInv s.sp sigp seedp a sig seed tree typ node junk l0 t0 ty0 k0 h0 i0 F) post := by
  obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
  refine cstep hmc h16 s sigp seedp a tree sig seed node junk hseed hnode hjunk layer typ kp
    l0 t0 ty0 k0 h0 i0 b j ti (by omega) hsl hti F target post hpc hrun hal h19 h24 h26 h20 h22
    h27 h25 h29 ?_
  intro s' hpc' hrun' hal' hsp' h19' h26' hk'
  have hup := Climb16.up_length seed layer tree typ kp j ti node
    (ProofLib.ByteSlice.slice sig (16 * b + 16 * j) 16)
  have hsl' := ProofLib.ByteSlice.slice_length sig (16 * b + 16 * j) 16 (by omega)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [if_pos (by rw [ha])] at hpc'
    refine sepWP_of_pre_eq ?_ (hnext s' _ hsl' hpc' hrun' hal' hsp'
      (by rw [h19'])
      (by rw [h26', Climb16.climbR_succ]; rfl) hk')
    rw [Climb16.climbR_succ]
    rfl
  · rw [if_neg (by
      rw [ha]; intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega)] at hpc'
    have hti' : ti / 2 < 2 ^ 32 := by omega
    refine cloop hmc h16 s' sigp seedp a tree sig seed _ _ hseed hup hsl' layer typ kp
      layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) b (j + 1) r (ti / 2) hr
      (by rw [ha, show j + 1 + r = j + (r + 1) by omega]) (by omega) (by omega) hsl hti'
      F target post hpc' hrun' hal' h19'
      (by rw [hk'.1 24#5 (by decide), h24])
      h26'
      (by rw [hk'.1 20#5 (by decide), h20, hsp'])
      (by rw [hk'.1 22#5 (by decide), h22, hsp'])
      (by rw [hk'.1 27#5 (by decide), h27, hsp'])
      (by rw [hk'.1 25#5 (by decide), h25])
      (by
        have e : s'.readReg64 (.gpr 29#5) = s.readReg64 (.gpr 29#5) := by
          simpa [wp_norm] using hk'.2.1
        rw [e, h29]) ?_ |> sepWP_of_pre_eq (by rw [hsp'])
    intro s'' junk'' hj'' hpc'' hrun'' hal'' hsp'' h19'' h26'' hk''
    refine sepWP_of_pre_eq ?_ (hnext s'' junk'' hj'' hpc'' hrun'' hal'' (hsp''.trans hsp')
      (by rw [h19'', show j + 1 + r = j + (r + 1) by omega])
      (by rw [h26'', Climb16.climbR_succ])
      (hk'.trans hk''))
    rw [hsp', Climb16.climbR_succ, show j + 1 + r = j + (r + 1) by omega]
termination_by rem
decreasing_by omega

end Harness.Shake.Fpk16
