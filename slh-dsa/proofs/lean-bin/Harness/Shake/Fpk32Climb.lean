/-
`fors_pk_from_sig::<32>`'s climb loop (`0x230c30`): one level of a FORS authentication path per
pass: the path block loaded into `sp + 0x160`, the pair address at `sp + 0x180`, then the inlined
`thash` (`start::<32>`, two 32-byte absorbs in the order the index bit gives, `finish`, the
squeeze into `sp + 0x340`) and the new node copied back to `sp + 0x140`.
-/
import Harness.Shake.Fpk32Fin
import Harness.Shake.Fpk32Loops
import Harness.Shake.Fpk32Head
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Adrs
  Harness.Shake.Start16 Harness.Shake.Xmss16

namespace Harness.Shake.Fpk32

arm64_proof_prelude

theorem words4R (a w0 w1 w2 w3 : BitVec 64) (R : SepProp) :
    ((a ↦ₛ (unpack64 w0 ++ unpack64 w1 ++ unpack64 w2 ++ unpack64 w3)) ∗ R) =
      ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ ((a + 16#64) ↦₆₄ w2) ∗ ((a + 24#64) ↦₆₄ w3) ∗ R) := by
  rw [Wots32.words4]; simp only [sepConj_assoc]

/-- The first four lanes of a permuted block are the first 32 output bytes. -/
theorem fin32_bytes (L : Sponge.Lanes) (k : Nat) (l0 l1 l2 l3 : BitVec 64) (t : List (BitVec 64))
    (h : Ref.keccakF (Sponge.pad L k) = l0 :: l1 :: l2 :: l3 :: t) :
    Sponge.finishRef L k 32 = unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3 := by
  unfold Sponge.finishRef
  rw [h]
  simp [Sponge.sqz, Sponge.byteAt, unpack64, Thash24.tbyte0, Thash24.tshift_ext]

/-- The copy at `sp + 624` after the squeeze, as a 208-byte region. -/
theorem area624 (x c0 c1 c2 c3 v : BitVec 64) (t : List (BitVec 64)) (ht : t.length = 21) :
    ((x + 624#64) ↦₆₄ c0) ∗ ((x + 624#64 + 8#64) ↦₆₄ c1) ∗ ((x + 624#64 + 16#64) ↦₆₄ c2) ∗
      ((x + 624#64 + 24#64) ↦₆₄ c3) ∗ ((x + 656#64) ↦₆₄* t) ∗ ((x + 824#64) ↦₆₄ v) ⊢
      memRegion (x + 624#64) 208 := by
  have e : ((x + 624#64) ↦₆₄ c0) ∗ ((x + 624#64 + 8#64) ↦₆₄ c1) ∗ ((x + 624#64 + 16#64) ↦₆₄ c2) ∗
      ((x + 624#64 + 24#64) ↦₆₄ c3) ∗ ((x + 656#64) ↦₆₄* t) ∗ ((x + 824#64) ↦₆₄ v) =
      ((x + 624#64) ↦ₛ unpackL ((c0 :: c1 :: c2 :: c3 :: t) ++ [v])) := by
    rw [← sponge_bytes _ _ (by simp [ht]) v, pointsToWords64_cons, pointsToWords64_cons,
      pointsToWords64_cons, pointsToWords64_cons]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [e]
  exact pointsToBytes_entails_memRegion_of_length (by simp [unpackL_length, ht])

/-- Any 32 bytes as two 128-bit cells. -/
theorem buf128 (a b : BitVec 64) (ob : List (BitVec 8)) (hob : ob.length = 32) (R : SepProp)
    (hb : a + 16#64 = b) :
    ∃ z0 z1 : BitVec 128, ((a ↦ₛ ob) ∗ R) = ((a ↦₁₂₈ z0) ∗ (b ↦₁₂₈ z1) ∗ R) := by
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, rfl⟩ := Climb32.len32 ob hob
  refine ⟨Xpk16.pk8 d8 d9 d10 d11 d12 d13 d14 d15 ++ Xpk16.pk8 d0 d1 d2 d3 d4 d5 d6 d7,
    Xpk16.pk8 d24 d25 d26 d27 d28 d29 d30 d31 ++ Xpk16.pk8 d16 d17 d18 d19 d20 d21 d22 d23, ?_⟩
  rw [Thash32.t128 a (a + 8#64) _ _ rfl, Thash32.t128 b (b + 8#64) _ _ rfl, ← quad_bytes, ← hb]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-- A 32-byte hash as two 128-bit cells. -/
theorem w128 (a b l0 l1 l2 l3 : BitVec 64) (R : SepProp) (hb : a + 16#64 = b) :
    ((a ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3)) ∗ R) =
      ((a ↦₁₂₈ (l1 ++ l0)) ∗ (b ↦₁₂₈ (l3 ++ l2)) ∗ R) := by
  rw [words4R, Thash32.t128 a (a + 8#64) l0 l1 rfl, Thash32.t128 b (b + 8#64) l2 l3 rfl, ← hb]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

set_option maxHeartbeats 64000000 in
/-- `0x230fa0` from a zeroed buffer, the 32 squeezed bytes as a block. -/
theorem sqeZ (s : State) (p l0 l1 l2 l3 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x230fa0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hp : s.readReg64 (.gpr 28#5) = p)
    (hbuf : s.readReg64 (.gpr 21#5) = s.sp + 832#64)
    (hnext : ∀ s' : State, s'.pc = 0x230c18#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegsV KC s s' →
      SepWP Harness.Text.textProg target s'
        (((p ↦₆₄ l0) ∗ ((p + 8#64) ↦₆₄ l1) ∗ ((p + 16#64) ↦₆₄ l2) ∗ ((p + 24#64) ↦₆₄ l3)) ∗
         ((s.sp + 832#64) ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((p ↦₆₄ l0) ∗ ((p + 8#64) ↦₆₄ l1) ∗ ((p + 16#64) ↦₆₄ l2) ∗ ((p + 24#64) ↦₆₄ l3)) ∗
       ((s.sp + 832#64) ↦₆₄ 0#64) ∗ ((s.sp + 840#64) ↦₆₄ 0#64) ∗ ((s.sp + 848#64) ↦₆₄ 0#64) ∗
       ((s.sp + 856#64) ↦₆₄ 0#64) ∗ F) post := by
  rw [Thash32.tword (s.sp + 832#64) 0#64, Thash32.tword (s.sp + 840#64) 0#64,
    Thash32.tword (s.sp + 848#64) 0#64, Thash32.tword (s.sp + 856#64) 0#64]
  refine sepWP_of_pre_eq ?_ (sqe s p l0 l1 l2 l3 ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8)
    F target post hpc hrun hal hp hbuf ?_)
  · simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  intro s' d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 hpc' hrun' hal' hsp' hk'
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp' hk')
  rw [words4R, Thash32.tword (s.sp + 832#64) l0, Thash32.tword (s.sp + 832#64 + 8#64) l1,
    Thash32.tword (s.sp + 832#64 + 16#64) l2, Thash32.tword (s.sp + 832#64 + 24#64) l3]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]


set_option maxHeartbeats 64000000 in
/-- `0x231044` from a zeroed buffer, the 32 squeezed bytes as a block. -/
theorem sqoZ (s : State) (p l0 l1 l2 l3 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231044#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hp : s.readReg64 (.gpr 28#5) = p)
    (hbuf : s.readReg64 (.gpr 21#5) = s.sp + 832#64)
    (hnext : ∀ s' : State, s'.pc = 0x230c18#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegsV KC s s' →
      SepWP Harness.Text.textProg target s'
        (((p ↦₆₄ l0) ∗ ((p + 8#64) ↦₆₄ l1) ∗ ((p + 16#64) ↦₆₄ l2) ∗ ((p + 24#64) ↦₆₄ l3)) ∗
         ((s.sp + 832#64) ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((p ↦₆₄ l0) ∗ ((p + 8#64) ↦₆₄ l1) ∗ ((p + 16#64) ↦₆₄ l2) ∗ ((p + 24#64) ↦₆₄ l3)) ∗
       ((s.sp + 832#64) ↦₆₄ 0#64) ∗ ((s.sp + 840#64) ↦₆₄ 0#64) ∗ ((s.sp + 848#64) ↦₆₄ 0#64) ∗
       ((s.sp + 856#64) ↦₆₄ 0#64) ∗ F) post := by
  rw [Thash32.tword (s.sp + 832#64) 0#64, Thash32.tword (s.sp + 840#64) 0#64,
    Thash32.tword (s.sp + 848#64) 0#64, Thash32.tword (s.sp + 856#64) 0#64]
  refine sepWP_of_pre_eq ?_ (sqo s p l0 l1 l2 l3 ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8)
    F target post hpc hrun hal hp hbuf ?_)
  · simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  intro s' d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 hpc' hrun' hal' hsp' hk'
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp' hk')
  rw [words4R, Thash32.tword (s.sp + 832#64) l0, Thash32.tword (s.sp + 832#64 + 8#64) l1,
    Thash32.tword (s.sp + 832#64 + 16#64) l2, Thash32.tword (s.sp + 832#64 + 24#64) l3]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

set_option maxHeartbeats 16000000 in
/-- `0x230c18`: the squeezed node copied to `sp + 0x140`, the index halved into `x29`, the level
counter checked against `a`. -/
theorem ctail (s : State) (a l0 l1 l2 l3 : BitVec 64) (node : List (BitVec 8))
    (hnode : node.length = 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x230c18#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State,
      s'.pc = (if s.readReg64 (.gpr 25#5) = a then 0x231094#64 else 0x230c30#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 29#5) = ((s.readReg64 (.gpr 26#5)).setWidth 32).setWidth 64 →
      KeepRegsV KC s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 832#64) ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3)) ∗
         ((s.sp + 320#64) ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3)) ∗
         ((s.sp + 48#64) ↦₆₄ a) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 832#64) ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3)) ∗
       ((s.sp + 320#64) ↦ₛ node) ∗ ((s.sp + 48#64) ↦₆₄ a) ∗ F) post := by
  have hcode := fpk32_hasCode
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, rfl⟩ := Climb32.len32 node hnode
  rw [words4R (s.sp + 832#64), ← quad_bytes (s.sp + 320#64) d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  wp_sym_steps 6
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [words4R, words4R]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KC, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]


/-- What the pair hash carries besides the node and the path block. -/
abbrev PairF (sp seedp a : BitVec 64) (seed ob : List (BitVec 8)) (layer : BitVec 32)
    (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (F : SepProp) : SepProp :=
  ((sp + 104#64) ↦₆₄ seedp) ∗ (seedp ↦ₛ seed) ∗ At (sp + 384#64) layer tree typ kp w2 w3 ∗
  memRegion (sp + 416#64) 208 ∗ memRegion (sp + 624#64) 208 ∗ ((sp + 832#64) ↦ₛ ob) ∗
  ((sp + 48#64) ↦₆₄ a) ∗ Tables ∗ rc ∗ stackFrameAt sp 512 ∗ F

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- The even pair hash (`0x230db4`): `start::<32>`, absorb node then path block, `finish`, the
squeeze, the new node at `sp + 0x140`. -/
theorem ceven (hmc : MemcpyOk)
    (h32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 Start32.start32Spec)
    (s : State) (seedp a : BitVec 64) (seed node auth ob : List (BitVec 8))
    (hseed : seed.length = 32) (hnode : node.length = 32) (hauth : auth.length = 32)
    (hob : ob.length = 32)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x230db4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 416#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 384#64)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 352#64) (h21 : s.readReg64 (.gpr 21#5) = s.sp + 832#64)
    (h22 : s.readReg64 (.gpr 22#5) = s.sp + 320#64) (h24 : s.readReg64 (.gpr 24#5) = s.sp + 416#64)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 624#64)
    (hnext : ∀ s' : State,
      s'.pc = (if s.readReg64 (.gpr 25#5) = a then 0x231094#64 else 0x230c30#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 29#5) = ((s.readReg64 (.gpr 26#5)).setWidth 32).setWidth 64 →
      KeepRegsV KC s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 320#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++
            (node ++ auth)) 32) ∗
         ((s.sp + 352#64) ↦ₛ auth) ∗
         PairF s.sp seedp a seed (Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++
            (node ++ auth)) 32) layer tree typ kp w2 w3 F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 320#64) ↦ₛ node) ∗ ((s.sp + 352#64) ↦ₛ auth) ∗
        PairF s.sp seedp a seed ob layer tree typ kp w2 w3 F) post := by
  have hcode := fpk32_hasCode
  simp only [PairF]
  wp_sym_steps 2
  refine sepWP_of_pre_eq ?_ (Thash32.call_start h32 _ (s.sp + 416#64) seedp (s.sp + 384#64)
    seed hseed layer tree typ kp w2 w3
    (((s.sp + 320#64) ↦ₛ node) ∗ ((s.sp + 352#64) ↦ₛ auth) ∗ ((s.sp + 104#64) ↦₆₄ seedp) ∗
      memRegion (s.sp + 624#64) 208 ∗ ((s.sp + 832#64) ↦ₛ ob) ∗ ((s.sp + 48#64) ↦₆₄ a) ∗ F)
    0x230dbc#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
  rw [show (((s.writeReg64 (Reg.gpr 1#5) seedp).writeReg64 (Reg.gpr 30#5) 0x230dbc#64).setPC
    0x2311f4#64).sp = sf.sp from by simp [wp_norm, hspf]]
  rw [← hspf, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split sf.sp 176 336]
  have e616 : sf.sp + 416#64 + 200#64 = sf.sp + 616#64 := by rw [BitVec.add_assoc]; rfl
  rw [e616]
  wp_sym_steps 3
  have hA0 := Start32.result_length seed layer tree typ kp w2 w3
  have hk0 : (Start32.result seed layer tree typ kp w2 w3).2 < 136 :=
    Sponge.absorbL_pos _ _ (by decide)
  refine sepWP_of_pre_eq ?_ (ea_loop node hnode 31 _ (sf.sp + 416#64) (sf.sp + 320#64)
    (Start32.result seed layer tree typ kp w2 w3).1 (Start32.result seed layer tree typ kp w2 w3).2 0
    (((sf.sp + 352#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ At (sf.sp + 384#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 104#64) ↦₆₄ seedp) ∗
      memRegion (sf.sp + 624#64) 208 ∗ ((sf.sp + 832#64) ↦ₛ ob) ∗ ((sf.sp + 48#64) ↦₆₄ a) ∗ F)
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
  generalize hres : Start32.result seed layer tree typ kp w2 w3 = res at *
  generalize hf1 : Sponge.absorbL (res.1, res.2) node = f1 at *
  simp only [Prod.eta] at hf1
  have hA1 : f1.1.length = 25 := by rw [← hf1]; exact Sponge.absorbL_length _ _ hA0
  have hk1 : f1.2 < 136 := by rw [← hf1]; exact Sponge.absorbL_pos _ _ hk0
  wp_sym_steps 2
  refine sepWP_of_pre_eq ?_ (eb_loop auth hauth 31 _ (sf.sp + 416#64) (sf.sp + 352#64) f1.1 f1.2 0
    (((sf.sp + 320#64) ↦ₛ node) ∗ (seedp ↦ₛ seed) ∗ At (sf.sp + 384#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 104#64) ↦₆₄ seedp) ∗
      memRegion (sf.sp + 624#64) 208 ∗ ((sf.sp + 832#64) ↦ₛ ob) ∗ ((sf.sp + 48#64) ↦₆₄ a) ∗ F)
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
  have hkk : (BitVec.ofNat 64 f2.2).toNat = f2.2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hs3 : s3.sp = sf.sp := hsp3.trans hsp2
  have e28 : s3.readReg64 (.gpr 28#5) = s3.sp + 624#64 := by
    rw [hk3.1 28#5 (by decide)]; simp only [wp_norm]; rw [hk2.1 28#5 (by decide)]
    simp only [wp_norm]; rw [c28, h28, hs3, hspf]
  obtain ⟨z0, z1, hz⟩ := buf128 (s3.sp + 832#64) (s3.sp + 848#64) ob hob
    (rc ∗ stackFrameAt s3.sp 176 ∗ (((sf.sp + 320#64) ↦ₛ node) ∗ ((sf.sp + 352#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗
      At (sf.sp + 384#64) layer tree typ kp w2 w3 ∗ Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗
      ((sf.sp + 104#64) ↦₆₄ seedp) ∗ ((sf.sp + 48#64) ↦₆₄ a) ∗ F)) (by rw [BitVec.add_assoc]; rfl)
  refine sepWP_of_pre_eq ?_ (ffinE hmc s3 f2.1 hA2 (BitVec.ofNat 64 f2.2) (by rw [hkk]; exact hfp2)
    z0 z1 (((sf.sp + 320#64) ↦ₛ node) ∗ ((sf.sp + 352#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗
      At (sf.sp + 384#64) layer tree typ kp w2 w3 ∗ Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗
      ((sf.sp + 104#64) ↦₆₄ seedp) ∗ ((sf.sp + 48#64) ↦₆₄ a) ∗ F) target post hpc3 hrun3 hal3 e28 ?_)
  · rw [← hz]; simp only [Inv_eb, wp_norm]
    rw [hs3, hsp2, ← sponge_bytes (sf.sp + 416#64) f2.1 hA2, e616]; ac_rfl
  intro s4 hpc4 hrun4 hal4 hsp4 hk4
  rw [hkk, hs3]
  have hA3 : (Ref.keccakF (Sponge.pad f2.1 f2.2)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA2])
  obtain ⟨l0, l1, l2, l3, t, hlt⟩ : ∃ l0 l1 l2 l3 t, Ref.keccakF (Sponge.pad f2.1 f2.2) = l0 :: l1 :: l2 :: l3 :: t := by
    match Ref.keccakF (Sponge.pad f2.1 f2.2), hA3 with
    | l0 :: l1 :: l2 :: l3 :: t, _ => exact ⟨l0, l1, l2, l3, t, rfl⟩
  have ht21 : t.length = 21 := by rw [hlt] at hA3; simpa using hA3
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  have hs4 : s4.sp = sf.sp := hsp4.trans hs3
  have hp4 : s4.readReg64 (.gpr 28#5) = sf.sp + 624#64 := by
    rw [hk4.1 28#5 (by decide), e28, hs3]
  have hb4 : s4.readReg64 (.gpr 21#5) = s4.sp + 832#64 := by
    rw [hk4.1 21#5 (by decide), hk3.1 21#5 (by decide)]; simp only [wp_norm]
    rw [hk2.1 21#5 (by decide)]; simp only [wp_norm]; rw [c21, h21, hs4, hspf]
  refine sepWP_of_pre_eq ?_ (sqeZ s4 (sf.sp + 624#64) l0 l1 l2 l3
    (((sf.sp + 656#64) ↦₆₄* t) ∗ ((sf.sp + 824#64) ↦₆₄ BitVec.ofNat 64 f2.2) ∗
      ((sf.sp + 416#64) ↦ₛ unpackL (f2.1 ++ [BitVec.ofNat 64 f2.2])) ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      (((sf.sp + 320#64) ↦ₛ node) ∗ ((sf.sp + 352#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗
      At (sf.sp + 384#64) layer tree typ kp w2 w3 ∗ Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗
      ((sf.sp + 104#64) ↦₆₄ seedp) ∗ ((sf.sp + 48#64) ↦₆₄ a) ∗ F)) target post hpc4 hrun4 hal4 hp4 hb4 ?_)
  · rw [hs4]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  intro s5 hpc5 hrun5 hal5 hsp5 hk5
  have hs5 : s5.sp = sf.sp := hsp5.trans hs4
  refine sepWP_of_pre_eq ?_ (ctail s5 a l0 l1 l2 l3 node hnode
    (((sf.sp + 624#64) ↦₆₄ l0) ∗ ((sf.sp + 624#64 + 8#64) ↦₆₄ l1) ∗ ((sf.sp + 624#64 + 16#64) ↦₆₄ l2) ∗
      ((sf.sp + 624#64 + 24#64) ↦₆₄ l3) ∗
      ((sf.sp + 656#64) ↦₆₄* t) ∗ ((sf.sp + 824#64) ↦₆₄ BitVec.ofNat 64 f2.2) ∗
      ((sf.sp + 416#64) ↦ₛ unpackL (f2.1 ++ [BitVec.ofNat 64 f2.2])) ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      (((sf.sp + 352#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗
      At (sf.sp + 384#64) layer tree typ kp w2 w3 ∗ Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗
      ((sf.sp + 104#64) ↦₆₄ seedp) ∗ F)) target post hpc5 hrun5 hal5 ?_)
  · simp only [hs5, hs4, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  intro s6 hpc6 hrun6 hal6 hsp6 hx296 hk6
  have hr : ∀ r ∈ [19#5, 21#5, 23#5, 25#5, 26#5, 27#5, 28#5],
      s5.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h <;> subst h <;>
      (rw [hk5.1 _ (by decide), hk4.1 _ (by decide), hk3.1 _ (by decide)]; simp only [wp_norm];
       rw [hk2.1 _ (by decide)]; simp only [wp_norm]; assumption)
  have hkeep : KeepRegsV KC s s6 := by
    refine ⟨fun r hr' => ?_, trivial, ?_⟩
    · simp only [KC, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rw [hk6.1 r (by simp only [KC]; simp [hr'])]
      rcases hr' with h | h | h | h | h | h | h | h | h | h <;> subst h
      · exact hr _ (by decide)
      · rw [hk5.1 _ (by decide), hk4.1 _ (by decide), hx203, h20, hspf]
      · exact hr _ (by decide)
      · rw [hk5.1 _ (by decide), hk4.1 _ (by decide), hk3.1 _ (by decide)]; simp only [wp_norm]
        rw [hx222, h22, hspf]
      · exact hr _ (by decide)
      · rw [hk5.1 _ (by decide), hk4.1 _ (by decide), hx243, h24, hspf]
      · exact hr _ (by decide)
      · exact hr _ (by decide)
      · exact hr _ (by decide)
      · exact hr _ (by decide)
    · rw [hk6.2.2, hk5.2.2, hk4.2.2, hk3.2.2]; simp only [wp_norm]; rw [hk2.2.2]; simp only [wp_norm]
      exact cv
  have hbytes : Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ (node ++ auth)) 32 =
      unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3 := by
    have hr0 : Sponge.absorbL (Sponge.zeroLanes, 0) (seed ++ (toSpec layer tree typ kp w2 w3).bytes) =
      res := hres
    rw [Sponge.shake256_eq, Sponge.absorbL_append, Sponge.absorbL_append, hr0, hf1, hf2]
    exact fin32_bytes _ _ _ _ _ _ _ hlt
  have hv : (unpackL (f2.1 ++ [BitVec.ofNat 64 f2.2])).length = 208 := by
    simp [unpackL_length, hA2]
  refine SepWP.weaken_pre ?_ (hnext s6
    (by rw [hpc6, hr 25#5 (by decide)]) hrun6 hal6 (by rw [hsp6, hs5, hspf])
    (by rw [hx296, hr 26#5 (by decide)]) hkeep)
  simp only [PairF]
  rw [hbytes, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split s.sp 176 336, ← hspf, hs5]
  refine Entails.trans (Entails.of_eq (?_ : _ =
    ((((sf.sp + 624#64) ↦₆₄ l0) ∗ ((sf.sp + 624#64 + 8#64) ↦₆₄ l1) ∗ ((sf.sp + 624#64 + 16#64) ↦₆₄ l2) ∗
      ((sf.sp + 624#64 + 24#64) ↦₆₄ l3) ∗
      ((sf.sp + 656#64) ↦₆₄* t) ∗ ((sf.sp + 824#64) ↦₆₄ BitVec.ofNat 64 f2.2)) ∗
     ((sf.sp + 416#64) ↦ₛ unpackL (f2.1 ++ [BitVec.ofNat 64 f2.2])) ∗
     (((sf.sp + 832#64) ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3)) ∗
      ((sf.sp + 320#64) ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3)) ∗
      ((sf.sp + 48#64) ↦₆₄ a) ∗ ((sf.sp + 352#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗
      At (sf.sp + 384#64) layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 104#64) ↦₆₄ seedp) ∗ F))))
    (Entails.trans (sepConj_mono_left (area624 sf.sp l0 l1 l2 l3 _ t ht21))
      (Entails.trans (sepConj_mono_right (sepConj_mono_left
        (pointsToBytes_entails_memRegion_of_length hv))) (Entails.of_eq ?_)))
  · ac_rfl
  · ac_rfl


set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- The odd pair hash (`0x230e20`): `start::<32>`, absorb path block then node, `finish`, the
squeeze, the new node at `sp + 0x140`. -/
theorem codd (hmc : MemcpyOk)
    (h32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 Start32.start32Spec)
    (s : State) (seedp a : BitVec 64) (seed node auth ob : List (BitVec 8))
    (hseed : seed.length = 32) (hnode : node.length = 32) (hauth : auth.length = 32)
    (hob : ob.length = 32)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x230e20#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 416#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 384#64)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 352#64) (h21 : s.readReg64 (.gpr 21#5) = s.sp + 832#64)
    (h22 : s.readReg64 (.gpr 22#5) = s.sp + 320#64) (h24 : s.readReg64 (.gpr 24#5) = s.sp + 416#64)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 624#64)
    (hnext : ∀ s' : State,
      s'.pc = (if s.readReg64 (.gpr 25#5) = a then 0x231094#64 else 0x230c30#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 29#5) = ((s.readReg64 (.gpr 26#5)).setWidth 32).setWidth 64 →
      KeepRegsV KC s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 320#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++
            (auth ++ node)) 32) ∗
         ((s.sp + 352#64) ↦ₛ auth) ∗
         PairF s.sp seedp a seed (Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++
            (auth ++ node)) 32) layer tree typ kp w2 w3 F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 320#64) ↦ₛ node) ∗ ((s.sp + 352#64) ↦ₛ auth) ∗
        PairF s.sp seedp a seed ob layer tree typ kp w2 w3 F) post := by
  have hcode := fpk32_hasCode
  simp only [PairF]
  wp_sym_steps 2
  refine sepWP_of_pre_eq ?_ (Thash32.call_start h32 _ (s.sp + 416#64) seedp (s.sp + 384#64)
    seed hseed layer tree typ kp w2 w3
    (((s.sp + 320#64) ↦ₛ node) ∗ ((s.sp + 352#64) ↦ₛ auth) ∗ ((s.sp + 104#64) ↦₆₄ seedp) ∗
      memRegion (s.sp + 624#64) 208 ∗ ((s.sp + 832#64) ↦ₛ ob) ∗ ((s.sp + 48#64) ↦₆₄ a) ∗ F)
    0x230e28#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
  rw [show (((s.writeReg64 (Reg.gpr 1#5) seedp).writeReg64 (Reg.gpr 30#5) 0x230e28#64).setPC
    0x2311f4#64).sp = sf.sp from by simp [wp_norm, hspf]]
  rw [← hspf, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split sf.sp 176 336]
  have e616 : sf.sp + 416#64 + 200#64 = sf.sp + 616#64 := by rw [BitVec.add_assoc]; rfl
  rw [e616]
  wp_sym_steps 3
  have hA0 := Start32.result_length seed layer tree typ kp w2 w3
  have hk0 : (Start32.result seed layer tree typ kp w2 w3).2 < 136 :=
    Sponge.absorbL_pos _ _ (by decide)
  refine sepWP_of_pre_eq ?_ (oa_loop auth hauth 31 _ (sf.sp + 416#64) (sf.sp + 352#64)
    (Start32.result seed layer tree typ kp w2 w3).1 (Start32.result seed layer tree typ kp w2 w3).2 0
    (((sf.sp + 320#64) ↦ₛ node) ∗ (seedp ↦ₛ seed) ∗ At (sf.sp + 384#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 104#64) ↦₆₄ seedp) ∗
      memRegion (sf.sp + 624#64) 208 ∗ ((sf.sp + 832#64) ↦ₛ ob) ∗ ((sf.sp + 48#64) ↦₆₄ a) ∗ F)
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
  generalize hres : Start32.result seed layer tree typ kp w2 w3 = res at *
  generalize hf1 : Sponge.absorbL (res.1, res.2) auth = f1 at *
  simp only [Prod.eta] at hf1
  have hA1 : f1.1.length = 25 := by rw [← hf1]; exact Sponge.absorbL_length _ _ hA0
  have hk1 : f1.2 < 136 := by rw [← hf1]; exact Sponge.absorbL_pos _ _ hk0
  wp_sym_steps 2
  refine sepWP_of_pre_eq ?_ (ob_loop node hnode 31 _ (sf.sp + 416#64) (sf.sp + 320#64) f1.1 f1.2 0
    (((sf.sp + 352#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗ At (sf.sp + 384#64) layer tree typ kp w2 w3 ∗
      Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 104#64) ↦₆₄ seedp) ∗
      memRegion (sf.sp + 624#64) 208 ∗ ((sf.sp + 832#64) ↦ₛ ob) ∗ ((sf.sp + 48#64) ↦₆₄ a) ∗ F)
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
  have hkk : (BitVec.ofNat 64 f2.2).toNat = f2.2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hs3 : s3.sp = sf.sp := hsp3.trans hsp2
  have e28 : s3.readReg64 (.gpr 28#5) = s3.sp + 624#64 := by
    rw [hk3.1 28#5 (by decide)]; simp only [wp_norm]; rw [hk2.1 28#5 (by decide)]
    simp only [wp_norm]; rw [c28, h28, hs3, hspf]
  obtain ⟨z0, z1, hz⟩ := buf128 (s3.sp + 832#64) (s3.sp + 848#64) ob hob
    (rc ∗ stackFrameAt s3.sp 176 ∗ (((sf.sp + 320#64) ↦ₛ node) ∗ ((sf.sp + 352#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗
      At (sf.sp + 384#64) layer tree typ kp w2 w3 ∗ Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗
      ((sf.sp + 104#64) ↦₆₄ seedp) ∗ ((sf.sp + 48#64) ↦₆₄ a) ∗ F)) (by rw [BitVec.add_assoc]; rfl)
  refine sepWP_of_pre_eq ?_ (ffinO hmc s3 f2.1 hA2 (BitVec.ofNat 64 f2.2) (by rw [hkk]; exact hfp2)
    z0 z1 (((sf.sp + 320#64) ↦ₛ node) ∗ ((sf.sp + 352#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗
      At (sf.sp + 384#64) layer tree typ kp w2 w3 ∗ Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗
      ((sf.sp + 104#64) ↦₆₄ seedp) ∗ ((sf.sp + 48#64) ↦₆₄ a) ∗ F) target post hpc3 hrun3 hal3 e28 ?_)
  · rw [← hz]; simp only [Inv_ob, wp_norm]
    rw [hs3, hsp2, ← sponge_bytes (sf.sp + 416#64) f2.1 hA2, e616]; ac_rfl
  intro s4 hpc4 hrun4 hal4 hsp4 hk4
  rw [hkk, hs3]
  have hA3 : (Ref.keccakF (Sponge.pad f2.1 f2.2)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA2])
  obtain ⟨l0, l1, l2, l3, t, hlt⟩ : ∃ l0 l1 l2 l3 t, Ref.keccakF (Sponge.pad f2.1 f2.2) = l0 :: l1 :: l2 :: l3 :: t := by
    match Ref.keccakF (Sponge.pad f2.1 f2.2), hA3 with
    | l0 :: l1 :: l2 :: l3 :: t, _ => exact ⟨l0, l1, l2, l3, t, rfl⟩
  have ht21 : t.length = 21 := by rw [hlt] at hA3; simpa using hA3
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  have hs4 : s4.sp = sf.sp := hsp4.trans hs3
  have hp4 : s4.readReg64 (.gpr 28#5) = sf.sp + 624#64 := by
    rw [hk4.1 28#5 (by decide), e28, hs3]
  have hb4 : s4.readReg64 (.gpr 21#5) = s4.sp + 832#64 := by
    rw [hk4.1 21#5 (by decide), hk3.1 21#5 (by decide)]; simp only [wp_norm]
    rw [hk2.1 21#5 (by decide)]; simp only [wp_norm]; rw [c21, h21, hs4, hspf]
  refine sepWP_of_pre_eq ?_ (sqoZ s4 (sf.sp + 624#64) l0 l1 l2 l3
    (((sf.sp + 656#64) ↦₆₄* t) ∗ ((sf.sp + 824#64) ↦₆₄ BitVec.ofNat 64 f2.2) ∗
      ((sf.sp + 416#64) ↦ₛ unpackL (f2.1 ++ [BitVec.ofNat 64 f2.2])) ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      (((sf.sp + 320#64) ↦ₛ node) ∗ ((sf.sp + 352#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗
      At (sf.sp + 384#64) layer tree typ kp w2 w3 ∗ Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗
      ((sf.sp + 104#64) ↦₆₄ seedp) ∗ ((sf.sp + 48#64) ↦₆₄ a) ∗ F)) target post hpc4 hrun4 hal4 hp4 hb4 ?_)
  · rw [hs4]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  intro s5 hpc5 hrun5 hal5 hsp5 hk5
  have hs5 : s5.sp = sf.sp := hsp5.trans hs4
  refine sepWP_of_pre_eq ?_ (ctail s5 a l0 l1 l2 l3 node hnode
    (((sf.sp + 624#64) ↦₆₄ l0) ∗ ((sf.sp + 624#64 + 8#64) ↦₆₄ l1) ∗ ((sf.sp + 624#64 + 16#64) ↦₆₄ l2) ∗
      ((sf.sp + 624#64 + 24#64) ↦₆₄ l3) ∗
      ((sf.sp + 656#64) ↦₆₄* t) ∗ ((sf.sp + 824#64) ↦₆₄ BitVec.ofNat 64 f2.2) ∗
      ((sf.sp + 416#64) ↦ₛ unpackL (f2.1 ++ [BitVec.ofNat 64 f2.2])) ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      (((sf.sp + 352#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗
      At (sf.sp + 384#64) layer tree typ kp w2 w3 ∗ Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗
      ((sf.sp + 104#64) ↦₆₄ seedp) ∗ F)) target post hpc5 hrun5 hal5 ?_)
  · simp only [hs5, hs4, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  intro s6 hpc6 hrun6 hal6 hsp6 hx296 hk6
  have hr : ∀ r ∈ [19#5, 21#5, 23#5, 25#5, 26#5, 27#5, 28#5],
      s5.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h <;> subst h <;>
      (rw [hk5.1 _ (by decide), hk4.1 _ (by decide), hk3.1 _ (by decide)]; simp only [wp_norm];
       rw [hk2.1 _ (by decide)]; simp only [wp_norm]; assumption)
  have hkeep : KeepRegsV KC s s6 := by
    refine ⟨fun r hr' => ?_, trivial, ?_⟩
    · simp only [KC, List.mem_cons, List.not_mem_nil, or_false] at hr'
      rw [hk6.1 r (by simp only [KC]; simp [hr'])]
      rcases hr' with h | h | h | h | h | h | h | h | h | h <;> subst h
      · exact hr _ (by decide)
      · rw [hk5.1 _ (by decide), hk4.1 _ (by decide), hk3.1 _ (by decide)]; simp only [wp_norm]
        rw [hx202, h20, hspf]
      · exact hr _ (by decide)
      · rw [hk5.1 _ (by decide), hk4.1 _ (by decide), hx223, h22, hspf]
      · exact hr _ (by decide)
      · rw [hk5.1 _ (by decide), hk4.1 _ (by decide), hx243, h24, hspf]
      · exact hr _ (by decide)
      · exact hr _ (by decide)
      · exact hr _ (by decide)
      · exact hr _ (by decide)
    · rw [hk6.2.2, hk5.2.2, hk4.2.2, hk3.2.2]; simp only [wp_norm]; rw [hk2.2.2]; simp only [wp_norm]
      exact cv
  have hbytes : Spec.shake256 (seed ++ (toSpec layer tree typ kp w2 w3).bytes ++ (auth ++ node)) 32 =
      unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3 := by
    have hr0 : Sponge.absorbL (Sponge.zeroLanes, 0) (seed ++ (toSpec layer tree typ kp w2 w3).bytes) =
      res := hres
    rw [Sponge.shake256_eq, Sponge.absorbL_append, Sponge.absorbL_append, hr0, hf1, hf2]
    exact fin32_bytes _ _ _ _ _ _ _ hlt
  have hv : (unpackL (f2.1 ++ [BitVec.ofNat 64 f2.2])).length = 208 := by
    simp [unpackL_length, hA2]
  refine SepWP.weaken_pre ?_ (hnext s6
    (by rw [hpc6, hr 25#5 (by decide)]) hrun6 hal6 (by rw [hsp6, hs5, hspf])
    (by rw [hx296, hr 26#5 (by decide)]) hkeep)
  simp only [PairF]
  rw [hbytes, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split s.sp 176 336, ← hspf, hs5]
  refine Entails.trans (Entails.of_eq (?_ : _ =
    ((((sf.sp + 624#64) ↦₆₄ l0) ∗ ((sf.sp + 624#64 + 8#64) ↦₆₄ l1) ∗ ((sf.sp + 624#64 + 16#64) ↦₆₄ l2) ∗
      ((sf.sp + 624#64 + 24#64) ↦₆₄ l3) ∗
      ((sf.sp + 656#64) ↦₆₄* t) ∗ ((sf.sp + 824#64) ↦₆₄ BitVec.ofNat 64 f2.2)) ∗
     ((sf.sp + 416#64) ↦ₛ unpackL (f2.1 ++ [BitVec.ofNat 64 f2.2])) ∗
     (((sf.sp + 832#64) ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3)) ∗
      ((sf.sp + 320#64) ↦ₛ (unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 ++ unpack64 l3)) ∗
      ((sf.sp + 48#64) ↦₆₄ a) ∗ ((sf.sp + 352#64) ↦ₛ auth) ∗ (seedp ↦ₛ seed) ∗
      At (sf.sp + 384#64) layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 104#64) ↦₆₄ seedp) ∗ F))))
    (Entails.trans (sepConj_mono_left (area624 sf.sp l0 l1 l2 l3 _ t ht21))
      (Entails.trans (sepConj_mono_right (sepConj_mono_left
        (pointsToBytes_entails_memRegion_of_length hv))) (Entails.of_eq ?_)))
  · ac_rfl
  · ac_rfl




/-- What a climb pass keeps. -/
abbrev KS : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5]

/-- The climb's memory at `0x230c30`: the head's slots, the node, the previous path block, the
signature, and the pair hash's frame. -/
abbrev CInv (sp sigp seedp a : BitVec 64) (sig seed : List (BitVec 8)) (b : Nat) (tree : BitVec 64)
    (layer typ kp : BitVec 32) (node junk ob : List (BitVec 8)) (l : BitVec 32) (t : BitVec 64)
    (ty k w2 w3 : BitVec 32) (F : SepProp) : SepProp :=
  SlotsH sp b sig.length sigp tree layer typ kp ∗ ((sp + 320#64) ↦ₛ node) ∗
  ((sp + 352#64) ↦ₛ junk) ∗ (sigp ↦ₛ sig) ∗ PairF sp seedp a seed ob l t ty k w2 w3 F

theorem shl5 (b j : Nat) (h : 32 * b + 32 * j < 2 ^ 64) :
    BitVec.ofNat 64 (b + j) <<< 5 = BitVec.ofNat 64 (32 * b + 32 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (a := b + j) (by omega)]
  rw [show (b + j) * 2 ^ 5 = 32 * b + 32 * j by omega]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- One climb pass: level `j` of the path, block read from `sig` at `32·b + 32·j`. -/
theorem cstep (hmc : MemcpyOk) (h32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 Start32.start32Spec)
    (s : State) (sigp seedp a tree : BitVec 64) (sig seed node junk ob : List (BitVec 8))
    (hseed : seed.length = 32) (hnode : node.length = 32) (hjunk : junk.length = 32)
    (hob : ob.length = 32)
    (layer typ kp : BitVec 32) (l0 : BitVec 32) (t0 : BitVec 64) (ty0 k0 h0 i0 : BitVec 32)
    (b j ti : Nat) (hbnd : 32 * b + 32 * j + 32 ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (hti : ti < 2 ^ 32) (hj : j + 1 < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x230c30#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 j)
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 ti)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 352#64) (h21 : s.readReg64 (.gpr 21#5) = s.sp + 832#64)
    (h22 : s.readReg64 (.gpr 22#5) = s.sp + 320#64) (h24 : s.readReg64 (.gpr 24#5) = s.sp + 416#64)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 624#64)
    (hnext : ∀ s' : State,
      s'.pc = (if BitVec.ofNat 64 (j + 1) = a then 0x231094#64 else 0x230c30#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (j + 1) →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegsV KS s s' →
      SepWP Harness.Text.textProg target s'
        (CInv s.sp sigp seedp a sig seed b tree layer typ kp
          (Climb32.up seed layer tree typ kp j ti node
            (ProofLib.ByteSlice.slice sig (32 * b + 32 * j) 32))
          (ProofLib.ByteSlice.slice sig (32 * b + 32 * j) 32)
          (Climb32.up seed layer tree typ kp j ti node
            (ProofLib.ByteSlice.slice sig (32 * b + 32 * j) 32))
          layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) F) post) :
    SepWP Harness.Text.textProg target s
      (CInv s.sp sigp seedp a sig seed b tree layer typ kp node junk ob l0 t0 ty0 k0 h0 i0 F) post := by
  have hauth := ProofLib.ByteSlice.slice_length sig (32 * b + 32 * j) 32 (by omega)
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, hd⟩ := Climb32.len32 _ hauth
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, rfl⟩ := Climb32.len32 junk hjunk
  have hsh := shl5 b j (by omega)
  simp only [CInv, PairF]
  rw [pointsToBytes_focus sigp sig (32 * b + 32 * j) 32 (by omega), hd, ← hsh,
    ← quad_bytes (s.sp + 352#64) e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 e30 e31,
    show s.sp + 352#64 + 8#64 = s.sp + 360#64 from by rw [BitVec.add_assoc]; rfl,
    show s.sp + 352#64 + 16#64 = s.sp + 368#64 from by rw [BitVec.add_assoc]; rfl,
    show s.sp + 352#64 + 24#64 = s.sp + 376#64 from by rw [BitVec.add_assoc]; rfl, ← cells_at]
  refine sepWP_of_pre_eq ?_ (chead s sigp tree t0 (Xpk16.pk8 e0 e1 e2 e3 e4 e5 e6 e7) (Xpk16.pk8 e8 e9 e10 e11 e12 e13 e14 e15)
    (Xpk16.pk8 e16 e17 e18 e19 e20 e21 e22 e23) (Xpk16.pk8 e24 e25 e26 e27 e28 e29 e30 e31) layer typ kp l0 ty0 k0 h0 i0 b j ti sig.length
    (by omega) hsl hti hj d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31
    (((s.sp + 320#64) ↦ₛ node) ∗ (sigp ↦ₛ sig.take (32 * b + 32 * j)) ∗
      ((sigp + BitVec.ofNat 64 (32 * b + 32 * j + 32)) ↦ₛ sig.drop (32 * b + 32 * j + 32)) ∗
      ((s.sp + 104#64) ↦₆₄ seedp) ∗ (seedp ↦ₛ seed) ∗ memRegion (s.sp + 416#64) 208 ∗
      memRegion (s.sp + 624#64) 208 ∗ ((s.sp + 832#64) ↦ₛ ob) ∗ ((s.sp + 48#64) ↦₆₄ a) ∗ Tables ∗ rc ∗
      stackFrameAt s.sp 512 ∗ F)
    target post hpc hrun hal h25 h29 ?_)
  · ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 h01 h02 h251 h261 hk1
  have hx29 : ((s1.readReg64 (.gpr 26#5)).setWidth 32).setWidth 64 = BitVec.ofNat 64 (ti / 2) := by
    rw [h261]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hkS : KeepRegsV KS s s1 := KeepRegsV.mono (by decide) hk1
  have e20 : s1.readReg64 (.gpr 20#5) = s1.sp + 352#64 := by rw [hk1.1 20#5 (by decide), h20, hsp1]
  have e21 : s1.readReg64 (.gpr 21#5) = s1.sp + 832#64 := by rw [hk1.1 21#5 (by decide), h21, hsp1]
  have e22 : s1.readReg64 (.gpr 22#5) = s1.sp + 320#64 := by rw [hk1.1 22#5 (by decide), h22, hsp1]
  have e24 : s1.readReg64 (.gpr 24#5) = s1.sp + 416#64 := by rw [hk1.1 24#5 (by decide), h24, hsp1]
  have e28 : s1.readReg64 (.gpr 28#5) = s1.sp + 624#64 := by rw [hk1.1 28#5 (by decide), h28, hsp1]
  by_cases hodd : ti % 2 = 1
  · rw [if_pos hodd] at hpc1
    refine sepWP_of_pre_eq ?_ (codd hmc h32 s1 seedp a seed node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31] ob hseed hnode rfl hob
      layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))
      (SlotsH s.sp b sig.length sigp tree layer typ kp ∗
        ((sigp + BitVec.ofNat 64 (b + j) <<< 5) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31]) ∗
        (sigp ↦ₛ sig.take (32 * b + 32 * j)) ∗
        ((sigp + BitVec.ofNat 64 (32 * b + 32 * j + 32)) ↦ₛ sig.drop (32 * b + 32 * j + 32)) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [h01, hsp1]) (by rw [h02, hsp1]) e20 e21 e22 e24 e28 ?_)
    · simp only [PairF]; rw [hsp1]; ac_rfl
    intro s' hpc' hrun' hal' hsp' hx29' hk'
    refine sepWP_of_pre_eq ?_ (hnext s' (by rw [hpc', h251]) hrun' hal' (hsp'.trans hsp1)
      (by rw [hk'.1 25#5 (by decide), h251]) (by rw [hx29', hx29])
      (hkS.trans (KeepRegsV.mono (by decide) hk')))
    simp only [CInv, PairF, Climb32.up, hodd, ↓reduceIte]
    rw [hsp1, pointsToBytes_focus sigp sig (32 * b + 32 * j) 32 (by omega), hd, ← hsh]
    ac_rfl
  · rw [if_neg hodd] at hpc1
    refine sepWP_of_pre_eq ?_ (ceven hmc h32 s1 seedp a seed node [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31] ob hseed hnode rfl hob
      layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))
      (SlotsH s.sp b sig.length sigp tree layer typ kp ∗
        ((sigp + BitVec.ofNat 64 (b + j) <<< 5) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31]) ∗
        (sigp ↦ₛ sig.take (32 * b + 32 * j)) ∗
        ((sigp + BitVec.ofNat 64 (32 * b + 32 * j + 32)) ↦ₛ sig.drop (32 * b + 32 * j + 32)) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [h01, hsp1]) (by rw [h02, hsp1]) e20 e21 e22 e24 e28 ?_)
    · simp only [PairF]; rw [hsp1]; ac_rfl
    intro s' hpc' hrun' hal' hsp' hx29' hk'
    refine sepWP_of_pre_eq ?_ (hnext s' (by rw [hpc', h251]) hrun' hal' (hsp'.trans hsp1)
      (by rw [hk'.1 25#5 (by decide), h251]) (by rw [hx29', hx29])
      (hkS.trans (KeepRegsV.mono (by decide) hk')))
    simp only [CInv, PairF, Climb32.up, hodd, ↓reduceIte]
    rw [hsp1, pointsToBytes_focus sigp sig (32 * b + 32 * j) 32 (by omega), hd, ← hsh]
    ac_rfl



theorem climbR_ti (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig : List (BitVec 8)) (base j m : Nat) (node : List (BitVec 8)) (ti : Nat) :
    (Climb32.climbR seed layer tree typ kp sig base j m node ti).2 ≤ ti := by
  induction m generalizing j node ti with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    rw [Climb32.climbR_succ]; exact Nat.le_trans (ih _ _ _) (Nat.div_le_self _ _)

set_option maxHeartbeats 16000000 in
/-- The climb loop from `0x230c30` for `rem ≥ 1` levels starting at height `j`. -/
theorem cloop (hmc : MemcpyOk) (h32 : subroutine_ok Harness.Text.textProg 0x2311f4#64 Start32.start32Spec)
    (s : State) (sigp seedp a tree : BitVec 64) (sig seed node junk ob : List (BitVec 8))
    (hseed : seed.length = 32) (hnode : node.length = 32) (hjunk : junk.length = 32)
    (hob : ob.length = 32)
    (layer typ kp : BitVec 32) (l0 : BitVec 32) (t0 : BitVec 64) (ty0 k0 h0 i0 : BitVec 32)
    (b j rem ti : Nat) (hrem : 0 < rem) (ha : a = BitVec.ofNat 64 (j + rem))
    (hj : j + rem < 2 ^ 32)
    (hbnd : 32 * b + 32 * (j + rem) ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x230c30#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 j)
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 ti)
    (h20 : s.readReg64 (.gpr 20#5) = s.sp + 352#64) (h21 : s.readReg64 (.gpr 21#5) = s.sp + 832#64)
    (h22 : s.readReg64 (.gpr 22#5) = s.sp + 320#64) (h24 : s.readReg64 (.gpr 24#5) = s.sp + 416#64)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 624#64)
    (hnext : ∀ s' : State, ∀ junk' : List (BitVec 8), junk'.length = 32 →
      s'.pc = 0x231094#64 →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (j + rem) →
      s'.readReg64 (.gpr 29#5) =
        BitVec.ofNat 64 (Climb32.climbR seed layer tree typ kp sig (32 * b) j rem node ti).2 →
      KeepRegsV KS s s' →
      SepWP Harness.Text.textProg target s'
        (CInv s.sp sigp seedp a sig seed b tree layer typ kp
          (Climb32.climbR seed layer tree typ kp sig (32 * b) j rem node ti).1 junk'
          (Climb32.climbR seed layer tree typ kp sig (32 * b) j rem node ti).1
          layer tree typ kp (BitVec.ofNat 32 (j + rem))
          (BitVec.ofNat 32 (Climb32.climbR seed layer tree typ kp sig (32 * b) j rem node ti).2) F)
        post) :
    SepWP Harness.Text.textProg target s
      (CInv s.sp sigp seedp a sig seed b tree layer typ kp node junk ob l0 t0 ty0 k0 h0 i0 F) post := by
  obtain ⟨r, rfl⟩ : ∃ r, rem = r + 1 := ⟨rem - 1, by omega⟩
  refine cstep hmc h32 s sigp seedp a tree sig seed node junk ob hseed hnode hjunk hob layer typ kp
    l0 t0 ty0 k0 h0 i0 b j ti (by omega) hsl hti (by omega) F target post hpc hrun hal h25 h29
    h20 h21 h22 h24 h28 ?_
  intro s' hpc' hrun' hal' hsp' h25' h29' hk'
  have hup := Climb32.up_length seed layer tree typ kp j ti node
    (ProofLib.ByteSlice.slice sig (32 * b + 32 * j) 32)
  have hsl' := ProofLib.ByteSlice.slice_length sig (32 * b + 32 * j) 32 (by omega)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [if_pos (by rw [ha])] at hpc'
    refine sepWP_of_pre_eq ?_ (hnext s' _ hsl' hpc' hrun' hal' hsp'
      (by rw [h25'])
      (by rw [h29', Climb32.climbR_succ]; rfl) hk')
    rw [Climb32.climbR_succ]
    rfl
  · rw [if_neg (by
      rw [ha]; intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      omega)] at hpc'
    have hti' : ti / 2 < 2 ^ 32 := by omega
    refine cloop hmc h32 s' sigp seedp a tree sig seed _ _ _ hseed hup hsl' hup layer typ kp
      layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) b (j + 1) r (ti / 2) hr
      (by rw [ha, show j + 1 + r = j + (r + 1) by omega]) (by omega) (by omega) hsl hti'
      F target post hpc' hrun' hal' h25' h29'
      (by rw [hk'.1 20#5 (by decide), h20, hsp'])
      (by rw [hk'.1 21#5 (by decide), h21, hsp'])
      (by rw [hk'.1 22#5 (by decide), h22, hsp'])
      (by rw [hk'.1 24#5 (by decide), h24, hsp'])
      (by rw [hk'.1 28#5 (by decide), h28, hsp']) ?_ |> sepWP_of_pre_eq (by rw [hsp'])
    intro s'' junk'' hj'' hpc'' hrun'' hal'' hsp'' h25'' h29'' hk''
    refine sepWP_of_pre_eq ?_ (hnext s'' junk'' hj'' hpc'' hrun'' hal'' (hsp''.trans hsp')
      (by rw [h25'', show j + 1 + r = j + (r + 1) by omega])
      (by rw [h29'', Climb32.climbR_succ])
      (hk'.trans hk''))
    rw [hsp', Climb32.climbR_succ, show j + 1 + r = j + (r + 1) by omega]
termination_by rem
decreasing_by omega


end Harness.Shake.Fpk32
