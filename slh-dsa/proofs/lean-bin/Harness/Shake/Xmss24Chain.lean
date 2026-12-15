/-
`xmss_node::<24>`'s chain step (`0x226264` round to `0x226264` or out at `0x2263ac`): the address
of hash `j` of chain `c`, `start::<24>`, the inlined absorb of the chain value, the inlined
`finish` (copy, zero the buffer, pad, permute, squeeze 24 bytes) and the copy back into the chain
value. The loop rotates its registers: at the head `x20` is `PK.seed`, `w21` the leaf index,
`w22` the layer and `x23` the tree; the body moves them one register up and the tail back.
-/
import Harness.Shake.Xmss24Loops
import Harness.Shake.Xmss24Sq
import Harness.Shake.Thash24Ok
import Harness.Shake.Xmss16Wots
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start24
open Harness.Shake.Xmss16 (merge32 merge32R Cells cells_at mem28 at_mem sepWP_mem28 atom_weaken
  beq_succ succ_ofNat)

namespace Harness.Shake.Xmss24

arm64_proof_prelude

theorem exists_unpack64_of_length_24 {bs : List (BitVec 8)} (h : bs.length = 24) :
    ∃ w0 w1 w2 : BitVec 64,
      bs = unpack64 w0 ++ unpack64 w1 ++ unpack64 w2 ∧
      ∀ a : BitVec 64,
        (a ↦ₛ bs) = ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ ((a + 16#64) ↦₆₄ w2)) := by
  have h0 : (bs.take 16).length = 16 := by simp [h]
  have h1 : (bs.drop 16).length = 8 := by simp [h]
  obtain ⟨w0, w1, hw01, hp01⟩ := exists_unpack64_of_length_16 h0
  obtain ⟨w2, hw2⟩ := exists_unpack64_of_length_8 h1
  have hbs : bs = (unpack64 w0 ++ unpack64 w1) ++ unpack64 w2 := by
    rw [← hw01, ← hw2, List.take_append_drop]
  refine ⟨w0, w1, w2, hbs, fun a => ?_⟩
  have hsplit : bs = bs.take 16 ++ bs.drop 16 := (List.take_append_drop 16 bs).symm
  rw [hsplit, pointsToBytes_append, h0, hp01, hw2, ← pointsTo64_eq_pointsToBytes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-- Three words as their 24 byte cells. -/
theorem cells24 (b w0 w1 w2 : BitVec 64) :
    ((b ↦₆₄ w0) ∗ ((b + 8#64) ↦₆₄ w1) ∗ ((b + 16#64) ↦₆₄ w2)) =
     ((b ↦₈ w0.extractLsb' 0 8) ∗ ((b + 1#64) ↦₈ w0.extractLsb' 8 8) ∗
      ((b + 2#64) ↦₈ w0.extractLsb' 16 8) ∗ ((b + 3#64) ↦₈ w0.extractLsb' 24 8) ∗
      ((b + 4#64) ↦₈ w0.extractLsb' 32 8) ∗ ((b + 5#64) ↦₈ w0.extractLsb' 40 8) ∗
      ((b + 6#64) ↦₈ w0.extractLsb' 48 8) ∗ ((b + 7#64) ↦₈ w0.extractLsb' 56 8) ∗
      ((b + 8#64) ↦₈ w1.extractLsb' 0 8) ∗ ((b + 9#64) ↦₈ w1.extractLsb' 8 8) ∗
      ((b + 10#64) ↦₈ w1.extractLsb' 16 8) ∗ ((b + 11#64) ↦₈ w1.extractLsb' 24 8) ∗
      ((b + 12#64) ↦₈ w1.extractLsb' 32 8) ∗ ((b + 13#64) ↦₈ w1.extractLsb' 40 8) ∗
      ((b + 14#64) ↦₈ w1.extractLsb' 48 8) ∗ ((b + 15#64) ↦₈ w1.extractLsb' 56 8) ∗
      ((b + 16#64) ↦₈ w2.extractLsb' 0 8) ∗ ((b + 17#64) ↦₈ w2.extractLsb' 8 8) ∗
      ((b + 18#64) ↦₈ w2.extractLsb' 16 8) ∗ ((b + 19#64) ↦₈ w2.extractLsb' 24 8) ∗
      ((b + 20#64) ↦₈ w2.extractLsb' 32 8) ∗ ((b + 21#64) ↦₈ w2.extractLsb' 40 8) ∗
      ((b + 22#64) ↦₈ w2.extractLsb' 48 8) ∗ ((b + 23#64) ↦₈ w2.extractLsb' 56 8)) := by
  rw [Thash24.tword, Thash24.tword, Thash24.tword]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem words3 (a w0 w1 w2 : BitVec 64) :
    (a ↦ₛ (unpack64 w0 ++ unpack64 w1 ++ unpack64 w2)) =
      ((a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ ((a + 16#64) ↦₆₄ w2)) := by
  rw [pointsToBytes_append, pointsToBytes_append, List.length_append, unpack64_length,
    unpack64_length, ← pointsTo64_eq_pointsToBytes, ← pointsTo64_eq_pointsToBytes,
    ← pointsTo64_eq_pointsToBytes]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, Nat.reduceAdd]

theorem sepWP_mem24 {target : BitVec 64} {s : State} {a : BitVec 64} {R : SepProp}
    {post : State → SepProp → Prop}
    (h : ∀ d0 d1 d2 : BitVec 64,
      SepWP Harness.Text.textProg target s
        ((a ↦₆₄ d0) ∗ ((a + 8#64) ↦₆₄ d1) ∗ ((a + 16#64) ↦₆₄ d2) ∗ R) post) :
    SepWP Harness.Text.textProg target s (memRegion a 24 ∗ R) post := by
  rw [show memRegion a 24 = memRegion a (8 + (8 + 8)) from rfl,
    memRegion_split a 8 (8 + 8) (by decide),
    memRegion_split (a + BitVec.ofNat 64 8) 8 8 (by decide),
    memRegion_eight a, memRegion_eight (a + BitVec.ofNat 64 8),
    memRegion_eight (a + BitVec.ofNat 64 8 + BitVec.ofNat 64 8)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, sepConj_assoc, BitVec.add_assoc,
    BitVec.reduceAdd]
  exact SepWP.exists_elim fun x => SepWP.exists_elim fun y => SepWP.exists_elim fun z => by
    first
    | exact h x y z
    | exact h z y x
    | exact h x z y
    | exact h y x z
    | exact h y z x
    | exact h z x y

theorem f512 (x : BitVec 64) :
    stackFrameAt x 512 = stackFrameAt x 176 ∗ stackFrameAt (x - 176#64) 336 := by
  rw [show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split x 176 336]

/-- The sponge at `sp + 504` after the squeeze, as its 208 bytes. -/
theorem sponge504 (x c0 c1 c2 v : BitVec 64) (t : List (BitVec 64)) (ht : t.length = 22) :
    ((x + 504#64) ↦₆₄ c0) ∗ ((x + 512#64) ↦₆₄ c1) ∗ ((x + 520#64) ↦₆₄ c2) ∗
      ((x + 528#64) ↦₆₄* t) ∗ ((x + 704#64) ↦₆₄ v) =
    ((x + 504#64) ↦ₛ unpackL ((c0 :: c1 :: c2 :: t) ++ [v])) := by
  rw [← sponge_bytes _ _ (by simp [ht]) v, pointsToWords64_cons, pointsToWords64_cons,
    pointsToWords64_cons]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

set_option maxHeartbeats 16000000 in
/-- Address of hash `j` of chain `c`, the register rotation, then `start::<24>` into the sponge
at `sp + 296`. -/
theorem fpro (hs24 : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (s : State) (seed : List (BitVec 8)) (hseed : seed.length = 24)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ec84#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ sf : State, sf.pc = 0x22ecac#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 26#5, 27#5, 28#5] s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 296#64) ↦₆₄* (result seed ((s.readReg64 (.gpr 22#5)).truncate 32)
            (s.readReg64 (.gpr 23#5)) 0#32 ((s.readReg64 (.gpr 21#5)).truncate 32)
            ((s.readReg64 (.gpr 27#5)).truncate 32) ((s.readReg64 (.gpr 19#5)).truncate 32)).1) ∗
         ((s.sp + 296#64 + 200#64) ↦₆₄ BitVec.ofNat 64 (result seed
            ((s.readReg64 (.gpr 22#5)).truncate 32)
            (s.readReg64 (.gpr 23#5)) 0#32 ((s.readReg64 (.gpr 21#5)).truncate 32)
            ((s.readReg64 (.gpr 27#5)).truncate 32) ((s.readReg64 (.gpr 19#5)).truncate 32)).2) ∗
         (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗
         At (s.sp + 264#64) ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) 0#32
           ((s.readReg64 (.gpr 21#5)).truncate 32) ((s.readReg64 (.gpr 27#5)).truncate 32)
           ((s.readReg64 (.gpr 19#5)).truncate 32) ∗
         Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 296#64) 208 ∗ Cells (s.sp + 264#64) o0 o1 o2 o3 o4 o5 ∗
       (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  have hcode := xmss24_hasCode
  simp only [Cells]
  wp_sym_steps 10
  rw [show s.sp + 264#64 + 12#64 = s.sp + 264#64 + 8#64 + 4#64 from by bv_omega, merge32R]
  refine sepWP_of_pre_eq ?_ (Harness.Shake.Thash24.call_start hs24 _ (s.sp + 296#64)
    (s.readReg64 (.gpr 20#5)) (s.sp + 264#64) seed hseed
    ((s.readReg64 (.gpr 22#5)).truncate 32) (s.readReg64 (.gpr 23#5)) 0#32
    ((s.readReg64 (.gpr 21#5)).truncate 32) ((s.readReg64 (.gpr 27#5)).truncate 32)
    ((s.readReg64 (.gpr 19#5)).truncate 32) F 0x22ecac#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm, At]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine sepWP_of_pre_eq ?_ (hnext sf hpcf hrunf half hspf ⟨fun r hr => ?_, cfp, cv⟩)
  · simp only [wp_norm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> assumption

set_option maxHeartbeats 16000000 in
/-- The inlined `finish`: copy the sponge at `sp + 296` to `sp + 504`, zero the buffer at
`sp + 712`, pad, permute. -/
theorem ffin (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (z0 z1 z2 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ed10#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx26 : s.readReg64 (.gpr 26#5) = s.sp + 504#64)
    (hnext : ∀ s' : State, s'.pc = 0x22ed68#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 504#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 704#64) ↦₆₄ pos) ∗ ((s.sp + 296#64) ↦ₛ unpackL (A ++ [pos])) ∗
         ((s.sp + 712#64) ↦₆₄ 0#64) ∗ ((s.sp + 720#64) ↦₆₄ 0#64) ∗ ((s.sp + 728#64) ↦₆₄ 0#64) ∗
         rc ∗ stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 504#64) 208 ∗ ((s.sp + 296#64) ↦ₛ unpackL (A ++ [pos])) ∗
        ((s.sp + 712#64) ↦₆₄ z0) ∗ ((s.sp + 720#64) ↦₆₄ z1) ∗ ((s.sp + 728#64) ↦₆₄ z2) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := xmss24_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [show memRegion (s.sp + 504#64) 208 = memRegion (s.sp + 504#64) (unpackL (A ++ [pos])).length
    by rw [hbs]]
  wp_sym_steps 4
  refine call_memcpy hmc _ (s.sp + 504#64) (s.sp + 296#64) _ (by omega) _ 0x22ed20#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hbs]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← sponge_bytes _ A hA pos, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  rw [← hspf] at hx26 ⊢
  have h26 : sf.readReg64 (.gpr 26#5) = sf.sp + 504#64 := by rw [c26, hx26]
  rw [sepConj_assoc]
  wp_sym_steps 6
  have hc : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 5
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 504#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 3
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 504#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 504#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  wp_sym_steps 3
  rw [show sf.sp + 504#64 + 128#64 = sf.sp + 504#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 504#64 + 136#64 = sf.sp + 504#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 504#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 504#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 704#64) ↦₆₄ pos) ∗ ((sf.sp + 296#64) ↦ₛ unpackL (A ++ [pos])) ∗
      ((sf.sp + 712#64) ↦₆₄ 0#64) ∗ ((sf.sp + 720#64) ↦₆₄ 0#64) ∗ ((sf.sp + 728#64) ↦₆₄ 0#64) ∗ F)
    0x22ed68#64 target post ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 (hsp2.trans hspf)
    ⟨fun r hr => ?_, dfp.trans cfp, dv.trans cv⟩)
  · simp only [wp_norm, hspf]; ac_rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h
    · exact d19.trans c19
    · exact d20.trans c20
    · exact d21.trans c21
    · exact d22.trans c22
    · exact d23.trans c23
    · exact d24.trans c24
    · exact d25.trans c25
    · exact d26.trans c26
    · exact d27.trans c27
    · exact d28.trans c28

set_option maxHeartbeats 16000000 in
/-- The squeezed words back into the chain value, the registers rotated back, `j + 1`. -/
theorem fout (s : State) (l0 l1 l2 z0 z1 z2 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ec64#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State,
      s'.pc = (if (s.readReg64 (.gpr 19#5)).setWidth 32 + 1#32 = 15#32 then 0x22edb8#64
        else 0x22ec84#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = ((s.readReg64 (.gpr 19#5)).setWidth 32 + 1#32).setWidth 64 →
      KeepRegs [20#5, 21#5, 22#5, 23#5, 24#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 712#64) ↦₆₄ l0) ∗ ((s.sp + 720#64) ↦₆₄ l1) ∗ ((s.sp + 728#64) ↦₆₄ l2) ∗
         ((s.sp + 240#64) ↦₆₄ l0) ∗ ((s.sp + 248#64) ↦₆₄ l1) ∗ ((s.sp + 256#64) ↦₆₄ l2) ∗ F)
        post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 712#64) ↦₆₄ l0) ∗ ((s.sp + 720#64) ↦₆₄ l1) ∗ ((s.sp + 728#64) ↦₆₄ l2) ∗
       ((s.sp + 240#64) ↦₆₄ z0) ∗ ((s.sp + 248#64) ↦₆₄ z1) ∗ ((s.sp + 256#64) ↦₆₄ z2) ∗ F) post := by
  have hcode := xmss24_hasCode
  wp_sym_steps 8
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]
  all_goals try simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

/-- `cells24` with a frame. -/
theorem cells24R (b w0 w1 w2 : BitVec 64) (R : SepProp) :
    ((b ↦₆₄ w0) ∗ ((b + 8#64) ↦₆₄ w1) ∗ ((b + 16#64) ↦₆₄ w2) ∗ R) =
     ((b ↦₈ w0.extractLsb' 0 8) ∗
      ((b + 1#64) ↦₈ w0.extractLsb' 8 8) ∗
      ((b + 2#64) ↦₈ w0.extractLsb' 16 8) ∗
      ((b + 3#64) ↦₈ w0.extractLsb' 24 8) ∗
      ((b + 4#64) ↦₈ w0.extractLsb' 32 8) ∗
      ((b + 5#64) ↦₈ w0.extractLsb' 40 8) ∗
      ((b + 6#64) ↦₈ w0.extractLsb' 48 8) ∗
      ((b + 7#64) ↦₈ w0.extractLsb' 56 8) ∗
      ((b + 8#64) ↦₈ w1.extractLsb' 0 8) ∗
      ((b + 9#64) ↦₈ w1.extractLsb' 8 8) ∗
      ((b + 10#64) ↦₈ w1.extractLsb' 16 8) ∗
      ((b + 11#64) ↦₈ w1.extractLsb' 24 8) ∗
      ((b + 12#64) ↦₈ w1.extractLsb' 32 8) ∗
      ((b + 13#64) ↦₈ w1.extractLsb' 40 8) ∗
      ((b + 14#64) ↦₈ w1.extractLsb' 48 8) ∗
      ((b + 15#64) ↦₈ w1.extractLsb' 56 8) ∗
      ((b + 16#64) ↦₈ w2.extractLsb' 0 8) ∗
      ((b + 17#64) ↦₈ w2.extractLsb' 8 8) ∗
      ((b + 18#64) ↦₈ w2.extractLsb' 16 8) ∗
      ((b + 19#64) ↦₈ w2.extractLsb' 24 8) ∗
      ((b + 20#64) ↦₈ w2.extractLsb' 32 8) ∗
      ((b + 21#64) ↦₈ w2.extractLsb' 40 8) ∗
      ((b + 22#64) ↦₈ w2.extractLsb' 48 8) ∗
      ((b + 23#64) ↦₈ w2.extractLsb' 56 8) ∗ R) := by
  rw [Thash24.tword, Thash24.tword, Thash24.tword]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem mem712 (x w0 w1 w2 : BitVec 64) :
    ((x + 712#64) ↦₆₄ w0) ∗ ((x + 720#64) ↦₆₄ w1) ∗ ((x + 728#64) ↦₆₄ w2) ⊢
      memRegion (x + 712#64) 24 := by
  rw [show x + 720#64 = x + 712#64 + 8#64 by bv_omega, show x + 728#64 = x + 712#64 + 16#64 by bv_omega,
    ← words3]
  exact pointsToBytes_entails_memRegion_of_length (by simp)

theorem val240 (x w0 w1 w2 : BitVec 64) :
    ((x + 240#64) ↦₆₄ w0) ∗ ((x + 248#64) ↦₆₄ w1) ∗ ((x + 256#64) ↦₆₄ w2) =
      ((x + 240#64) ↦ₛ (unpack64 w0 ++ unpack64 w1 ++ unpack64 w2)) := by
  rw [show x + 248#64 = x + 240#64 + 8#64 by bv_omega, show x + 256#64 = x + 240#64 + 16#64 by bv_omega,
    ← words3]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- One hash of a WOTS+ chain: the chain value `m` at `sp + 240` becomes
`F(PK.seed, ADRS, m)` with `ADRS = (layer, tree, WOTS_HASH, i, c, j)`. -/
theorem fstep (hmc : MemcpyOk) (hs24 : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (s : State) (seed m : List (BitVec 8)) (hseed : seed.length = 24) (hm : m.length = 24)
    (layer : BitVec 32) (tree : BitVec 64) (i c j : BitVec 32)
    (al : BitVec 32) (at' : BitVec 64) (ty ak aw2 aw3 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ec84#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h28 : s.readReg64 (.gpr 28#5) = s.sp + 296#64) (h24 : s.readReg64 (.gpr 24#5) = s.sp + 712#64)
    (h26 : s.readReg64 (.gpr 26#5) = s.sp + 504#64) (h29 : s.readReg64 (.gpr 29#5) = s.sp + 240#64)
    (hl : (s.readReg64 (.gpr 22#5)).truncate 32 = layer) (ht : s.readReg64 (.gpr 23#5) = tree)
    (hi : (s.readReg64 (.gpr 21#5)).truncate 32 = i) (hc : (s.readReg64 (.gpr 27#5)).truncate 32 = c)
    (hj : (s.readReg64 (.gpr 19#5)).truncate 32 = j)
    (hnext : ∀ s' : State, s'.pc = (if j + 1#32 = 15#32 then 0x22edb8#64 else 0x22ec84#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = (j + 1#32).setWidth 64 →
      KeepRegs [20#5, 21#5, 22#5, 23#5, 24#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 240#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 0#32 i c j).bytes ++ m) 24) ∗
         At (s.sp + 264#64) layer tree 0#32 i c j ∗ memRegion (s.sp + 296#64) 208 ∗
         memRegion (s.sp + 504#64) 208 ∗ memRegion (s.sp + 712#64) 24 ∗
         (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 240#64) ↦ₛ m) ∗ At (s.sp + 264#64) al at' ty ak aw2 aw3 ∗
       memRegion (s.sp + 296#64) 208 ∗ memRegion (s.sp + 504#64) 208 ∗ memRegion (s.sp + 712#64) 24 ∗
       (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F) post := by
  rw [← cells_at (s.sp + 264#64) at' al ty ak aw2 aw3]
  refine sepWP_of_pre_eq ?_ (fpro hs24 s seed hseed at' al ty ak aw2 aw3
    (((s.sp + 240#64) ↦ₛ m) ∗ memRegion (s.sp + 504#64) 208 ∗ memRegion (s.sp + 712#64) 24 ∗ F)
    target post hpc hrun hal ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf hkf
  rw [hl, ht, hi, hc, hj]
  have hk19 := hkf.1 19#5 (by decide)
  have hk24 := hkf.1 24#5 (by decide)
  have hk26 := hkf.1 26#5 (by decide)
  have hk27 := hkf.1 27#5 (by decide)
  have hk28 := hkf.1 28#5 (by decide)
  have hk29 := hkf.2.1
  rw [← hspf, f512 sf.sp]
  have hcode := xmss24_hasCode
  have e496 : sf.sp + 296#64 + 200#64 = sf.sp + 496#64 := by bv_omega
  rw [e496]
  wp_sym_steps 3
  have hA0 := result_length seed layer tree 0#32 i c j
  have hk0 : (result seed layer tree 0#32 i c j).2 < 136 := Sponge.absorbL_pos _ _ (by decide)
  refine sepWP_of_pre_eq ?_ (fl_loop m hm 23 _ (sf.sp + 296#64) (sf.sp + 240#64)
    (result seed layer tree 0#32 i c j).1 (result seed layer tree 0#32 i c j).2 0
    ((s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ At (sf.sp + 264#64) layer tree 0#32 i c j ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ memRegion (sf.sp + 504#64) 208 ∗
      memRegion (sf.sp + 712#64) 24 ∗ F)
    _ _ hA0 hk0 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_fl, wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; rw [hk29, h29, hspf]
  · simp only [wp_norm]; rw [hk28, h28, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hx82 hx292 hx282 hk2
  simp only [wp_norm, List.drop_zero] at hsp2 hx82
  simp only [List.drop_zero]
  generalize hres : result seed layer tree 0#32 i c j = res at *
  generalize hfin : Sponge.absorbL (res.1, res.2) m = fs at *
  have hA1 : fs.1.length = 25 := by rw [← hfin]; exact Sponge.absorbL_length _ _ hA0
  have hfp : fs.2 < 136 := by rw [← hfin]; exact Sponge.absorbL_pos _ _ hk0
  have hkk : (BitVec.ofNat 64 fs.2).toNat = fs.2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hx26' : s2.readReg64 (.gpr 26#5) = s2.sp + 504#64 := by
    rw [hk2.1 26#5 (by decide)]; simp only [wp_norm]; rw [hk26, h26, hsp2, hspf]
  simp only [Inv_fl]
  wp_reframe [memRegion (sf.sp + 712#64) 24]
  refine sepWP_mem24 fun z0 z1 z2 => ?_
  refine sepWP_of_pre_eq ?_ (ffin hmc s2 fs.1 hA1 (BitVec.ofNat 64 fs.2) (by rw [hkk]; exact hfp)
    z0 z1 z2
    ((s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ At (sf.sp + 264#64) layer tree 0#32 i c j ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 240#64) ↦ₛ m) ∗ F)
    target post hpc2 hrun2 hal2 hx26' ?_)
  · rw [hsp2, ← sponge_bytes (sf.sp + 296#64) fs.1 hA1, e496]
    simp only [wp_norm, At, Tables, BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 hk3
  rw [hkk, hsp2]
  have hs3 : s3.sp = sf.sp := by rw [hsp3, hsp2]
  have hA2 : (Ref.keccakF (Sponge.pad fs.1 fs.2)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA1])
  obtain ⟨l0, l1, l2, t, hlt⟩ :
      ∃ l0 l1 l2 t, Ref.keccakF (Sponge.pad fs.1 fs.2) = l0 :: l1 :: l2 :: t := by
    match Ref.keccakF (Sponge.pad fs.1 fs.2), hA2 with
    | l0 :: l1 :: l2 :: t, _ => exact ⟨l0, l1, l2, t, rfl⟩
  have ht22 : t.length = 22 := by rw [hlt] at hA2; simpa using hA2
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, pointsToWords64_cons]
  have hx26s3 : s3.readReg64 (.gpr 26#5) = sf.sp + 504#64 := by
    rw [hk3.1 26#5 (by decide), hx26', hsp2]
  have hx24s3 : s3.readReg64 (.gpr 24#5) = s3.sp + 712#64 := by
    rw [hk3.1 24#5 (by decide), hk2.1 24#5 (by decide)]; simp only [wp_norm]
    rw [hk24, h24, hs3, hspf]
  refine sepWP_of_pre_eq ?_ (sqa s3 (sf.sp + 504#64) l0 l1 l2 ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8) ((0#64).extractLsb' 0 8) ((0#64).extractLsb' 8 8) ((0#64).extractLsb' 16 8) ((0#64).extractLsb' 24 8) ((0#64).extractLsb' 32 8) ((0#64).extractLsb' 40 8) ((0#64).extractLsb' 48 8) ((0#64).extractLsb' 56 8)
    (((sf.sp + 528#64) ↦₆₄* t) ∗ ((sf.sp + 704#64) ↦₆₄ BitVec.ofNat 64 fs.2) ∗
      ((sf.sp + 296#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ At (sf.sp + 264#64) layer tree 0#32 i c j ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ ((sf.sp + 240#64) ↦ₛ m) ∗ F)
    target post hpc3 hrun3 hal3 hx26s3 hx24s3 ?_)
  · rw [← cells24R, hs3]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  intro s4 e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23 hpc4 hrun4 hal4 hsp4 hk4
  subst he0 he1 he2 he3 he4 he5 he6 he7 he8 he9 he10 he11 he12 he13 he14 he15 he16 he17 he18 he19 he20 he21 he22 he23
  rw [← cells24R, hs3]
  obtain ⟨y0, y1, y2, _, hym⟩ := exists_unpack64_of_length_24 hm
  rw [hym (sf.sp + 240#64)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hs4 : s4.sp = sf.sp := by rw [hsp4, hs3]
  have hx19s4 : s4.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) := by
    rw [hk4.1 19#5 (by decide), hk3.1 19#5 (by decide), hk2.1 19#5 (by decide)]
    simp only [wp_norm]; exact hk19
  have hj' : (s.readReg64 (.gpr 19#5)).setWidth 32 = j := hj
  refine sepWP_of_pre_eq ?_ (fout s4 l0 l1 l2 y0 y1 y2
    (((sf.sp + 504#64) ↦₆₄ l0) ∗ ((sf.sp + 512#64) ↦₆₄ l1) ∗ ((sf.sp + 520#64) ↦₆₄ l2) ∗
      ((sf.sp + 528#64) ↦₆₄* t) ∗ ((sf.sp + 704#64) ↦₆₄ BitVec.ofNat 64 fs.2) ∗
      ((sf.sp + 296#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) ∗ rc ∗ stackFrameAt sf.sp 176 ∗
      (s.readReg64 (.gpr 20#5) ↦ₛ seed) ∗ At (sf.sp + 264#64) layer tree 0#32 i c j ∗ Tables ∗
      stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ F)
    target post hpc4 hrun4 hal4 ?_)
  · rw [hs4]; ac_rfl
  intro s5 hpc5 hrun5 hal5 hsp5 hx195 hk5
  rw [hx19s4, hj'] at hpc5 hx195
  rw [hs4]
  have hbytes : Spec.shake256 (seed ++ (toSpec layer tree 0#32 i c j).bytes ++ m) 24 =
      unpack64 l0 ++ unpack64 l1 ++ unpack64 l2 := by
    rw [Sponge.shake256_eq, Sponge.absorbL_append]
    have hr : Sponge.absorbL (Sponge.zeroLanes, 0) (seed ++ (toSpec layer tree 0#32 i c j).bytes) =
      res := hres
    rw [hr, show (res.1, res.2) = res from rfl] at *
    rw [hfin]
    unfold Sponge.finishRef
    rw [hlt]
    simp [Sponge.sqz, Sponge.byteAt, unpack64, Thash24.tbyte0, Thash24.tshift_ext]
  wp_reframe [(sf.sp + 504#64) ↦₆₄ l0, (sf.sp + 512#64) ↦₆₄ l1, (sf.sp + 520#64) ↦₆₄ l2,
    (sf.sp + 528#64) ↦₆₄* t, (sf.sp + 704#64) ↦₆₄ BitVec.ofNat 64 fs.2]
  rw [sponge504 _ _ _ _ _ _ ht22]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, ht22])) ?_
  wp_reframe [(sf.sp + 296#64) ↦ₛ unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])]
  refine atom_weaken (pointsToBytes_entails_memRegion_of_length (n := 208)
    (by simp [unpackL_length, hA1])) ?_
  wp_reframe [(sf.sp + 712#64) ↦₆₄ l0, (sf.sp + 720#64) ↦₆₄ l1, (sf.sp + 728#64) ↦₆₄ l2]
  refine atom_weaken (mem712 _ _ _ _) ?_
  wp_reframe [(sf.sp + 240#64) ↦₆₄ l0, (sf.sp + 248#64) ↦₆₄ l1, (sf.sp + 256#64) ↦₆₄ l2]
  rw [val240]
  have k5 := hk5.1
  have k4 := hk4.1
  have k3 := hk3.1
  have k2 := hk2.1
  refine sepWP_of_pre_eq ?_ (hnext s5 hpc5 hrun5 hal5 (by rw [hsp5, hs4, hspf]) hx195
    ⟨fun r hr => ?_, ?_, ?_⟩)
  · rw [hbytes, hspf, f512]
    simp only [List.append_assoc, At, Tables, BitVec.add_assoc, BitVec.reduceAdd]; ac_rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h
    case inr.inr.inr.inr.inr.inr.inr => rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), hx282, h28, hspf]
    all_goals first
      | (rw [k5 _ (by decide), k4 _ (by decide), k3 _ (by decide), k2 _ (by decide)]
         simp only [wp_norm]; exact hkf.1 _ (by decide))
  · rw [hk5.2.1, hk4.2.1, hk3.2.1, hx292, h29, hspf]
  · rw [hk5.2.2, hk4.2.2, hk3.2.2, hk2.2.2]; simp only [wp_norm]; exact hkf.2.2

end Harness.Shake.Xmss24
