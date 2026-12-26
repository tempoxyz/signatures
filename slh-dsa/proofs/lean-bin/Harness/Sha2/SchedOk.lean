/-
`sched_ok`: the SHA-256 message-schedule routine at 0x219a68 meets `schedSpec`, given the
`memset` and `memcpy` contracts. It reads the 64-byte block at `data + off` of the slice
`data[0..len]` and writes the 64 schedule words `W_0 … W_63` (big-endian bytes as stored by the
routine, i.e. each word's little-endian `unpack32`) to `out`.
-/
import Harness.Sha2.SchedPro
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Sched

arm64_proof_prelude

/-! ## The contract -/

/-- `sched(out, data, len, off)`: `x0` the 256-byte output, `x1`/`x2` the input slice,
`x3` the block offset, with a whole block in range. -/
def schedSpec : Spec (BitVec 64 × BitVec 64 × List (BitVec 8) × Nat) where
  pre := fun (out, data, bs, off) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = data ∧
      s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 bs.length ∧
      s0.readReg64 (.gpr 3#5) = BitVec.ofNat 64 off ∧
      off + 64 ≤ bs.length ∧ bs.length < 2 ^ 64⌝ ∗
    memRegion out 256 ∗ (data ↦ₛ bs) ∗ stackFrameAt s0.sp 304
  post := fun (out, data, bs, off) s0 _ =>
    (out ↦ₛ enc32 (Spec.SHA256.schedule ((bs.drop off).take 64))) ∗ (data ↦ₛ bs) ∗
    stackFrameAt s0.sp 304

/-- Given the `memset` and `memcpy` contracts. -/
def SchedOk : Prop :=
  MemsetOk → MemcpyOk → subroutine_ok Harness.Text.textProg 0x219a68#64 schedSpec

/-! ## Frame and arrays -/

/-- The 304-byte frame: `W[0..16]`, `W[16..64]`, the six saved registers. -/
theorem frame_split (sp : BitVec 64) :
    stackFrameAt sp 304 = memRegion (sp - 304#64) 64 ∗ memRegion (sp - 304#64 + 64#64) 192 ∗
      memRegion (sp - 304#64 + 256#64) 48 := by
  rw [stackFrameAt_eq_memRegion sp 304 (by decide),
    memRegion_split_le _ 64 304 (by decide) (by decide),
    memRegion_split_le (_ + _) 192 (304 - 64) (by decide) (by decide)]
  simp only [Nat.reduceSub, BitVec.add_assoc, BitVec.reduceAdd]

/-- The saved-register area as six cells. -/
theorem cells48 (a : BitVec 64) :
    memRegion (a + 256#64) 48 = ∃∗ c0, ∃∗ c1, ∃∗ c2, ∃∗ c3, ∃∗ c4, ∃∗ c5,
      ((a + 256#64) ↦₆₄ c0) ∗ ((a + 264#64) ↦₆₄ c1) ∗ ((a + 272#64) ↦₆₄ c2) ∗
      ((a + 280#64) ↦₆₄ c3) ∗ ((a + 288#64) ↦₆₄ c4) ∗ ((a + 296#64) ↦₆₄ c5) := by
  rw [memRegion_uncons _ (n := 48) (by decide) (by decide), show (48 : Nat) - 8 = 40 from rfl,
    memRegion_uncons _ (n := 40) (by decide) (by decide), show (40 : Nat) - 8 = 32 from rfl,
    memRegion_uncons _ (n := 32) (by decide) (by decide), show (32 : Nat) - 8 = 24 from rfl,
    memRegion_uncons _ (n := 24) (by decide) (by decide), show (24 : Nat) - 8 = 16 from rfl,
    memRegion_uncons _ (n := 16) (by decide) (by decide), show (16 : Nat) - 8 = 8 from rfl,
    memRegion_uncons _ (n := 8) (by decide) (by decide), show (8 : Nat) - 8 = 0 from rfl,
    memRegion_zero]
  simp only [sepExists_sepConj_right, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd]

theorem memRegion_merge (a b : BitVec 64) (n k N : Nat)
    (hb : a + BitVec.ofNat 64 n = b) (hN : n + k = N) (hle : N ≤ 2 ^ 64) :
    memRegion a n ∗ memRegion b k = memRegion a N := by
  subst hb hN; exact (memRegion_split a n k hle).symm

/-- The frame `sched` returns. -/
theorem frame_close (sp : BitVec 64) (zs : List (BitVec 8)) (hz : zs.length = 256)
    (v0 v1 v2 v3 v4 v5 : BitVec 64) :
    ((sp - 304#64) ↦ₛ zs) ∗ ((sp - 304#64 + 256#64) ↦₆₄ v0) ∗ ((sp - 304#64 + 264#64) ↦₆₄ v1) ∗
      ((sp - 304#64 + 272#64) ↦₆₄ v2) ∗ ((sp - 304#64 + 280#64) ↦₆₄ v3) ∗
      ((sp - 304#64 + 288#64) ↦₆₄ v4) ∗ ((sp - 304#64 + 296#64) ↦₆₄ v5) ⊢
    stackFrameAt sp 304 := by
  refine Entails.trans (sepConj_mono (pointsToBytes_entails_memRegion_of_length hz)
    (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _) (pointsTo64_entails_memRegion _ _))))))) ?_
  rw [memRegion_merge (sp - 304#64 + 288#64) (sp - 304#64 + 296#64) 8 8 16 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 304#64 + 280#64) (sp - 304#64 + 288#64) 8 16 24 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 304#64 + 272#64) (sp - 304#64 + 280#64) 8 24 32 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 304#64 + 264#64) (sp - 304#64 + 272#64) 8 32 40 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 304#64 + 256#64) (sp - 304#64 + 264#64) 8 40 48 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 304#64) (sp - 304#64 + 256#64) 256 48 304 (by bv_omega) rfl (by decide),
    stackFrameAt_eq_memRegion sp 304 (by decide)]
  exact Entails.refl _

theorem enc32_append (a b : List (BitVec 32)) : enc32 (a ++ b) = enc32 a ++ enc32 b := by
  simp [enc32, List.flatMap_append]

/-- The array as the loop first sees it: 16 loaded words, 48 zeroed. -/
theorem arr0_eq (p : BitVec 64) (ws : List (BitVec 32)) (hw : ws.length = 16) :
    cellsO p 0 (arr ws 0) = (p ↦ₛ enc32 ws) ∗ ((p + 64#64) ↦ₛ List.replicate 192 0#8) := by
  show cellsO p 0 ((ws ++ List.replicate 48 0#32).map some) = _
  rw [cellsO_enc32, enc32_append, enc32_replicate_zero, pointsToBytes_append, enc32_length, hw]
  simp only [Nat.mul_zero, BitVec.add_zero]

/-- The array the loop leaves: the whole schedule. -/
theorem arr48_eq (p : BitVec 64) (blk : List (BitVec 8)) :
    cellsO p 0 (arr (Spec.SHA256.blockWords blk) 48) = (p ↦ₛ enc32 (Spec.SHA256.schedule blk)) := by
  show cellsO p 0 ((Spec.SHA256.schedule blk ++ List.replicate 0 0#32).map some) = _
  rw [List.replicate_zero, List.append_nil, cellsO_enc32]
  simp only [Nat.mul_zero, BitVec.add_zero]

theorem blockWords_length (blk : List (BitVec 8)) : (Spec.SHA256.blockWords blk).length = 16 := by
  simp [Spec.SHA256.blockWords]

theorem schedule_enc_length (blk : List (BitVec 8)) :
    (enc32 (Spec.SHA256.schedule blk)).length = 256 := by
  rw [enc32_length]
  show 4 * (W (Spec.SHA256.blockWords blk) 48).length = 256
  rw [W_length, blockWords_length]

/-! ## The proof -/

set_option maxHeartbeats 64000000 in
theorem sched_ok : SchedOk := by
  unfold SchedOk
  intro hms hmc
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, data, bs, off⟩ R s0 hpc hrun hpre hal
  simp only [schedSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hoff, hlen⟩, hm⟩ := hpre
  obtain ⟨blk, hblk_def⟩ : ∃ blk, blk = (bs.drop off).take 64 := ⟨_, rfl⟩
  have hblk : blk.length = 64 := by
    rw [hblk_def, List.length_take, List.length_drop]; omega
  have hdata : (data ↦ₛ bs) = (data ↦ₛ bs.take off) ∗ ((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗
      ((data + BitVec.ofNat 64 off + 64#64) ↦ₛ (bs.drop off).drop 64) := by
    rw [pointsToBytes_take_drop data off bs (by omega),
      pointsToBytes_take_drop (data + BitVec.ofNat 64 off) 64 (bs.drop off)
        (by rw [List.length_drop]; omega), hblk_def]
  rw [hdata, frame_split, memRegion_eq_exists_bytes (s0.sp - 304#64) 64 (by decide), cells48] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨c0, c1, c2, c3, c4, c5, ys, hm⟩ := hm
  have hm2 : s0.mem ⊨ ⌜ys.length = 64⌝ ∗ ((memRegion (s0.sp - 304#64 + 64#64) 192 ∗
      ((s0.sp - 304#64 + 256#64) ↦₆₄ c0) ∗ ((s0.sp - 304#64 + 264#64) ↦₆₄ c1) ∗
      ((s0.sp - 304#64 + 272#64) ↦₆₄ c2) ∗ ((s0.sp - 304#64 + 280#64) ↦₆₄ c3) ∗
      ((s0.sp - 304#64 + 288#64) ↦₆₄ c4) ∗ ((s0.sp - 304#64 + 296#64) ↦₆₄ c5) ∗
      (((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗ ((s0.sp - 304#64) ↦ₛ ys) ∗
       (memRegion out 256 ∗ (data ↦ₛ bs.take off) ∗
        ((data + BitVec.ofNat 64 off + 64#64) ↦ₛ (bs.drop off).drop 64)))) ∗ R) :=
    Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
  clear hm
  rw [satisfies_pure_sepConj] at hm2
  obtain ⟨hys, hm⟩ := hm2
  refine ⟨_, hm, ?_⟩
  clear hm
  -- `pro`: save registers, open the frame, zero `W[16..64]`.
  refine pro hms s0 c0 c1 c2 c3 c4 c5 _ _ _ hpc hrun hal ?_
  intro s1 h1pc h1run h1al h1sp h19 h20 h21 h22 hk1
  -- `loads`: `W[0..16]` from the block.
  refine pre_eq ?_ (loads s1 data off bs.length hoff hlen blk ys hblk hys
    (((s0.sp - 304#64 + 64#64) ↦ₛ List.replicate 192 0#8) ∗
     ((s0.sp - 304#64 + 256#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗
     ((s0.sp - 304#64 + 264#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
     ((s0.sp - 304#64 + 272#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
     ((s0.sp - 304#64 + 280#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
     ((s0.sp - 304#64 + 288#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
     ((s0.sp - 304#64 + 296#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
     (memRegion out 256 ∗ (data ↦ₛ bs.take off) ∗
        ((data + BitVec.ofNat 64 off + 64#64) ↦ₛ (bs.drop off).drop 64)))
    _ _ h1pc h1run h1al (h20.trans hx2) (h21.trans hx3) (h22.trans hx1) ?_)
  · rw [h1sp]; ac_rfl
  intro s2 h2pc h2run h2al h2sp h2x8 h2x9 hk2
  -- `loop`: `W[16..64]`.
  refine pre_eq ?_ (loop s1.sp (Spec.SHA256.blockWords blk) (blockWords_length blk) 48 0 s2
    (((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗
     ((s0.sp - 304#64 + 256#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗
     ((s0.sp - 304#64 + 264#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗
     ((s0.sp - 304#64 + 272#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗
     ((s0.sp - 304#64 + 280#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗
     ((s0.sp - 304#64 + 288#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗
     ((s0.sp - 304#64 + 296#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
     (memRegion out 256 ∗ (data ↦ₛ bs.take off) ∗
        ((data + BitVec.ofNat 64 off + 64#64) ↦ₛ (bs.drop off).drop 64)))
    _ _ rfl (by decide) h2pc h2run h2al h2x8 h2x9 ?_)
  · rw [arr0_eq _ _ (blockWords_length blk), h1sp]; ac_rfl
  intro s3 h3pc h3run h3al h3sp hk3
  -- `epi`: copy out, restore, return.
  have x19 : s3.readReg64 (.gpr 19#5) = out :=
    (hk3.1 19#5 (by decide)).trans ((hk2.1 19#5 (by decide)).trans (h19.trans hx0))
  refine pre_eq ?_ (epi hmc s3 (s0.sp - 304#64) out (enc32 (Spec.SHA256.schedule blk))
    (schedule_enc_length blk) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))
    (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
    (s0.readReg64 (.gpr 19#5))
    (((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗ (data ↦ₛ bs.take off) ∗
        ((data + BitVec.ofNat 64 off + 64#64) ↦ₛ (bs.drop off).drop 64))
    _ _ h3pc h3run h3al (h3sp.trans (h2sp.trans h1sp)) x19 ?_)
  · rw [arr48_eq, h1sp]; ac_rfl
  intro s4 h4pc h4run h4sp r19 r20 r21 r22 rfp hk4
  refine SepWP.done h4pc h4run ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, ?_⟩
  · simp only [schedSpec]
    rw [← hblk_def, hdata]
    refine Entails.trans (Entails.of_eq ?_) (sepConj_mono_right (sepConj_mono_right
      (frame_close s0.sp (enc32 (Spec.SHA256.schedule blk)) (schedule_enc_length blk)
        (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))
        (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
        (s0.readReg64 (.gpr 19#5)))))
    ac_rfl
  · rw [h4sp]; exact BitVec.sub_add_cancel _ _
  · have k : ∀ r ∈ [23#5, 24#5, 25#5, 26#5, 27#5, 28#5],
        s4.readReg64 (.gpr r) = s0.readReg64 (.gpr r) := fun r hr =>
      (hk4.1 r hr).trans ((hk3.1 r (List.mem_cons_of_mem _ hr)).trans
        ((hk2.1 r (List.mem_cons_of_mem _ hr)).trans (hk1.1 r hr)))
    exact ⟨r19, r20, r21, r22, k 23#5 (by decide), k 24#5 (by decide), k 25#5 (by decide),
      k 26#5 (by decide), k 27#5 (by decide), k 28#5 (by decide), rfp,
      hk4.2.2.trans (hk3.2.2.trans (hk2.2.2.trans hk1.2.2))⟩

end Harness.Sha2.Sched
