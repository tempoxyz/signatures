/-
`compress_ok`: SHA-512 `compress_portable` at 0x220dcc meets `compressSpec`, given the `memset`
and `memcpy` contracts.
-/
import Harness.Sha2.Sha512CompressBlk
import Harness.Sha2.Sha512CompressPro
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.C512

arm64_proof_prelude

theorem st8 (p t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 64) :
    (p ↦ₛ enc64 [t0, t1, t2, t3, t4, t5, t6, t7]) =
    ((p ↦₆₄ t0) ∗ ((p + 8#64) ↦₆₄ t1) ∗ ((p + 16#64) ↦₆₄ t2) ∗ ((p + 24#64) ↦₆₄ t3) ∗
     ((p + 32#64) ↦₆₄ t4) ∗ ((p + 40#64) ↦₆₄ t5) ∗ ((p + 48#64) ↦₆₄ t6) ∗ ((p + 56#64) ↦₆₄ t7)) := by
  have h := cells_enc64 p [t0, t1, t2, t3, t4, t5, t6, t7] 0
  simp only [Nat.mul_zero, BitVec.add_zero] at h
  rw [← h]
  simp only [cells, List.map_cons, List.map_nil, Nat.reduceMul, Nat.reduceAdd, Nat.zero_add,
    Nat.mul_zero, BitVec.add_zero, sepConj_emp]

theorem mr32 (a : BitVec 64) :
    memRegion a 32 = ∃∗ c0, ∃∗ c1, ∃∗ c2, ∃∗ c3,
      (a ↦₆₄ c0) ∗ ((a + 8#64) ↦₆₄ c1) ∗ ((a + 16#64) ↦₆₄ c2) ∗ ((a + 24#64) ↦₆₄ c3) := by
  rw [memRegion_uncons _ (n := 32) (by decide) (by decide), show (32 : Nat) - 8 = 24 from rfl,
    memRegion_uncons _ (n := 24) (by decide) (by decide), show (24 : Nat) - 8 = 16 from rfl,
    memRegion_uncons _ (n := 16) (by decide) (by decide), show (16 : Nat) - 8 = 8 from rfl,
    memRegion_uncons _ (n := 8) (by decide) (by decide), show (8 : Nat) - 8 = 0 from rfl,
    memRegion_zero]
  simp only [sepExists_sepConj_right, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

theorem mr64 (a : BitVec 64) :
    memRegion a 64 = ∃∗ c0, ∃∗ c1, ∃∗ c2, ∃∗ c3, ∃∗ c4, ∃∗ c5, ∃∗ c6, ∃∗ c7,
      (a ↦₆₄ c0) ∗ ((a + 8#64) ↦₆₄ c1) ∗ ((a + 16#64) ↦₆₄ c2) ∗ ((a + 24#64) ↦₆₄ c3) ∗
      ((a + 32#64) ↦₆₄ c4) ∗ ((a + 40#64) ↦₆₄ c5) ∗ ((a + 48#64) ↦₆₄ c6) ∗ ((a + 56#64) ↦₆₄ c7) := by
  rw [memRegion_uncons _ (n := 64) (by decide) (by decide), show (64 : Nat) - 8 = 56 from rfl,
    memRegion_uncons _ (n := 56) (by decide) (by decide), show (56 : Nat) - 8 = 48 from rfl,
    memRegion_uncons _ (n := 48) (by decide) (by decide), show (48 : Nat) - 8 = 40 from rfl,
    memRegion_uncons _ (n := 40) (by decide) (by decide), show (40 : Nat) - 8 = 32 from rfl,
    memRegion_uncons _ (n := 32) (by decide) (by decide), show (32 : Nat) - 8 = 24 from rfl,
    memRegion_uncons _ (n := 24) (by decide) (by decide), show (24 : Nat) - 8 = 16 from rfl,
    memRegion_uncons _ (n := 16) (by decide) (by decide), show (16 : Nat) - 8 = 8 from rfl,
    memRegion_uncons _ (n := 8) (by decide) (by decide), show (8 : Nat) - 8 = 0 from rfl,
    memRegion_zero]
  simp only [sepExists_sepConj_right, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

theorem mr64_at (b : BitVec 64) (k : BitVec 64) :
    memRegion (b + k) 64 = ∃∗ c0, ∃∗ c1, ∃∗ c2, ∃∗ c3, ∃∗ c4, ∃∗ c5, ∃∗ c6, ∃∗ c7,
      ((b + k) ↦₆₄ c0) ∗ ((b + (k + 8#64)) ↦₆₄ c1) ∗ ((b + (k + 16#64)) ↦₆₄ c2) ∗
      ((b + (k + 24#64)) ↦₆₄ c3) ∗ ((b + (k + 32#64)) ↦₆₄ c4) ∗ ((b + (k + 40#64)) ↦₆₄ c5) ∗
      ((b + (k + 48#64)) ↦₆₄ c6) ∗ ((b + (k + 56#64)) ↦₆₄ c7) := by
  rw [mr64]; simp only [BitVec.add_assoc]

/-- The 1376-byte frame: scratch, the round copy of the schedule, the schedule (16 loaded words,
64 zeroed), the eight saved registers. -/
theorem frame_split (sp : BitVec 64) :
    stackFrameAt sp 1376 = memRegion (sp - 1376#64) 32 ∗ memRegion (sp - 1376#64 + 32#64) 640 ∗
      memRegion (sp - 1376#64 + 672#64) 128 ∗ memRegion (sp - 1376#64 + 800#64) 512 ∗
      memRegion (sp - 1376#64 + 1312#64) 64 := by
  rw [stackFrameAt_eq_memRegion sp 1376 (by decide),
    memRegion_split_le _ 32 1376 (by decide) (by decide),
    memRegion_split_le (_ + _) 640 (1376 - 32) (by decide) (by decide),
    memRegion_split_le (_ + _ + _) 128 (1376 - 32 - 640) (by decide) (by decide),
    memRegion_split_le (_ + _ + _ + _) 512 (1376 - 32 - 640 - 128) (by decide) (by decide)]
  simp only [Nat.reduceSub, BitVec.add_assoc, BitVec.reduceAdd]

theorem memRegion_merge (a b : BitVec 64) (n k N : Nat)
    (hb : a + BitVec.ofNat 64 n = b) (hN : n + k = N) (hle : N ≤ 2 ^ 64) :
    memRegion a n ∗ memRegion b k = memRegion a N := by
  subst hb hN; exact (memRegion_split a n k hle).symm

theorem frame_close (sp : BitVec 64) (zs ys : List (BitVec 8)) (hz : zs.length = 640)
    (hy : ys.length = 640) (x0 x1 x2 x3 v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64) :
    ((sp - 1376#64) ↦₆₄ x0) ∗ ((sp - 1376#64 + 8#64) ↦₆₄ x1) ∗ ((sp - 1376#64 + 16#64) ↦₆₄ x2) ∗
      ((sp - 1376#64 + 24#64) ↦₆₄ x3) ∗ ((sp - 1376#64 + 32#64) ↦ₛ zs) ∗
      ((sp - 1376#64 + 672#64) ↦ₛ ys) ∗
      ((sp - 1376#64 + 1312#64) ↦₆₄ v0) ∗ ((sp - 1376#64 + 1320#64) ↦₆₄ v1) ∗
      ((sp - 1376#64 + 1328#64) ↦₆₄ v2) ∗ ((sp - 1376#64 + 1336#64) ↦₆₄ v3) ∗
      ((sp - 1376#64 + 1344#64) ↦₆₄ v4) ∗ ((sp - 1376#64 + 1352#64) ↦₆₄ v5) ∗
      ((sp - 1376#64 + 1360#64) ↦₆₄ v6) ∗ ((sp - 1376#64 + 1368#64) ↦₆₄ v7) ⊢
    stackFrameAt sp 1376 := by
  refine Entails.trans (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsToBytes_entails_memRegion_of_length hz)
    (sepConj_mono (pointsToBytes_entails_memRegion_of_length hy)
    (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _) (pointsTo64_entails_memRegion _ _)))))))))))))) ?_
  rw [memRegion_merge (sp - 1376#64 + 1360#64) (sp - 1376#64 + 1368#64) 8 8 16 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 1376#64 + 1352#64) (sp - 1376#64 + 1360#64) 8 16 24 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 1376#64 + 1344#64) (sp - 1376#64 + 1352#64) 8 24 32 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 1376#64 + 1336#64) (sp - 1376#64 + 1344#64) 8 32 40 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 1376#64 + 1328#64) (sp - 1376#64 + 1336#64) 8 40 48 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 1376#64 + 1320#64) (sp - 1376#64 + 1328#64) 8 48 56 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 1376#64 + 1312#64) (sp - 1376#64 + 1320#64) 8 56 64 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 1376#64 + 672#64) (sp - 1376#64 + 1312#64) 640 64 704 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 1376#64 + 32#64) (sp - 1376#64 + 672#64) 640 704 1344 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 1376#64 + 24#64) (sp - 1376#64 + 32#64) 8 1344 1352 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 1376#64 + 16#64) (sp - 1376#64 + 24#64) 8 1352 1360 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 1376#64 + 8#64) (sp - 1376#64 + 16#64) 8 1360 1368 (by bv_omega) rfl (by decide),
    memRegion_merge (sp - 1376#64) (sp - 1376#64 + 8#64) 8 1368 1376 (by bv_omega) rfl (by decide),
    stackFrameAt_eq_memRegion sp 1376 (by decide)]
  exact Entails.refl _

theorem arr0_eq (b : BitVec 64) (ws : List (BitVec 64)) (hw : ws.length = 16) :
    cells (b + 672#64) 0 (arr ws 0) =
      ((b + 672#64) ↦ₛ enc64 ws) ∗ ((b + 800#64) ↦ₛ List.replicate 512 0#8) := by
  show cells (b + 672#64) 0 ((ws ++ List.replicate 64 0#64).map some) = _
  rw [cells_enc64, enc64_append, enc64_replicate_zero, pointsToBytes_append, enc64_length, hw]
  simp only [Nat.mul_zero, BitVec.add_zero, Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd]

theorem arr64_eq (b : BitVec 64) (ws : List (BitVec 64)) :
    cells (b + 672#64) 0 (arr ws 64) = ((b + 672#64) ↦ₛ enc64 (W ws 64)) := by
  show cells (b + 672#64) 0 ((W ws 64 ++ List.replicate 0 0#64).map some) = _
  rw [List.replicate_zero, List.append_nil, cells_enc64]
  simp only [Nat.mul_zero, BitVec.add_zero]

theorem compress_eq (t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 64) (blk : List (BitVec 8)) :
    Spec.SHA512.compress [t0, t1, t2, t3, t4, t5, t6, t7] blk =
      [(rounds (Spec.SHA512.schedule blk) (t0, t1, t2, t3, t4, t5, t6, t7) 80).1 + t0,
       (rounds (Spec.SHA512.schedule blk) (t0, t1, t2, t3, t4, t5, t6, t7) 80).2.1 + t1,
       (rounds (Spec.SHA512.schedule blk) (t0, t1, t2, t3, t4, t5, t6, t7) 80).2.2.1 + t2,
       (rounds (Spec.SHA512.schedule blk) (t0, t1, t2, t3, t4, t5, t6, t7) 80).2.2.2.1 + t3,
       (rounds (Spec.SHA512.schedule blk) (t0, t1, t2, t3, t4, t5, t6, t7) 80).2.2.2.2.1 + t4,
       (rounds (Spec.SHA512.schedule blk) (t0, t1, t2, t3, t4, t5, t6, t7) 80).2.2.2.2.2.1 + t5,
       (rounds (Spec.SHA512.schedule blk) (t0, t1, t2, t3, t4, t5, t6, t7) 80).2.2.2.2.2.2.1 + t6,
       (rounds (Spec.SHA512.schedule blk) (t0, t1, t2, t3, t4, t5, t6, t7) 80).2.2.2.2.2.2.2 + t7] := by
  unfold Spec.SHA512.compress rounds
  dsimp only
  rw [show ([t0, t1, t2, t3, t4, t5, t6, t7] : List (BitVec 64))[0]! = t0 from rfl,
    show ([t0, t1, t2, t3, t4, t5, t6, t7] : List (BitVec 64))[1]! = t1 from rfl,
    show ([t0, t1, t2, t3, t4, t5, t6, t7] : List (BitVec 64))[2]! = t2 from rfl,
    show ([t0, t1, t2, t3, t4, t5, t6, t7] : List (BitVec 64))[3]! = t3 from rfl,
    show ([t0, t1, t2, t3, t4, t5, t6, t7] : List (BitVec 64))[4]! = t4 from rfl,
    show ([t0, t1, t2, t3, t4, t5, t6, t7] : List (BitVec 64))[5]! = t5 from rfl,
    show ([t0, t1, t2, t3, t4, t5, t6, t7] : List (BitVec 64))[6]! = t6 from rfl,
    show ([t0, t1, t2, t3, t4, t5, t6, t7] : List (BitVec 64))[7]! = t7 from rfl]
  generalize hR : (List.range 80).foldl (Spec.SHA512.round (Spec.SHA512.schedule blk))
      (t0, t1, t2, t3, t4, t5, t6, t7) = R
  obtain ⟨a, b, c, d, e, f, g, h⟩ := R
  simp [BitVec.add_comm]


/-! ## The contract -/

/-- compress_portable(out, state, data, len, off): x0 the 64-byte output, x1 the eight input
state words, x2/x3 the input slice, x4 the block offset, with a whole block in range. -/
def compressSpec :
    Spec (BitVec 64 × BitVec 64 × List (BitVec 64) × BitVec 64 × List (BitVec 8) × Nat) where
  pre := fun (out, stp, st, data, bs, off) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = stp ∧
      s0.readReg64 (.gpr 2#5) = data ∧ s0.readReg64 (.gpr 3#5) = BitVec.ofNat 64 bs.length ∧
      s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 off ∧
      off + 128 ≤ bs.length ∧ bs.length < 2 ^ 64 ∧ st.length = 8⌝ ∗
    memRegion out 64 ∗ (stp ↦ₛ enc64 st) ∗ (data ↦ₛ bs) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
    stackFrameAt s0.sp 1376
  post := fun (out, stp, st, data, bs, off) s0 _ =>
    (out ↦ₛ enc64 (Spec.SHA512.compress st ((bs.drop off).take 128))) ∗ (stp ↦ₛ enc64 st) ∗
    (data ↦ₛ bs) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt s0.sp 1376

/-- Given the memset and memcpy contracts. -/
def C512Ok : Prop :=
  MemsetOk → MemcpyOk → subroutine_ok Harness.Text.textProg 0x220dcc#64 compressSpec

theorem ent5 {P A B C D E : SepProp} (h : P ⊢ (A ∗ B ∗ C ∗ D) ∗ E) : P ⊢ A ∗ B ∗ C ∗ D ∗ E := by
  simpa only [sepConj_assoc] using h

theorem enc_len (blk : List (BitVec 8)) :
    (enc64 (W (Spec.SHA512.blockWords blk) 64)).length = 640 := by
  rw [enc64_length, W_length, blockWords_length]

/-! ## The proof -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
theorem c512_ok : C512Ok := by
  unfold C512Ok
  intro hms hmc
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, stp, st, data, bs, off⟩ R s0 hpc hrun hpre hal
  simp only [compressSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hoff, hlen, hst⟩, hm⟩ := hpre
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl⟩ :
      ∃ t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 64, st = [t0, t1, t2, t3, t4, t5, t6, t7] :=
    match st, hst with
    | [t0, t1, t2, t3, t4, t5, t6, t7], _ => ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl⟩
  obtain ⟨blk, hblk_def⟩ : ∃ blk, blk = (bs.drop off).take 128 := ⟨_, rfl⟩
  have hblk : blk.length = 128 := by
    rw [hblk_def, List.length_take, List.length_drop]; omega
  have hdata : (data ↦ₛ bs) = (data ↦ₛ bs.take off) ∗ ((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗
      ((data + BitVec.ofNat 64 off + 128#64) ↦ₛ (bs.drop off).drop 128) := by
    rw [pointsToBytes_take_drop data off bs (by omega),
      pointsToBytes_take_drop (data + BitVec.ofNat 64 off) 128 (bs.drop off)
        (by rw [List.length_drop]; omega), hblk_def]
  rw [hdata, frame_split, mr32, mr128, mr64 out, mr64_at _ 1312#64] at hm
  simp only [BitVec.reduceAdd, sepExists_sepConj_left, sepExists_sepConj_right,
    satisfies_sepExists] at hm

  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, c0, c1, c2, c3, o0, o1, o2, o3, o4, o5, o6, o7, hm⟩ := hm
  have hm2 : s0.mem ⊨ (memRegion (s0.sp - 1376#64 + 800#64) 512 ∗ ((s0.sp - 1376#64) ↦₆₄ c0) ∗ ((s0.sp - 1376#64 + 1312#64) ↦₆₄ v0) ∗ ((s0.sp - 1376#64 + 1320#64) ↦₆₄ v1) ∗ ((s0.sp - 1376#64 + 1328#64) ↦₆₄ v2) ∗ ((s0.sp - 1376#64 + 1336#64) ↦₆₄ v3) ∗ ((s0.sp - 1376#64 + 1344#64) ↦₆₄ v4) ∗ ((s0.sp - 1376#64 + 1352#64) ↦₆₄ v5) ∗ ((s0.sp - 1376#64 + 1360#64) ↦₆₄ v6) ∗ ((s0.sp - 1376#64 + 1368#64) ↦₆₄ v7) ∗
      (((s0.sp - 1376#64 + 8#64) ↦₆₄ c1) ∗ ((s0.sp - 1376#64 + 16#64) ↦₆₄ c2) ∗ ((s0.sp - 1376#64 + 24#64) ↦₆₄ c3) ∗ ((s0.sp - 1376#64 + 672#64) ↦₆₄ w0) ∗ ((s0.sp - 1376#64 + 680#64) ↦₆₄ w1) ∗ ((s0.sp - 1376#64 + 688#64) ↦₆₄ w2) ∗ ((s0.sp - 1376#64 + 696#64) ↦₆₄ w3) ∗ ((s0.sp - 1376#64 + 704#64) ↦₆₄ w4) ∗ ((s0.sp - 1376#64 + 712#64) ↦₆₄ w5) ∗ ((s0.sp - 1376#64 + 720#64) ↦₆₄ w6) ∗ ((s0.sp - 1376#64 + 728#64) ↦₆₄ w7) ∗ ((s0.sp - 1376#64 + 736#64) ↦₆₄ w8) ∗ ((s0.sp - 1376#64 + 744#64) ↦₆₄ w9) ∗ ((s0.sp - 1376#64 + 752#64) ↦₆₄ w10) ∗ ((s0.sp - 1376#64 + 760#64) ↦₆₄ w11) ∗ ((s0.sp - 1376#64 + 768#64) ↦₆₄ w12) ∗ ((s0.sp - 1376#64 + 776#64) ↦₆₄ w13) ∗ ((s0.sp - 1376#64 + 784#64) ↦₆₄ w14) ∗ ((s0.sp - 1376#64 + 792#64) ↦₆₄ w15) ∗ ((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗ memRegion (s0.sp - 1376#64 + 32#64) 640 ∗ (out ↦₆₄ o0) ∗ ((out + 8#64) ↦₆₄ o1) ∗ ((out + 16#64) ↦₆₄ o2) ∗ ((out + 24#64) ↦₆₄ o3) ∗ ((out + 32#64) ↦₆₄ o4) ∗ ((out + 40#64) ↦₆₄ o5) ∗ ((out + 48#64) ↦₆₄ o6) ∗ ((out + 56#64) ↦₆₄ o7) ∗ (stp ↦ₛ enc64 [t0, t1, t2, t3, t4, t5, t6, t7]) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ (data ↦ₛ bs.take off) ∗ ((data + BitVec.ofNat 64 off + 128#64) ↦ₛ (bs.drop off).drop 128))) ∗ R :=
    Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
  refine ⟨_, hm2, ?_⟩
  clear hm hm2
  refine pro hms s0 off bs.length hoff hlen c0 v0 v1 v2 v3 v4 v5 v6 v7 (((s0.sp - 1376#64 + 8#64) ↦₆₄ c1) ∗ ((s0.sp - 1376#64 + 16#64) ↦₆₄ c2) ∗ ((s0.sp - 1376#64 + 24#64) ↦₆₄ c3) ∗ ((s0.sp - 1376#64 + 672#64) ↦₆₄ w0) ∗ ((s0.sp - 1376#64 + 680#64) ↦₆₄ w1) ∗ ((s0.sp - 1376#64 + 688#64) ↦₆₄ w2) ∗ ((s0.sp - 1376#64 + 696#64) ↦₆₄ w3) ∗ ((s0.sp - 1376#64 + 704#64) ↦₆₄ w4) ∗ ((s0.sp - 1376#64 + 712#64) ↦₆₄ w5) ∗ ((s0.sp - 1376#64 + 720#64) ↦₆₄ w6) ∗ ((s0.sp - 1376#64 + 728#64) ↦₆₄ w7) ∗ ((s0.sp - 1376#64 + 736#64) ↦₆₄ w8) ∗ ((s0.sp - 1376#64 + 744#64) ↦₆₄ w9) ∗ ((s0.sp - 1376#64 + 752#64) ↦₆₄ w10) ∗ ((s0.sp - 1376#64 + 760#64) ↦₆₄ w11) ∗ ((s0.sp - 1376#64 + 768#64) ↦₆₄ w12) ∗ ((s0.sp - 1376#64 + 776#64) ↦₆₄ w13) ∗ ((s0.sp - 1376#64 + 784#64) ↦₆₄ w14) ∗ ((s0.sp - 1376#64 + 792#64) ↦₆₄ w15) ∗ ((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗ memRegion (s0.sp - 1376#64 + 32#64) 640 ∗ (out ↦₆₄ o0) ∗ ((out + 8#64) ↦₆₄ o1) ∗ ((out + 16#64) ↦₆₄ o2) ∗ ((out + 24#64) ↦₆₄ o3) ∗ ((out + 32#64) ↦₆₄ o4) ∗ ((out + 40#64) ↦₆₄ o5) ∗ ((out + 48#64) ↦₆₄ o6) ∗ ((out + 56#64) ↦₆₄ o7) ∗ (stp ↦ₛ enc64 [t0, t1, t2, t3, t4, t5, t6, t7]) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ (data ↦ₛ bs.take off) ∗ ((data + BitVec.ofNat 64 off + 128#64) ↦ₛ (bs.drop off).drop 128)) _ _ hpc hrun hal hx3 hx4 ?_
  intro s1 h1pc h1run h1al h1sp h19 h20 h21 h22 h23 hk1
  refine pre_eq ?_ (loads_blk s1 data off bs.length hoff hlen blk hblk 0#64 c1 c2 c3 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
    (((s0.sp - 1376#64 + 800#64) ↦ₛ List.replicate 512 0#8) ∗ ((s0.sp - 1376#64 + 1312#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗ ((s0.sp - 1376#64 + 1320#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 1376#64 + 1328#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗ ((s0.sp - 1376#64 + 1336#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗ ((s0.sp - 1376#64 + 1344#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗ ((s0.sp - 1376#64 + 1352#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗ ((s0.sp - 1376#64 + 1360#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ ((s0.sp - 1376#64 + 1368#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗ memRegion (s0.sp - 1376#64 + 32#64) 640 ∗ (out ↦₆₄ o0) ∗ ((out + 8#64) ↦₆₄ o1) ∗ ((out + 16#64) ↦₆₄ o2) ∗ ((out + 24#64) ↦₆₄ o3) ∗ ((out + 32#64) ↦₆₄ o4) ∗ ((out + 40#64) ↦₆₄ o5) ∗ ((out + 48#64) ↦₆₄ o6) ∗ ((out + 56#64) ↦₆₄ o7) ∗ (stp ↦ₛ enc64 [t0, t1, t2, t3, t4, t5, t6, t7]) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ (data ↦ₛ bs.take off) ∗ ((data + BitVec.ofNat 64 off + 128#64) ↦ₛ (bs.drop off).drop 128)) _ _ h1pc h1run h1al h21 h22 (h23.trans hx2) ?_)
  · rw [h1sp]; ac_rfl
  intro s2 x0 x1 x2 x3 h2pc h2run h2al h2sp h2x8 h2x9 hk2
  refine pre_eq ?_ (sched_loop (s1.sp + 672#64) (Spec.SHA512.blockWords blk) (blockWords_length blk)
    64 0 s2 (((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗ ((s0.sp - 1376#64) ↦₆₄ x0) ∗ ((s0.sp - 1376#64 + 8#64) ↦₆₄ x1) ∗ ((s0.sp - 1376#64 + 16#64) ↦₆₄ x2) ∗ ((s0.sp - 1376#64 + 24#64) ↦₆₄ x3) ∗ ((s0.sp - 1376#64 + 1312#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗ ((s0.sp - 1376#64 + 1320#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 1376#64 + 1328#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗ ((s0.sp - 1376#64 + 1336#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗ ((s0.sp - 1376#64 + 1344#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗ ((s0.sp - 1376#64 + 1352#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗ ((s0.sp - 1376#64 + 1360#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ ((s0.sp - 1376#64 + 1368#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗ memRegion (s0.sp - 1376#64 + 32#64) 640 ∗ (out ↦₆₄ o0) ∗ ((out + 8#64) ↦₆₄ o1) ∗ ((out + 16#64) ↦₆₄ o2) ∗ ((out + 24#64) ↦₆₄ o3) ∗ ((out + 32#64) ↦₆₄ o4) ∗ ((out + 40#64) ↦₆₄ o5) ∗ ((out + 48#64) ↦₆₄ o6) ∗ ((out + 56#64) ↦₆₄ o7) ∗ (stp ↦ₛ enc64 [t0, t1, t2, t3, t4, t5, t6, t7]) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ (data ↦ₛ bs.take off) ∗ ((data + BitVec.ofNat 64 off + 128#64) ↦ₛ (bs.drop off).drop 128)) _ _ rfl (by decide) h2pc h2run h2al h2x8 h2x9 ?_)
  · rw [arr0_eq _ _ (blockWords_length blk), h1sp]; ac_rfl
  intro s3 h3pc h3run h3al h3sp hk3
  have e19 : s3.readReg64 (.gpr 19#5) = out :=
    (hk3.1 19#5 (by decide)).trans ((hk2.1 19#5 (by decide)).trans (h19.trans hx0))
  have e20 : s3.readReg64 (.gpr 20#5) = stp :=
    (hk3.1 20#5 (by decide)).trans ((hk2.1 20#5 (by decide)).trans (h20.trans hx1))
  refine pre_eq ?_ (tail hmc s3 (s0.sp - 1376#64) out stp (W (Spec.SHA512.blockWords blk) 64)
    (by rw [W_length, blockWords_length]) t0 t1 t2 t3 t4 t5 t6 t7 o0 o1 o2 o3 o4 o5 o6 o7 (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
    (((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗ ((s0.sp - 1376#64) ↦₆₄ x0) ∗ ((s0.sp - 1376#64 + 8#64) ↦₆₄ x1) ∗ ((s0.sp - 1376#64 + 16#64) ↦₆₄ x2) ∗ ((s0.sp - 1376#64 + 24#64) ↦₆₄ x3) ∗ (data ↦ₛ bs.take off) ∗ ((data + BitVec.ofNat 64 off + 128#64) ↦ₛ (bs.drop off).drop 128)) _ _ h3pc h3run h3al (h3sp.trans (h2sp.trans h1sp)) e19 e20 ?_)
  · rw [h1sp, arr64_eq, st8 stp]; ac_rfl
  intro s4 h4pc h4run h4sp r19 r20 r21 r22 r23 r24 rfp hk4
  refine SepWP.done h4pc h4run ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, ?_⟩
  · simp only [compressSpec]
    have hsch : Spec.SHA512.schedule blk = W (Spec.SHA512.blockWords blk) 64 := rfl
    rw [← hblk_def, compress_eq, hsch]
    refine ent5 (Entails.trans (Entails.of_eq ?_) (sepConj_mono_right
      (frame_close s0.sp _ _ (enc_len blk) (enc_len blk) x0 x1 x2 x3 (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)))))
    rw [st8 out, st8 stp, hdata]
    generalize rounds (W (Spec.SHA512.blockWords blk) 64) (t0, t1, t2, t3, t4, t5, t6, t7) 80 = RR
    generalize enc64 (W (Spec.SHA512.blockWords blk) 64) = EW
    ac_rfl
  · rw [h4sp]; exact BitVec.sub_add_cancel _ _
  · have k : ∀ r : BitVec 5, r ∈ [25#5, 26#5, 27#5, 28#5] →
        r ∈ [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] →
        r ∈ [24#5, 25#5, 26#5, 27#5, 28#5] →
        s4.readReg64 (.gpr r) = s0.readReg64 (.gpr r) := fun r ha hb hc =>
      (hk4.1 r ha).trans ((hk3.1 r hb).trans ((hk2.1 r hb).trans (hk1.1 r hc)))
    exact ⟨r19, r20, r21, r22, r23, r24, k 25#5 (by decide) (by decide) (by decide),
      k 26#5 (by decide) (by decide) (by decide), k 27#5 (by decide) (by decide) (by decide),
      k 28#5 (by decide) (by decide) (by decide), rfp,
      hk4.2.2.trans (hk3.2.2.trans (hk2.2.2.trans hk1.2.2))⟩

end Harness.Sha2.C512
