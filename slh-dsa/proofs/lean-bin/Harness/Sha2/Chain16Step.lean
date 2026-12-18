/-
One iteration of the inner loop of `chain_blocks_portable::<16>` (`0x2189d4` back to `0x2189d4` or
on to `0x218bd0`): build the block at `sp + 0x1c0`, schedule it, run the 64 rounds and fold the
first four state words into the next value.
-/
import Harness.Sha2.BvBits
import Harness.Sha2.Chain16P1
import Harness.Sha2.Chain16P2
import Harness.Sha2.Chain16P3
import Harness.Sha2.Chain16Iter
import Harness.MemOps
import Harness.Sha2.Sha256FromL1
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Chain16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

theorem ex_lo (a b : BitVec 32) : (a ++ b).extractLsb' 0 32 = b := by bv_lanes
theorem ex_hi (a b : BitVec 32) : (a ++ b).extractLsb' 32 32 = a := by bv_lanes

/-- The block cells as the inner loop's stores see them. -/
theorem blk_cells (p : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 32) :
    (p ↦ₛ enc32 [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15]) =
      ((p ↦₆₄ (w1 ++ w0)) ∗ ((p + 8#64) ↦₆₄ (w3 ++ w2)) ∗ ((p + 16#64) ↦₃₂ w4) ∗
       ((p + 20#64) ↦₃₂ w5) ∗ ((p + 24#64) ↦₃₂ w6) ∗ ((p + 28#64) ↦₃₂ w7) ∗
       ((p + 32#64) ↦₃₂ w8) ∗ ((p + 36#64) ↦₃₂ w9) ∗ ((p + 40#64) ↦₆₄ (w11 ++ w10)) ∗
       ((p + 48#64) ↦₆₄ (w13 ++ w12)) ∗ ((p + 56#64) ↦₆₄ (w15 ++ w14))) := by
  rw [words16]
  simp only [pointsTo64_split32, ex_lo, ex_hi, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem region64_open {tpc : BitVec 64} {s : State} {P F : SepProp} {post : State → SepProp → Prop}
    (p : BitVec 64)
    (h : ∀ u0 u1 : BitVec 64, ∀ u2 u3 u4 u5 u6 u7 : BitVec 32, ∀ u8 u9 u10 : BitVec 64,
      SepWP Harness.Text.textProg tpc s
        (((p ↦₆₄ u0) ∗ ((p + 8#64) ↦₆₄ u1) ∗ ((p + 16#64) ↦₃₂ u2) ∗
         ((p + 20#64) ↦₃₂ u3) ∗ ((p + 24#64) ↦₃₂ u4) ∗ ((p + 28#64) ↦₃₂ u5) ∗
         ((p + 32#64) ↦₃₂ u6) ∗ ((p + 36#64) ↦₃₂ u7) ∗ ((p + 40#64) ↦₆₄ u8) ∗
         ((p + 48#64) ↦₆₄ u9) ∗ ((p + 56#64) ↦₆₄ u10)) ∗ F) post)
    (hf : P = memRegion p 64 ∗ F := by sep_focus) :
    SepWP Harness.Text.textProg tpc s P post := by
  refine SepWP.memRegion_bytes p 64 (hf := hf) (h := fun bs hbs => ?_)
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19,
    y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31, y32, y33, y34, y35, y36, y37, y38,
    y39, y40, y41, y42, y43, y44, y45, y46, y47, y48, y49, y50, y51, y52, y53, y54, y55, y56, y57,
    y58, y59, y60, y61, y62, y63, rfl⟩ := list64 bs hbs
  rw [enc32_bytes, blk_cells]
  exact h _ _ _ _ _ _ _ _ _ _ _

/-- `enc32` of a word list with four leading words. -/
theorem split4 (p : BitVec 64) (a b c d : BitVec 32) (rest : List (BitVec 32)) :
    (p ↦ₛ enc32 (a :: b :: c :: d :: rest)) =
      ((p ↦₃₂ a) ∗ ((p + 4#64) ↦₃₂ b) ∗ ((p + 8#64) ↦₃₂ c) ∗ ((p + 12#64) ↦₃₂ d) ∗
       ((p + 16#64) ↦ₛ enc32 rest)) := by
  have h := cellsO_enc32 p (a :: b :: c :: d :: rest) 0
  simp only [Nat.mul_zero, BitVec.add_zero] at h
  rw [← h, ← cellsO_enc32 p rest 4]
  simp only [List.map_cons, cellsO, Nat.reduceMul, Nat.reduceAdd, BitVec.add_zero]

theorem t_bytes (t : BitVec 32) :
    t = t.extractLsb' 24 8 ++ t.extractLsb' 16 8 ++ t.extractLsb' 8 8 ++ t.extractLsb' 0 8 := by
  bv_lanes

theorem x6_eq (p38 p39 a b q14 q15 : BitVec 8) :
    BitVec.setWidth 64 ((p39 ++ p38 ++ q15 ++ q14).extractLsb' 16 16 ++ a ++ b) =
      BitVec.setWidth 64 (p39 ++ p38 ++ a ++ b) := by
  bv_lanes

theorem four_head {α : Type} (l : List α) (h : 4 ≤ l.length) :
    ∃ a b c d rest, l = a :: b :: c :: d :: rest := by
  match l, h with
  | a :: b :: c :: d :: rest, _ => exact ⟨a, b, c, d, rest, rfl⟩

theorem cells_region (p : BitVec 64) (a b c d : BitVec 32) (rest : List (BitVec 32))
    (hr : rest.length = 60) :
    ((p ↦₃₂ a) ∗ ((p + 4#64) ↦₃₂ b) ∗ ((p + 8#64) ↦₃₂ c) ∗ ((p + 12#64) ↦₃₂ d) ∗
       ((p + 16#64) ↦ₛ enc32 rest)) ⊢ memRegion p 256 := by
  rw [← split4]
  have h := pointsToBytes_entails_memRegion p (enc32 (a :: b :: c :: d :: rest))
  rwa [enc32_length, List.length_cons, List.length_cons, List.length_cons, List.length_cons, hr] at h

theorem bytes_region (p : BitVec 64) (ws : List (BitVec 32)) (hr : ws.length = 64) :
    (p ↦ₛ enc32 ws) ⊢ memRegion p 256 := by
  have h := pointsToBytes_entails_memRegion p (enc32 ws)
  rwa [enc32_length, hr] at h

/-- The stack the inner loop owns between iterations. -/
def IMem (sp : BitVec 64) (W0 W1 W2 W3 W10 W11 W12 W13 : BitVec 32) (p16 p17 : BitVec 8)
    (w0 w1 w2 w3 w4 w5 w6 w7 ew : BitVec 32) (j90 j98 : BitVec 64) (j2c8 j2cc : BitVec 32)
    (F : SepProp) : SepProp :=
  memRegion (sp + 0xc0#64) 256 ∗ memRegion (sp + 0x1c0#64) 256 ∗
  ((sp + 0x5c#64) ↦₃₂ (0#16 ++ p17 ++ p16)) ∗ ((sp + 0x60#64) ↦₆₄ (W11 ++ W10)) ∗
  ((sp + 0x68#64) ↦₆₄ (W13 ++ W12)) ∗ ((sp + 0x70#64) ↦₆₄ (W1 ++ W0)) ∗
  ((sp + 0x78#64) ↦₆₄ (W3 ++ W2)) ∗
  ((sp + 0x90#64) ↦₆₄ j90) ∗ ((sp + 0x98#64) ↦₆₄ j98) ∗ ((sp + 0x2c8#64) ↦₃₂ j2c8) ∗
  ((sp + 0x2cc#64) ↦₃₂ j2cc) ∗
  ((sp + 0x3c#64) ↦₃₂ w1) ∗ ((sp + 0x40#64) ↦₃₂ w2) ∗ ((sp + 0x44#64) ↦₃₂ w3) ∗
  ((sp + 0x48#64) ↦₃₂ w0) ∗ ((sp + 0x4c#64) ↦₃₂ w7) ∗ ((sp + 0x50#64) ↦₃₂ w6) ∗
  ((sp + 0x54#64) ↦₃₂ w5) ∗ ((sp + 0x58#64) ↦₃₂ w4) ∗
  ((sp + 0x8c#64) ↦₃₂ ew) ∗ KTab ∗ F

set_option maxHeartbeats 16000000 in
theorem istep (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (W0 W1 W2 W3 W10 W11 W12 W13 W14 W15 : BitVec 32) (p16 p17 p38 p39 : BitVec 8)
    (q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 : BitVec 8) (t : BitVec 32)
    (B : List (BitVec 8))
    (hB : Spec.SHA256.blockWords B = [W0, W1, W2, W3,
      p16 ++ p17 ++ t.extractLsb' 24 8 ++ t.extractLsb' 16 8,
      t.extractLsb' 8 8 ++ t.extractLsb' 0 8 ++ q0 ++ q1, q2 ++ q3 ++ q4 ++ q5, q6 ++ q7 ++ q8 ++ q9,
      q10 ++ q11 ++ q12 ++ q13, q14 ++ q15 ++ p38 ++ p39, W10, W11, W12, W13, W14, W15])
    (w0 w1 w2 w3 w4 w5 w6 w7 ew X0 X1 X2 X3 : BitVec 32)
    (hX : (Spec.SHA256.compress [w0, w1, w2, w3, w4, w5, w6, w7] B).take 4 = [X0, X1, X2, X3])
    (h16 : BitVec 16) (j90 j98 : BitVec 64) (j2c8 j2cc : BitVec 32) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2189d4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx24 : s.readReg64 (.gpr 24#5) = s.sp + 0x1c0#64)
    (hx20 : s.readReg64 (.gpr 20#5) = s.sp + 0xc0#64)
    (hx23 : s.readReg64 (.gpr 23#5) = 0x200708#64)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.setWidth 64 t)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (h16 ++ q1 ++ q0))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (q5 ++ q4 ++ q3 ++ q2))
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (q9 ++ q8 ++ q7 ++ q6))
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (q13 ++ q12 ++ q11 ++ q10))
    (hx6 : s.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (p39 ++ p38 ++ q15 ++ q14))
    (hd8 : BitVec.truncate 64 (s.readVReg128 8#5) = W15 ++ W14)
    (hnext : ∀ s' : State, s'.pc = (if t + 1#32 = ew then 0x218bd0#64 else 0x2189d4#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.setWidth 64 (t + 1#32) →
      s'.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (X0.extractLsb' 0 8 ++ X0.extractLsb' 8 8 ++
        X0.extractLsb' 16 8 ++ X0.extractLsb' 24 8) →
      s'.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (X1.extractLsb' 16 8 ++ X1.extractLsb' 24 8 ++
        X0.extractLsb' 0 8 ++ X0.extractLsb' 8 8) →
      s'.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (X2.extractLsb' 16 8 ++ X2.extractLsb' 24 8 ++
        X1.extractLsb' 0 8 ++ X1.extractLsb' 8 8) →
      s'.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (X3.extractLsb' 16 8 ++ X3.extractLsb' 24 8 ++
        X2.extractLsb' 0 8 ++ X2.extractLsb' 8 8) →
      s'.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (p39 ++ p38 ++ X3.extractLsb' 0 8 ++
        X3.extractLsb' 8 8) →
      s'.readReg64 (.gpr 19#5) = BitVec.setWidth 64 (0#16 ++ t.extractLsb' 0 8 ++ 0#8) →
      s'.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (t.extractLsb' 8 8) →
      KeepRegsV [20#5, 23#5, 24#5] s s' →
      SepWP Harness.Text.textProg target s'
        (IMem s.sp W0 W1 W2 W3 W10 W11 W12 W13 p16 p17 w0 w1 w2 w3 w4 w5 w6 w7 ew
          (W11 ++ W10) (W13 ++ W12) (t.extractLsb' 16 8 ++ t.extractLsb' 24 8 ++ p17 ++ p16)
          (p39 ++ p38 ++ q15 ++ q14) F) post) :
    SepWP Harness.Text.textProg target s
      (IMem s.sp W0 W1 W2 W3 W10 W11 W12 W13 p16 p17 w0 w1 w2 w3 w4 w5 w6 w7 ew j90 j98 j2c8 j2cc F)
      post := by
  unfold IMem
  refine SepWP.region_split (s.sp + 0x1c0#64) 256 64 192 (h := ?_)
  refine region64_open (s.sp + 0x1c0#64) (fun u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 => ?_)
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Sched.pre_eq (Eq.symm (by sep_frame)) (p1 hms s p16 p17 q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11
    q12 q13 q14 q15 p38 p39 (t.extractLsb' 0 8) (t.extractLsb' 8 8) (t.extractLsb' 16 8)
    (t.extractLsb' 24 8) h16 (W11 ++ W10) (W13 ++ W12) (W1 ++ W0) (W3 ++ W2) j90 j98 u0 u1 u2 u3 u4
    u5 u6 u7 j2c8 j2cc u8 u9 u10 _ target post hpc hrun hal hx24 (by rw [hx22, ← t_bytes]) hx28
    hx26 hx29 hx25 hx6 ?_)
  intro s1 hpc1 hrun1 hal1 hsp1 hx8_1 hx24_1 hx21_1 hx19_1 hx27_1 hk1
  rw [hd8]
  -- message schedule
  refine Sched.pre_eq (Eq.symm (by
      rw [arr0_eq _ _ (blockWords_length B), hB, blk_cells]
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      sep_frame)) (sched_loop (s.sp + 0x1c0#64) (Spec.SHA256.blockWords B) (blockWords_length B) 48 0
    s1 _ target post (by omega) (by omega) hpc1 hrun1 hal1 hx24_1 (by rw [hx8_1] <;> rfl) ?_)
  intro s2 hpc2 hrun2 hal2 hsp2 hk2
  have hsp2' : s2.sp = s.sp := hsp2.trans hsp1
  -- copy to the round buffer
  refine Sched.pre_eq (Eq.symm (by
      rw [hsp2', arr48_eq]
      sep_frame)) (p2 hmc s2 (enc32 (Spec.SHA256.schedule B)) (schedule_enc_length B) w0 w1 w2 w3 w4 w5 w6 w7
    _ target post hpc2 hrun2 hal2 ?_)
  intro s3 hpc3 hrun3 hal3 hsp3 hx10_3 hregs3 hx27_3 hx30_3 hx4_3 hx7_3 hk3
  have hsp3' : s3.sp = s.sp := hsp3.trans hsp2'
  have hx23_3 : s3.readReg64 (.gpr 23#5) = 0x200708#64 := by
    rw [hk3.1 23#5 (by decide), hk2.1 23#5 (by decide), hk1.1 23#5 (by decide), hx23]
  have hx20_3 : s3.readReg64 (.gpr 20#5) = s.sp + 0xc0#64 := by
    rw [hk3.1 20#5 (by decide), hk2.1 20#5 (by decide), hk1.1 20#5 (by decide), hx20]
  -- 64 rounds
  refine Sched.pre_eq (Eq.symm (by
      rw [hsp2', cellsO_enc32]
      simp only [Nat.mul_zero, BitVec.add_zero]
      sep_frame)) (round_loop (s.sp + 0xc0#64) (Spec.SHA256.schedule B) (SF256.schedule_length B)
    (w0, w1, w2, w3, w4, w5, w6, w7) 64 0 s3 _ target post (by omega) (by omega) hpc3 hrun3 hal3
    hx23_3 hx20_3 (by rw [hx10_3] <;> rfl) (by simpa [rounds] using hregs3) ?_)
  intro s4 hpc4 hrun4 hal4 hsp4 hregs4 hx15_4 hk4
  have hsp4' : s4.sp = s.sp := hsp4.trans hsp3'
  rw [SF256.compress_eq w0 w1 w2 w3 w4 w5 w6 w7 B _ rfl] at hX
  simp only [List.take, List.cons.injEq, and_true] at hX
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hX
  obtain ⟨h16_4, -, h9_4, h8_4, -⟩ := hregs4
  obtain ⟨a, b, c, d, rest, hsch⟩ := four_head (Spec.SHA256.schedule B) (by rw [SF256.schedule_length]; omega)
  have hrest : rest.length = 60 := by
    have := SF256.schedule_length B; rw [hsch] at this; simp at this; omega
  have hx22_4 : s4.readReg64 (.gpr 22#5) = BitVec.setWidth 64 t := by
    rw [hk4.1 22#5 (by decide), hk3.1 22#5 (by decide), hk2.1 22#5 (by decide),
      hk1.1 22#5 (by decide), hx22]
  -- fold the first four words
  refine Sched.pre_eq (Eq.symm (by
      rw [hsp4', cellsO_enc32, hsch, split4 (s.sp + 0x1c0#64)]
      simp only [Nat.mul_zero, BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
      sep_frame)) (p3 s4 _ _ _ _ w0 w1 w2 w3 t ew a b c d (p39 ++ p38 ++ q15 ++ q14) _ target post
    hpc4 hrun4 hal4 h16_4 hx15_4 h9_4 h8_4 (by rw [hk4.1 27#5 (by decide), hx27_3])
    (by rw [hk4.1 30#5 (by decide), hx30_3]) (by rw [hk4.1 4#5 (by decide), hx4_3])
    (by rw [hk4.1 7#5 (by decide), hx7_3]) hx22_4 ?_)
  intro s5 hpc5 hrun5 hal5 hsp5 hx22_5 hx28_5 hx26_5 hx29_5 hx25_5 hx6_5 hk5
  have hsp5' : s5.sp = s.sp := hsp5.trans hsp4'
  rw [x6_eq] at hx6_5
  have kv : KeepRegsV [20#5, 23#5, 24#5] s s5 := by
    refine ⟨?_, trivial, ?_⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · rw [hk5.1 20#5 (by decide), hk4.1 20#5 (by decide), hk3.1 20#5 (by decide),
          hk2.1 20#5 (by decide), hk1.1 20#5 (by decide)]
      · rw [hk5.1 23#5 (by decide), hk4.1 23#5 (by decide), hk3.1 23#5 (by decide),
          hk2.1 23#5 (by decide), hk1.1 23#5 (by decide)]
      · rw [hk5.1 24#5 (by decide), hk4.1 24#5 (by decide), hk3.1 24#5 (by decide),
          hk2.1 24#5 (by decide), hx24_1, hx24]
    · rw [hk5.2.2, hk4.2.2, hk3.2.2, hk2.2.2, hk1.2.2]
  have hx19_5 : s5.readReg64 (.gpr 19#5) = BitVec.setWidth 64 (0#16 ++ t.extractLsb' 0 8 ++ 0#8) := by
    rw [hk5.1 19#5 (by decide), hk4.1 19#5 (by decide), hk3.1 19#5 (by decide),
      hk2.1 19#5 (by decide), hx19_1]
  have hx21_5 : s5.readReg64 (.gpr 21#5) = BitVec.setWidth 64 (t.extractLsb' 8 8) := by
    rw [hk5.1 21#5 (by decide), hk4.1 21#5 (by decide), hk3.1 21#5 (by decide),
      hk2.1 21#5 (by decide), hx21_1]
  have hL1 := cells_region (s.sp + 0x1c0#64) (rv ((rounds (Spec.SHA256.schedule B) (w0, w1, w2, w3, w4, w5, w6, w7) 64).1 + w0))
    (rv ((rounds (Spec.SHA256.schedule B) (w0, w1, w2, w3, w4, w5, w6, w7) 64).2.1 + w1))
    (rv ((rounds (Spec.SHA256.schedule B) (w0, w1, w2, w3, w4, w5, w6, w7) 64).2.2.1 + w2))
    (rv ((rounds (Spec.SHA256.schedule B) (w0, w1, w2, w3, w4, w5, w6, w7) 64).2.2.2.1 + w3)) rest hrest
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hL1
  have hL2 := bytes_region (s.sp + 0xc0#64) (a :: b :: c :: d :: rest) (by simp [hrest])
  rw [hsp4']
  refine SepWP.focus_weaken hL1 (h := ?_)
  refine SepWP.focus_weaken hL2 (h := ?_)
  refine Sched.pre_eq ?_ (hnext s5 hpc5 hrun5 hal5 hsp5' hx22_5 hx28_5 hx26_5 hx29_5 hx25_5 hx6_5
    hx19_5 hx21_5 kv)
  unfold IMem
  ac_rfl

end Harness.Sha2.Chain16
