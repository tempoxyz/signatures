/-
The block-load phase of compress_portable stated over the 128-byte block as one list.
-/
import Harness.Sha2.Sha512CompressFrame
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.C512

arm64_proof_prelude

theorem w16 (b w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 64) :
    ((b + 672#64) ↦ₛ enc64 [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15]) =
    (((b + 672#64) ↦₆₄ w0) ∗ ((b + 680#64) ↦₆₄ w1) ∗ ((b + 688#64) ↦₆₄ w2) ∗ ((b + 696#64) ↦₆₄ w3) ∗ ((b + 704#64) ↦₆₄ w4) ∗ ((b + 712#64) ↦₆₄ w5) ∗ ((b + 720#64) ↦₆₄ w6) ∗ ((b + 728#64) ↦₆₄ w7) ∗ ((b + 736#64) ↦₆₄ w8) ∗ ((b + 744#64) ↦₆₄ w9) ∗ ((b + 752#64) ↦₆₄ w10) ∗ ((b + 760#64) ↦₆₄ w11) ∗ ((b + 768#64) ↦₆₄ w12) ∗ ((b + 776#64) ↦₆₄ w13) ∗ ((b + 784#64) ↦₆₄ w14) ∗ ((b + 792#64) ↦₆₄ w15)) := by
  have h := cells_enc64 (b + 672#64) [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15] 0
  simp only [Nat.mul_zero, BitVec.add_zero] at h
  rw [← h]
  simp only [cells, List.map_cons, List.map_nil, Nat.reduceMul, Nat.reduceAdd, Nat.zero_add,
    Nat.mul_zero, BitVec.add_zero, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

theorem mr128 (b : BitVec 64) :
    memRegion (b + 672#64) 128 = ∃∗ w0, ∃∗ w1, ∃∗ w2, ∃∗ w3, ∃∗ w4, ∃∗ w5, ∃∗ w6, ∃∗ w7, ∃∗ w8, ∃∗ w9, ∃∗ w10, ∃∗ w11, ∃∗ w12, ∃∗ w13, ∃∗ w14, ∃∗ w15,
      (((b + 672#64) ↦₆₄ w0) ∗ ((b + 680#64) ↦₆₄ w1) ∗ ((b + 688#64) ↦₆₄ w2) ∗ ((b + 696#64) ↦₆₄ w3) ∗ ((b + 704#64) ↦₆₄ w4) ∗ ((b + 712#64) ↦₆₄ w5) ∗ ((b + 720#64) ↦₆₄ w6) ∗ ((b + 728#64) ↦₆₄ w7) ∗ ((b + 736#64) ↦₆₄ w8) ∗ ((b + 744#64) ↦₆₄ w9) ∗ ((b + 752#64) ↦₆₄ w10) ∗ ((b + 760#64) ↦₆₄ w11) ∗ ((b + 768#64) ↦₆₄ w12) ∗ ((b + 776#64) ↦₆₄ w13) ∗ ((b + 784#64) ↦₆₄ w14) ∗ ((b + 792#64) ↦₆₄ w15)) := by
  rw [memRegion_uncons _ (n := 128) (by decide) (by decide), show (128 : Nat) - 8 = 120 from rfl,
    memRegion_uncons _ (n := 120) (by decide) (by decide), show (120 : Nat) - 8 = 112 from rfl,
    memRegion_uncons _ (n := 112) (by decide) (by decide), show (112 : Nat) - 8 = 104 from rfl,
    memRegion_uncons _ (n := 104) (by decide) (by decide), show (104 : Nat) - 8 = 96 from rfl,
    memRegion_uncons _ (n := 96) (by decide) (by decide), show (96 : Nat) - 8 = 88 from rfl,
    memRegion_uncons _ (n := 88) (by decide) (by decide), show (88 : Nat) - 8 = 80 from rfl,
    memRegion_uncons _ (n := 80) (by decide) (by decide), show (80 : Nat) - 8 = 72 from rfl,
    memRegion_uncons _ (n := 72) (by decide) (by decide), show (72 : Nat) - 8 = 64 from rfl,
    memRegion_uncons _ (n := 64) (by decide) (by decide), show (64 : Nat) - 8 = 56 from rfl,
    memRegion_uncons _ (n := 56) (by decide) (by decide), show (56 : Nat) - 8 = 48 from rfl,
    memRegion_uncons _ (n := 48) (by decide) (by decide), show (48 : Nat) - 8 = 40 from rfl,
    memRegion_uncons _ (n := 40) (by decide) (by decide), show (40 : Nat) - 8 = 32 from rfl,
    memRegion_uncons _ (n := 32) (by decide) (by decide), show (32 : Nat) - 8 = 24 from rfl,
    memRegion_uncons _ (n := 24) (by decide) (by decide), show (24 : Nat) - 8 = 16 from rfl,
    memRegion_uncons _ (n := 16) (by decide) (by decide), show (16 : Nat) - 8 = 8 from rfl,
    memRegion_uncons _ (n := 8) (by decide) (by decide), show (8 : Nat) - 8 = 0 from rfl,
    memRegion_zero]
  simp only [sepExists_sepConj_right, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

theorem blockWords_length (blk : List (BitVec 8)) : (Spec.SHA512.blockWords blk).length = 16 := by
  simp [Spec.SHA512.blockWords]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
theorem loads_blk (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 128 ≤ len)
    (hlen : len < 2 ^ 64) (blk : List (BitVec 8)) (hblk : blk.length = 128)
    (v0 v1 v2 v3 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x220e18#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 len)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 off)
    (hx23 : s.readReg64 (.gpr 23#5) = data)
    (hnext : ∀ (s' : State) (x0 x1 x2 x3 : BitVec 64),
      s'.pc = 0x2213f0#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = s.sp + 672#64 → s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (8 * 0) →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗ (s.sp ↦₆₄ x0) ∗ ((s.sp + 8#64) ↦₆₄ x1) ∗ ((s.sp + 16#64) ↦₆₄ x2) ∗ ((s.sp + 24#64) ↦₆₄ x3) ∗
         ((s.sp + 672#64) ↦ₛ enc64 (Spec.SHA512.blockWords blk)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗ (s.sp ↦₆₄ v0) ∗ ((s.sp + 8#64) ↦₆₄ v1) ∗ ((s.sp + 16#64) ↦₆₄ v2) ∗ ((s.sp + 24#64) ↦₆₄ v3) ∗
       ((s.sp + 672#64) ↦₆₄ w0) ∗ ((s.sp + 680#64) ↦₆₄ w1) ∗ ((s.sp + 688#64) ↦₆₄ w2) ∗ ((s.sp + 696#64) ↦₆₄ w3) ∗ ((s.sp + 704#64) ↦₆₄ w4) ∗ ((s.sp + 712#64) ↦₆₄ w5) ∗ ((s.sp + 720#64) ↦₆₄ w6) ∗ ((s.sp + 728#64) ↦₆₄ w7) ∗ ((s.sp + 736#64) ↦₆₄ w8) ∗ ((s.sp + 744#64) ↦₆₄ w9) ∗ ((s.sp + 752#64) ↦₆₄ w10) ∗ ((s.sp + 760#64) ↦₆₄ w11) ∗ ((s.sp + 768#64) ↦₆₄ w12) ∗ ((s.sp + 776#64) ↦₆₄ w13) ∗ ((s.sp + 784#64) ↦₆₄ w14) ∗ ((s.sp + 792#64) ↦₆₄ w15) ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, b64, b65, b66, b67, b68, b69, b70, b71, b72, b73, b74, b75, b76, b77, b78, b79, b80, b81, b82, b83, b84, b85, b86, b87, b88, b89, b90, b91, b92, b93, b94, b95, b96, b97, b98, b99, b100, b101, b102, b103, b104, b105, b106, b107, b108, b109, b110, b111, b112, b113, b114, b115, b116, b117, b118, b119, b120, b121, b122, b123, b124, b125, b126, b127, rfl⟩ := blk_lit blk hblk
  rw [blk_B8]
  simp only [sepConj_assoc]
  refine loads_cells s data off len hoff hlen b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 b64 b65 b66 b67 b68 b69 b70 b71 b72 b73 b74 b75 b76 b77 b78 b79 b80 b81 b82 b83 b84 b85 b86 b87 b88 b89 b90 b91 b92 b93 b94 b95 b96 b97 b98 b99 b100 b101 b102 b103 b104 b105 b106 b107 b108 b109 b110 b111 b112 b113 b114 b115 b116 b117 b118 b119 b120 b121 b122 b123 b124 b125 b126 b127 v0 v1 v2 v3 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 F target post
    hpc hrun hal hx21 hx22 hx23 ?_
  intro s' x0 x1 x2 x3 a1 a2 a3 a4 a5 a6 a7
  have h := hnext s' x0 x1 x2 x3 a1 a2 a3 a4 a5 a6 a7
  rw [blk_B8, blockWords_lit, w16] at h
  simp only [sepConj_assoc] at h
  exact h

end Harness.Sha2.C512
