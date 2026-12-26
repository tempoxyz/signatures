/-
One nonempty block of `chain_blocks_portable::<16>` (`0x218748` → back to `0x218748`/`0x218bec`):
the head, the inner loop and the write-back, with the block as one byte list.
-/
import Harness.Sha2.Chain16Head
import Harness.Sha2.Chain16Tail
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Chain16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

/-- The stack cells (and the two counter cells) one block of the outer loop owns. -/
def BMem (sp0 bp c3 c5 iv n : BitVec 64) (t0 ew w0 w1 w2 w3 w4 w5 w6 w7 k8c k5c k2c8 k2cc : BitVec 32)
    (k20 k28 k60 k68 k70 k78 ka0 ka8 kb0 kb8 k90 k98 : BitVec 64) : SepProp :=
  ((c3 + iv <<< 2) ↦₃₂ᵣ t0) ∗ ((c5 + iv <<< 2) ↦₃₂ᵣ ew) ∗ ((sp0 + 0x8c#64) ↦₃₂ k8c) ∗
  ((sp0 + 0x20#64) ↦₆₄ k20) ∗ ((sp0 + 0x28#64) ↦₆₄ k28) ∗ ((sp0 + 0x5c#64) ↦₃₂ k5c) ∗
  ((sp0 + 0x60#64) ↦₆₄ k60) ∗ ((sp0 + 0x68#64) ↦₆₄ k68) ∗ ((sp0 + 0x70#64) ↦₆₄ k70) ∗
  ((sp0 + 0x78#64) ↦₆₄ k78) ∗ ((sp0 + 0xa0#64) ↦₆₄ ka0) ∗ ((sp0 + 0xa8#64) ↦₆₄ ka8) ∗
  ((sp0 + 0xb0#64) ↦₆₄ kb0) ∗ ((sp0 + 0xb8#64) ↦₆₄ kb8) ∗
  memRegion (sp0 + 0xc0#64) 256 ∗ memRegion (sp0 + 0x1c0#64) 256 ∗
  ((sp0 + 0x90#64) ↦₆₄ k90) ∗ ((sp0 + 0x98#64) ↦₆₄ k98) ∗ ((sp0 + 0x2c8#64) ↦₃₂ k2c8) ∗
  ((sp0 + 0x2cc#64) ↦₃₂ k2cc) ∗
  ((sp0 + 0x3c#64) ↦₃₂ w1) ∗ ((sp0 + 0x40#64) ↦₃₂ w2) ∗ ((sp0 + 0x44#64) ↦₃₂ w3) ∗
  ((sp0 + 0x48#64) ↦₃₂ w0) ∗ ((sp0 + 0x4c#64) ↦₃₂ w7) ∗ ((sp0 + 0x50#64) ↦₃₂ w6) ∗
  ((sp0 + 0x54#64) ↦₃₂ w5) ∗ ((sp0 + 0x58#64) ↦₃₂ w4) ∗ KTab ∗
  ((sp0 + 0x8#64) ↦₆₄ bp) ∗ ((sp0 + 0x10#64) ↦₆₄ c3) ∗ ((sp0 + 0x18#64) ↦₆₄ c5) ∗
  ((sp0 + 0x30#64) ↦₆₄ n)

theorem pts64 (a : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 : BitVec 8) (F : SepProp) :
    ((a ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63]) ∗ F) = (((a + 0#64) ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗ ((a + 3#64) ↦₈ b3) ∗ ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗ ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7) ∗ ((a + 8#64) ↦₈ b8) ∗ ((a + 9#64) ↦₈ b9) ∗ ((a + 10#64) ↦₈ b10) ∗ ((a + 11#64) ↦₈ b11) ∗ ((a + 12#64) ↦₈ b12) ∗ ((a + 13#64) ↦₈ b13) ∗ ((a + 14#64) ↦₈ b14) ∗ ((a + 15#64) ↦₈ b15) ∗ ((a + 16#64) ↦₈ b16) ∗ ((a + 17#64) ↦₈ b17) ∗ ((a + 18#64) ↦₈ b18) ∗ ((a + 19#64) ↦₈ b19) ∗ ((a + 20#64) ↦₈ b20) ∗ ((a + 21#64) ↦₈ b21) ∗ ((a + 22#64) ↦₈ b22) ∗ ((a + 23#64) ↦₈ b23) ∗ ((a + 24#64) ↦₈ b24) ∗ ((a + 25#64) ↦₈ b25) ∗ ((a + 26#64) ↦₈ b26) ∗ ((a + 27#64) ↦₈ b27) ∗ ((a + 28#64) ↦₈ b28) ∗ ((a + 29#64) ↦₈ b29) ∗ ((a + 30#64) ↦₈ b30) ∗ ((a + 31#64) ↦₈ b31) ∗ ((a + 32#64) ↦₈ b32) ∗ ((a + 33#64) ↦₈ b33) ∗ ((a + 34#64) ↦₈ b34) ∗ ((a + 35#64) ↦₈ b35) ∗ ((a + 36#64) ↦₈ b36) ∗ ((a + 37#64) ↦₈ b37) ∗ ((a + 38#64) ↦₈ b38) ∗ ((a + 39#64) ↦₈ b39) ∗ ((a + 40#64) ↦₈ b40) ∗ ((a + 41#64) ↦₈ b41) ∗ ((a + 42#64) ↦₈ b42) ∗ ((a + 43#64) ↦₈ b43) ∗ ((a + 44#64) ↦₈ b44) ∗ ((a + 45#64) ↦₈ b45) ∗ ((a + 46#64) ↦₈ b46) ∗ ((a + 47#64) ↦₈ b47) ∗ ((a + 48#64) ↦₈ b48) ∗ ((a + 49#64) ↦₈ b49) ∗ ((a + 50#64) ↦₈ b50) ∗ ((a + 51#64) ↦₈ b51) ∗ ((a + 52#64) ↦₈ b52) ∗ ((a + 53#64) ↦₈ b53) ∗ ((a + 54#64) ↦₈ b54) ∗ ((a + 55#64) ↦₈ b55) ∗ ((a + 56#64) ↦₈ b56) ∗ ((a + 57#64) ↦₈ b57) ∗ ((a + 58#64) ↦₈ b58) ∗ ((a + 59#64) ↦₈ b59) ∗ ((a + 60#64) ↦₈ b60) ∗ ((a + 61#64) ↦₈ b61) ∗ ((a + 62#64) ↦₈ b62) ∗ ((a + 63#64) ↦₈ b63) ∗ F) := by
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, sepConj_assoc, BitVec.add_assoc,
    BitVec.reduceAdd, BitVec.add_zero]

theorem blkOf_eq (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 : BitVec 8) (m : Nat) (hm : m < 2 ^ 32) (g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 : BitVec 8) :
    blkOf [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] m [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15] =
      [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, (BitVec.ofNat 32 m).extractLsb' 24 8, (BitVec.ofNat 32 m).extractLsb' 16 8,
        (BitVec.ofNat 32 m).extractLsb' 8 8, (BitVec.ofNat 32 m).extractLsb' 0 8, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] := by
  have h4 : Spec.toByte m 4 = [(BitVec.ofNat 32 m).extractLsb' 24 8, (BitVec.ofNat 32 m).extractLsb' 16 8,
      (BitVec.ofNat 32 m).extractLsb' 8 8, (BitVec.ofNat 32 m).extractLsb' 0 8] := by
    have := toByte4 (BitVec.ofNat 32 m)
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm] at this
  rw [blkOf, h4]
  rfl

theorem G_length (st : List (BitVec 32)) (P q : List (BitVec 8)) (t r : Nat) :
    (G st P q t (r + 1)).length = 16 := by
  rw [G_succ_last]; exact hstep_length _ _ _ _

theorem KeepRegs8.transV {rs : List (BitVec 5)} {a b c : State} (h1 : KeepRegs8 rs a b)
    (h2 : KeepRegsV rs b c) : KeepRegs8 rs a c :=
  ⟨fun r hr => (h2.1 r hr).trans (h1.1 r hr), by rw [h2.2.2]; exact h1.2⟩

set_option maxHeartbeats 16000000 in
theorem nblock (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (sp0 bp iv c3 c5 a n : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 : BitVec 8)
    (t0 ew w0 w1 w2 w3 w4 w5 w6 w7 j8c j5c j2c8 j2cc : BitVec 32)
    (j20 j28 j60 j68 j70 j78 ja0 ja8 jb0 jb8 j90 j98 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218748#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = sp0)
    (hx11 : s.readReg64 (.gpr 11#5) = bp) (hx1 : s.readReg64 (.gpr 1#5) = iv)
    (hx3 : s.readReg64 (.gpr 3#5) = c3) (hx5 : s.readReg64 (.gpr 5#5) = c5) (ha : bp + iv <<< 6 = a)
    (hx24 : s.readReg64 (.gpr 24#5) = sp0 + 0x1c0#64)
    (hx20 : s.readReg64 (.gpr 20#5) = sp0 + 0xc0#64)
    (hx23 : s.readReg64 (.gpr 23#5) = 0x200708#64)
    (hne : ew.ule t0 = false)
    (hk : ∀ (s' : State) (k8c k5c k2c8 k2cc : BitVec 32)
        (k20 k28 k60 k68 k70 k78 ka0 ka8 kb0 kb8 k90 k98 : BitVec 64),
      s'.pc = (if iv + 1#64 = n then 0x218bec#64 else 0x218748#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = sp0 →
      s'.readReg64 (.gpr 1#5) = iv + 1#64 → s'.readReg64 (.gpr 2#5) = n →
      s'.readReg64 (.gpr 3#5) = c3 → s'.readReg64 (.gpr 5#5) = c5 → s'.readReg64 (.gpr 11#5) = bp →
      KeepRegs8 [20#5, 23#5, 24#5] s s' →
      SepWP Harness.Text.textProg target s'
        (BMem sp0 bp c3 c5 iv n t0 ew w0 w1 w2 w3 w4 w5 w6 w7 k8c k5c k2c8 k2cc
          k20 k28 k60 k68 k70 k78 ka0 ka8 kb0 kb8 k90 k98 ∗
         (a ↦ₛ blkOf [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] (ew.toNat - 1)
            (G [w0, w1, w2, w3, w4, w5, w6, w7] [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] [b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37] t0.toNat (ew.toNat - t0.toNat))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (BMem sp0 bp c3 c5 iv n t0 ew w0 w1 w2 w3 w4 w5 w6 w7 j8c j5c j2c8 j2cc
          j20 j28 j60 j68 j70 j78 ja0 ja8 jb0 jb8 j90 j98 ∗ (a ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63]) ∗ F) post := by
  have hlt : t0.toNat < ew.toNat := by
    simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] at hne; exact hne
  have he := ew.isLt
  have het : BitVec.ofNat 32 ew.toNat = ew := by simp
  have htt : BitVec.ofNat 32 t0.toNat = t0 := by simp
  rw [pts64]
  unfold BMem
  refine Sched.pre_eq (Eq.symm (by sep_frame)) (lhead s sp0 bp iv c3 c5 a b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63
    t0 ew j8c j5c j20 j28 j60 j68 j70 j78 ja0 ja8 jb0 jb8 _ target post hpc hrun hal hsp hx11 hx1 hx3 hx5 ha hne ?_)
  intro s1 y0 y1 y2 y3 hpc1 hrun1 hal1 hsp1 hx22 hx28 hx26 hx29 hx25 hx6 hd8 hk1
  have hQ : QRegs s1 b38 b39 [b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37] := ⟨⟨0#16, hx28⟩, hx26, hx29, hx25, hx6⟩
  have hl := iloop hms hmc w0 w1 w2 w3 w4 w5 w6 w7 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63]
    (b0 ++ b1 ++ b2 ++ b3) (b4 ++ b5 ++ b6 ++ b7) (b8 ++ b9 ++ b10 ++ b11) (b12 ++ b13 ++ b14 ++ b15) (b40 ++ b41 ++ b42 ++ b43) (b44 ++ b45 ++ b46 ++ b47) (b48 ++ b49 ++ b50 ++ b51) (b52 ++ b53 ++ b54 ++ b55) (b56 ++ b57 ++ b58 ++ b59) (b60 ++ b61 ++ b62 ++ b63)
    b16 b17 b38 b39 (fun t b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 ht => bw_blk b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 t ht b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37) ew.toNat he
    (ew.toNat - t0.toNat - 1) t0.toNat [b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37] s1 j90 j98 j2c8 j2cc
  simp only [het, htt] at hl
  rw [← hsp1]
  refine Sched.pre_eq (Eq.symm (by unfold IMem; sep_frame)) (hl _ target post (by omega) rfl hpc1 hrun1 hal1
    (by rw [hk1.1 24#5 (by simp), hx24, hsp1]) (by rw [hk1.1 20#5 (by simp), hx20, hsp1])
    (by rw [hk1.1 23#5 (by simp), hx23]) (by rw [hx22]) hQ hd8 ?_)
  intro s2 j2cc' hpc2 hrun2 hal2 hsp2 hx22b hQ2 hx19 hx21 hk2
  have hr : ew.toNat - t0.toNat - 1 + 1 = ew.toNat - t0.toNat := by omega
  have hm : t0.toNat + (ew.toNat - t0.toNat - 1) = ew.toNat - 1 := by omega
  rw [hr] at hQ2
  rw [hm] at hx19 hx21 ⊢
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, hg⟩ := len16 (G [w0, w1, w2, w3, w4, w5, w6, w7] [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] [b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37] t0.toNat
    (ew.toNat - t0.toNat)) (by rw [← hr]; exact G_length _ _ _ _ _)
  rw [hg] at hQ2
  simp only [QRegs] at hQ2
  obtain ⟨⟨h16, hx28'⟩, hx26', hx29', hx25', hx6'⟩ := hQ2
  refine Sched.pre_eq (Eq.symm (by unfold IMem; sep_frame)) (xtail s2 s1.sp a iv n bp c3 c5 h16
    ((BitVec.ofNat 32 (ew.toNat - 1)).extractLsb' 8 8) ((BitVec.ofNat 32 (ew.toNat - 1)).extractLsb' 0 8)
    g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 b38 b39 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39
    _ _ target post hpc2 hrun2 hal2 hsp2 hx19 hx21 hx28' hx26' hx29' hx25' hx6' ?_)
  intro s3 hpc3 hrun3 hal3 hsp3 hx1' hx2' hx3' hx5' hx11' hk3
  rw [hg, blkOf_eq b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 (ew.toNat - 1) (by omega) g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15, pts64] at hk
  unfold BMem at hk
  rw [← hsp1] at hk
  simp only [wb_d0, wb_d8, wb_d16, wb_d24]
  exact Sched.pre_eq (Eq.symm (by sep_frame)) (hk s3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpc3 hrun3 hal3 hsp3
    hx1' hx2' hx3' hx5' hx11' ((hk1.transV hk2).transV hk3))

end Harness.Sha2.Chain16
