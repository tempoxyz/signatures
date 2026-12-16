/-
One block of `chain_blocks_portable::<16>` from `0x218748`, empty or not: the block bytes become
`citer st B start end`.
-/
import Harness.Sha2.Chain16NBlk
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Chain16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

theorem len64 {α : Type} (l : List α) (h : l.length = 64) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 a51 a52 a53 a54 a55 a56 a57 a58 a59 a60 a61 a62 a63, l = [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57, a58, a59, a60, a61, a62, a63] := by
  match l, h with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: a16 :: a17 :: a18 :: a19 :: a20 :: a21 :: a22 :: a23 :: a24 :: a25 :: a26 :: a27 :: a28 :: a29 :: a30 :: a31 :: a32 :: a33 :: a34 :: a35 :: a36 :: a37 :: a38 :: a39 :: a40 :: a41 :: a42 :: a43 :: a44 :: a45 :: a46 :: a47 :: a48 :: a49 :: a50 :: a51 :: a52 :: a53 :: a54 :: a55 :: a56 :: a57 :: a58 :: a59 :: a60 :: a61 :: a62 :: a63 :: [], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37, a38, a39, a40, a41, a42, a43, a44, a45, a46, a47, a48, a49, a50, a51, a52, a53, a54, a55, a56, a57, a58, a59, a60, a61, a62, a63, rfl⟩

set_option maxHeartbeats 16000000 in
theorem oblock (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (sp0 bp iv c3 c5 a n : BitVec 64)
    (B : List (BitVec 8)) (hB : B.length = 64)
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
    (hk : ∀ (s' : State) (k8c k5c k2c8 k2cc : BitVec 32)
        (k20 k28 k60 k68 k70 k78 ka0 ka8 kb0 kb8 k90 k98 : BitVec 64),
      s'.pc = (if iv + 1#64 = n then 0x218bec#64 else 0x218748#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = sp0 →
      s'.readReg64 (.gpr 1#5) = iv + 1#64 →
      s'.readReg64 (.gpr 3#5) = c3 → s'.readReg64 (.gpr 5#5) = c5 → s'.readReg64 (.gpr 11#5) = bp →
      KeepRegs8 [20#5, 23#5, 24#5] s s' →
      SepWP Harness.Text.textProg target s'
        (BMem sp0 bp c3 c5 iv n t0 ew w0 w1 w2 w3 w4 w5 w6 w7 k8c k5c k2c8 k2cc
          k20 k28 k60 k68 k70 k78 ka0 ka8 kb0 kb8 k90 k98 ∗
         (a ↦ₛ citer [w0, w1, w2, w3, w4, w5, w6, w7] B t0.toNat ew.toNat) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (BMem sp0 bp c3 c5 iv n t0 ew w0 w1 w2 w3 w4 w5 w6 w7 j8c j5c j2c8 j2cc
          j20 j28 j60 j68 j70 j78 ja0 ja8 jb0 jb8 j90 j98 ∗ (a ↦ₛ B) ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, rfl⟩ := len64 B hB
  cases hb : ew.ule t0 with
  | false =>
    have hlt : t0.toNat < ew.toNat := by
      simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] at hb; exact hb
    have hc : citer [w0, w1, w2, w3, w4, w5, w6, w7] [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] t0.toNat ew.toNat =
        blkOf [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] (ew.toNat - 1)
          (G [w0, w1, w2, w3, w4, w5, w6, w7] [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] [b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37] t0.toNat (ew.toNat - t0.toNat)) := by
      have h := citer_eq [w0, w1, w2, w3, w4, w5, w6, w7] [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] rfl (ew.toNat - t0.toNat - 1) t0.toNat
        [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] rfl rfl rfl
      rw [show t0.toNat + (ew.toNat - t0.toNat - 1) + 1 = ew.toNat by omega,
        show t0.toNat + (ew.toNat - t0.toNat - 1) = ew.toNat - 1 by omega,
        show ew.toNat - t0.toNat - 1 + 1 = ew.toNat - t0.toNat by omega] at h
      exact h
    rw [hc] at hk
    exact nblock hms hmc s sp0 bp iv c3 c5 a n b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 t0 ew w0 w1 w2 w3 w4 w5 w6 w7 j8c j5c j2c8 j2cc
      j20 j28 j60 j68 j70 j78 ja0 ja8 jb0 jb8 j90 j98 F target post hpc hrun hal hsp hx11 hx1 hx3 hx5 ha
      hx24 hx20 hx23 hb (fun s' k8c k5c k2c8 k2cc k20 k28 k60 k68 k70 k78 ka0 ka8 kb0 kb8 k90 k98
        hpc' hrun' hal' hsp' hx1' _ hx3' hx5' hx11' hkr =>
        hk s' k8c k5c k2c8 k2cc k20 k28 k60 k68 k70 k78 ka0 ka8 kb0 kb8 k90 k98
          hpc' hrun' hal' hsp' hx1' hx3' hx5' hx11' hkr)
  | true =>
    have hle : ew.toNat ≤ t0.toNat := by
      simp only [BitVec.ule, decide_eq_true_eq] at hb; exact hb
    rw [citer_empty _ _ _ _ hle, pts64] at hk
    unfold BMem at hk
    rw [pts64]
    unfold BMem
    refine Sched.pre_eq (Eq.symm (by sep_frame)) (eblock s sp0 bp iv c3 c5 a n
      b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 t0 ew j8c j2c8 _ target post hpc hrun hal hsp hx11 hx1 hx3 hx5 ha hb ?_)
    intro s' hpc' hrun' hal' hsp' hx1' hx11' hkv
    exact Sched.pre_eq (Eq.symm (by sep_frame)) (hk s' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpc' hrun' hal' hsp'
      hx1' (by rw [hkv.1 3#5 (by simp), hx3]) (by rw [hkv.1 5#5 (by simp), hx5]) hx11'
      (KeepRegsV.to8 (keep_sub hkv (by simp))))

end Harness.Sha2.Chain16
