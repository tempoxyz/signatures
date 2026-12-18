/-
`slh_verify_with::<Shake, 24>` (`0x232d38`): the whole function against FIPS 205
Algorithm 24 (`Spec.slhVerify`), on a valid SHAKE parameter set with `n = 24` and `ctx.length < 256`.
-/
import Harness.Shake.Vfy24Main
import Harness.Shake.Vfy24Spec
import Harness.Shake.Vfy16Ok
import Harness.Shake.VfyGen
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Shake.Vfy24

arm64_proof_prelude

open Harness.Shake.Vfy16 (Prm treeB leafB treeI leafI hdiv HeapEx heap0 heap_ent_wc wcBytes_eq_spec
  saved272 ForsTyp)

theorem frame272v24 (sp : BitVec 64) : memRegion (sp - 272#64) 272 =
    (memRegion (sp - 272#64) 8 ∗
      memRegion (sp - 272#64 + 8#64) 8 ∗
      memRegion (sp - 272#64 + 16#64) 8 ∗
      memRegion (sp - 272#64 + 24#64) 24 ∗
      memRegion (sp - 272#64 + 48#64) 8 ∗
      memRegion (sp - 272#64 + 56#64) 8 ∗
      memRegion (sp - 272#64 + 64#64) 8 ∗
      memRegion (sp - 272#64 + 72#64) 24 ∗
      memRegion (sp - 272#64 + 96#64) 8 ∗
      memRegion (sp - 272#64 + 104#64) 8 ∗
      memRegion (sp - 272#64 + 112#64) 4 ∗
      memRegion (sp - 272#64 + 116#64) 4 ∗
      memRegion (sp - 272#64 + 120#64) 4 ∗
      memRegion (sp - 272#64 + 124#64) 4 ∗
      memRegion (sp - 272#64 + 128#64) 24 ∗
      memRegion (sp - 272#64 + 152#64) 24 ∗
      memRegion (sp - 272#64 + 176#64) 8 ∗
      memRegion (sp - 272#64 + 184#64) 8 ∗
      memRegion (sp - 272#64 + 192#64) 8 ∗
      memRegion (sp - 272#64 + 200#64) 8 ∗
      memRegion (sp - 272#64 + 208#64) 8 ∗
      memRegion (sp - 272#64 + 216#64) 8 ∗
      memRegion (sp - 272#64 + 224#64) 8 ∗
      memRegion (sp - 272#64 + 232#64) 8 ∗
      memRegion (sp - 272#64 + 240#64) 8 ∗
      memRegion (sp - 272#64 + 248#64) 8 ∗
      memRegion (sp - 272#64 + 256#64) 8 ∗
      memRegion (sp - 272#64 + 264#64) 8) := by
  rw [memRegion_split (sp - 272#64) 8 264 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 8#64) 8 256 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 16#64) 8 248 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 24#64) 24 224 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 48#64) 8 216 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 56#64) 8 208 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 64#64) 8 200 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 72#64) 24 176 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 96#64) 8 168 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 104#64) 8 160 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 112#64) 4 156 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 116#64) 4 152 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 120#64) 4 148 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 124#64) 4 144 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 128#64) 24 120 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 152#64) 24 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 176#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 184#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 192#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 200#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 208#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 216#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 224#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 232#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 240#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 248#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 256#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem frame272v24post (sp : BitVec 64) : memRegion (sp - 272#64) 272 =
    (memRegion (sp - 272#64) 4 ∗
      memRegion (sp - 272#64 + 4#64) 4 ∗
      memRegion (sp - 272#64 + 8#64) 8 ∗
      memRegion (sp - 272#64 + 16#64) 8 ∗
      memRegion (sp - 272#64 + 24#64) 8 ∗
      memRegion (sp - 272#64 + 32#64) 8 ∗
      memRegion (sp - 272#64 + 40#64) 8 ∗
      memRegion (sp - 272#64 + 48#64) 24 ∗
      memRegion (sp - 272#64 + 72#64) 8 ∗
      memRegion (sp - 272#64 + 80#64) 8 ∗
      memRegion (sp - 272#64 + 88#64) 8 ∗
      memRegion (sp - 272#64 + 96#64) 8 ∗
      memRegion (sp - 272#64 + 104#64) 8 ∗
      memRegion (sp - 272#64 + 112#64) 4 ∗
      memRegion (sp - 272#64 + 116#64) 4 ∗
      memRegion (sp - 272#64 + 120#64) 4 ∗
      memRegion (sp - 272#64 + 124#64) 4 ∗
      memRegion (sp - 272#64 + 128#64) 24 ∗
      memRegion (sp - 272#64 + 152#64) 24 ∗
      memRegion (sp - 272#64 + 176#64) 8 ∗
      memRegion (sp - 272#64 + 184#64) 8 ∗
      memRegion (sp - 272#64 + 192#64) 8 ∗
      memRegion (sp - 272#64 + 200#64) 8 ∗
      memRegion (sp - 272#64 + 208#64) 8 ∗
      memRegion (sp - 272#64 + 216#64) 8 ∗
      memRegion (sp - 272#64 + 224#64) 8 ∗
      memRegion (sp - 272#64 + 232#64) 8 ∗
      memRegion (sp - 272#64 + 240#64) 8 ∗
      memRegion (sp - 272#64 + 248#64) 8 ∗
      memRegion (sp - 272#64 + 256#64) 8 ∗
      memRegion (sp - 272#64 + 264#64) 8) := by
  rw [memRegion_split (sp - 272#64) 4 268 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 4#64) 4 264 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 8#64) 8 256 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 16#64) 8 248 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 24#64) 8 240 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 32#64) 8 232 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 40#64) 8 224 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 48#64) 24 200 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 72#64) 8 192 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 80#64) 8 184 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 88#64) 8 176 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 96#64) 8 168 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 104#64) 8 160 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 112#64) 4 156 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 116#64) 4 152 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 120#64) 4 148 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 124#64) 4 144 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 128#64) 24 120 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 152#64) 24 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 176#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 184#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 192#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 200#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 208#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 216#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 224#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 232#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 240#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 248#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (sp - 272#64 + 256#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem pk24 : (0x1244642#64 + BitVec.ofNat 64 24) = 0x124465a#64 := by decide
theorem sig24 : (0x1244672#64 + BitVec.ofNat 64 24) = 0x124468a#64 := by decide

/-- `slh_verify_with::<Shake, 24>`: `x0` the parameter structure, `x1, x2` the message, `x3` the
signature's length, `x4, x5` the context; the public key at `0x1244642`, the signature at
`0x1244672`. Returns `1` exactly when FIPS 205's `slh_verify` accepts. -/
def vfy24Spec : Arm64.Spec (_root_.Spec.Params × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (p, P, msgp, ctxp, msg, ctx, sig, pk, off0) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = P ∧ s0.readReg64 (.gpr 1#5) = msgp ∧
      s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length ∧
      s0.readReg64 (.gpr 3#5) = BitVec.ofNat 64 sig.length ∧
      s0.readReg64 (.gpr 4#5) = ctxp ∧
      s0.readReg64 (.gpr 5#5) = BitVec.ofNat 64 ctx.length ∧
      p.family = .shake ∧ p.n = 24 ∧ p.Valid ∧ pk.length = 48 ∧
      ctx.length < 256 ∧ msg.length < 2 ^ 24 ∧ sig.length < 2 ^ 64 ∧
      off0 + wcBudget ctx.length msg.length + p.m + 24 * p.k + 48 + 1400 * p.d ≤ 0x1000000⌝ ∗
    Prm P 24 p.m p.h p.d p.hp p.a p.k ∗ (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗
    (0x1244642#64 ↦ₛ pk) ∗ (0x1244672#64 ↦ₛ sig) ∗
    Tables ∗ TreeTyp ∗ ForsTyp ∗ rc ∗ HeapAt off0 ∗
    stackFrameAt s0.sp 2208
  post := fun (p, P, msgp, ctxp, msg, ctx, sig, pk, off0) s0 sf =>
    ⌜sf.readReg64 (.gpr 0#5) = if _root_.Spec.slhVerify p msg sig ctx pk then 1#64 else 0#64⌝ ∗
    Prm P 24 p.m p.h p.d p.hp p.a p.k ∗ (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗
    (0x1244642#64 ↦ₛ pk) ∗ (0x1244672#64 ↦ₛ sig) ∗
    Tables ∗ TreeTyp ∗ ForsTyp ∗ rc ∗ HeapEx off0 ∗
    stackFrameAt s0.sp 2208

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
/-- Given `memcmp`, `with_context`, `h_msg::<24>`, `fors_pk_from_sig::<24>` and
`xmss_pk_from_sig::<24>`. -/
theorem vfy24_ok (hmc : MemcmpOk)
    (hwc : subroutine_ok Harness.Text.textProg 0x232464#64 withContextSpec)
    (hhm : subroutine_ok Harness.Text.textProg 0x22dc3c#64 HMsg24.hMsg24Spec)
    (hf : subroutine_ok Harness.Text.textProg 0x22e134#64 Fpk24.fpk24Spec)
    (hx : subroutine_ok Harness.Text.textProg 0x22ee88#64 Xpk24.xpk24Spec) :
    subroutine_ok Harness.Text.textProg 0x232d38#64 vfy24Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨p, P, msgp, ctxp, msg, ctx, sig, pk, off0⟩ R s0 hpc hrun hpre hal
  simp only [vfy24Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hfam, hn, hv, hpk, hctx, hmsg, hsl, hheap⟩, hm⟩ := hpre
  have hl := hv.lgw_eq
  have hd2 := hv.d_ge
  have hd22 := hv.d_le
  have hp1 := hv.hp_pos
  have hp9 := hv.hp_le
  have ha1 := hv.a_pos
  have ha14 := hv.a_le
  have hk1 := hv.k_pos
  have hk35 := hv.k_le
  have htr := hv.tree_le
  have hhe := hv.h_eq
  have hka : p.k * (p.a + 1) ≤ 35 * 15 := Nat.mul_le_mul hk35 (by omega)
  have hak : p.a * p.k ≤ 14 * 35 := Nat.mul_le_mul ha14 hk35
  have hdX : p.d * ((p.hp + 51) * 24) ≤ 22 * ((9 + 51) * 24) := Nat.mul_le_mul hd22 (by omega)
  have hhB : p.h ≤ 22 * 9 := by rw [hhe]; exact Nat.mul_le_mul hd22 hp9
  have hh2 : 2 * p.hp ≤ p.h := by rw [hhe]; exact Nat.mul_le_mul_right _ hd2
  have hKa : p.k * 2 ^ p.a ≤ 2 ^ 32 := by
    have h2 : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha14
    calc p.k * 2 ^ p.a ≤ 35 * 2 ^ 14 := Nat.mul_le_mul hk35 h2
      _ ≤ 2 ^ 32 := by decide
  have hmd : p.mdBytes = (p.a * p.k + 7) / 8 := by
    unfold Spec.Params.mdBytes; rw [Nat.mul_comm]
  have htb : p.treeBytes = (p.h - p.hp + 7) / 8 := by
    unfold Spec.Params.treeBytes; rw [hdiv p hv]
  have hlb : p.leafBytes = (p.hp + 7) / 8 := by
    unfold Spec.Params.leafBytes; rw [hdiv p hv]
  have hmeq : p.m = (p.a * p.k + 7) / 8 + (p.h - p.hp + 7) / 8 + (p.hp + 7) / 8 := by
    rw [hv.m_eq, hmd, htb, hlb]
  have hfsB : p.forsSigBytes = 24 * (p.k * (p.a + 1)) := by
    unfold Spec.Params.forsSigBytes; rw [hn, Nat.add_comm 1 p.a, Nat.mul_comm (p.k * (p.a + 1)) 24]
  have hsB := sig_eq24 p hn hv
  have hfr : stackFrameAt s0.sp 2208 =
      (stackFrameAt s0.sp 272 ∗ stackFrameAt (s0.sp - BitVec.ofNat 64 272) 1936) :=
    stackFrameAt_split s0.sp 272 1936
  rw [hfr, stackFrameAt_eq_memRegion s0.sp 272, frame272v24] at hm
  simp only [memRegion_eight, memRegion_four] at hm
  simp (config := { maxSteps := 4000000 }) only [sepExists_sepConj_left, sepExists_sepConj_right,
    satisfies_sepExists] at hm
  obtain ⟨w11, w10, w9, w8, w7, w6, w5, w4, w3, w2, w1, w0, y3, y2, y1, y0, x7, x6, x5, x4, x3,
    x2, x1, x0, hm⟩ := hm
  refine ⟨_, hm, ?_⟩
  refine sepWP_of_pre_eq ?_ (vchk s0 P 24 p.m p.h p.d p.hp p.a p.k sig.length
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 rfl (by omega) (by omega) (by omega) (by omega) hsl
    (by omega)
    ((msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗ (0x1244642#64 ↦ₛ pk) ∗ (0x1244672#64 ↦ₛ sig) ∗
      Tables ∗ TreeTyp ∗ ForsTyp ∗ rc ∗ HeapAt off0 ∗
      ((s0.sp - 272#64) ↦₆₄ x0) ∗ ((s0.sp - 272#64 + 8#64) ↦₆₄ x1) ∗
      ((s0.sp - 272#64 + 16#64) ↦₆₄ x2) ∗ memRegion (s0.sp - 272#64 + 24#64) 24 ∗
      ((s0.sp - 272#64 + 48#64) ↦₆₄ x3) ∗ ((s0.sp - 272#64 + 56#64) ↦₆₄ x4) ∗
      ((s0.sp - 272#64 + 64#64) ↦₆₄ x5) ∗ memRegion (s0.sp - 272#64 + 72#64) 24 ∗
      ((s0.sp - 272#64 + 96#64) ↦₆₄ x6) ∗ ((s0.sp - 272#64 + 104#64) ↦₆₄ x7) ∗
      ((s0.sp - 272#64 + 112#64) ↦₃₂ y0) ∗ ((s0.sp - 272#64 + 116#64) ↦₃₂ y1) ∗
      ((s0.sp - 272#64 + 120#64) ↦₃₂ y2) ∗ ((s0.sp - 272#64 + 124#64) ↦₃₂ y3) ∗
      memRegion (s0.sp - 272#64 + 128#64) 24 ∗ memRegion (s0.sp - 272#64 + 152#64) 24 ∗
      stackFrameAt (s0.sp - 272#64) 1936)
    _ _ hpc hrun hal hx0 hx3 ?_)
  · rw [show s0.sp - 272#64 + 176#64 = s0.sp - 96#64 from by bv_omega,
      show s0.sp - 272#64 + 184#64 = s0.sp - 88#64 from by bv_omega,
      show s0.sp - 272#64 + 192#64 = s0.sp - 80#64 from by bv_omega,
      show s0.sp - 272#64 + 200#64 = s0.sp - 72#64 from by bv_omega,
      show s0.sp - 272#64 + 208#64 = s0.sp - 64#64 from by bv_omega,
      show s0.sp - 272#64 + 216#64 = s0.sp - 56#64 from by bv_omega,
      show s0.sp - 272#64 + 224#64 = s0.sp - 48#64 from by bv_omega,
      show s0.sp - 272#64 + 232#64 = s0.sp - 40#64 from by bv_omega,
      show s0.sp - 272#64 + 240#64 = s0.sp - 32#64 from by bv_omega,
      show s0.sp - 272#64 + 248#64 = s0.sp - 24#64 from by bv_omega,
      show s0.sp - 272#64 + 256#64 = s0.sp - 16#64 from by bv_omega,
      show s0.sp - 272#64 + 264#64 = s0.sp - 8#64 from by bv_omega]
    ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 g19 g20 g21 g22 g23 g25 g26 g28 g0 g1 g2 g3 g4 g5 gv
  have hs0 : s0.sp = s1.sp + 272#64 := by rw [hsp1]; bv_omega
  rw [show Saved s0.sp = Saved (s1.sp + 272#64) from by rw [hs0]]
  by_cases hlen : sig.length = 24 + 24 * (p.k * (p.a + 1)) + p.d * ((p.hp + 51) * 24)
  · -- the length matches
    rw [if_pos hlen] at hpc1
    have hX' : p.d * (1224 + 24 * p.hp) = p.d * ((p.hp + 51) * 24) := by congr 1; omega
    rw [← hsp1, VfyGen.pk_split 0x1244642#64 24 pk (by omega),
      VfyGen.sig_split 0x1244672#64 24 (24 * (p.k * (p.a + 1))) sig (by omega), pk24, sig24]
    refine sepWP_of_pre_eq ?_ (vmain hmc hwc hhm hf hx s1 P msgp ctxp x6 x7 x0 x3 x4 x5
      y0 y1 y2
      (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5))
      (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5))
      (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5))
      (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))
      msg ctx (sig.take 24) (pk.take 24) ((pk.drop 24).take 24)
      ((sig.drop 24).take (24 * (p.k * (p.a + 1))))
      (sig.drop (24 + 24 * (p.k * (p.a + 1))))
      p.m p.h p.hp p.a p.k (p.k * (p.a + 1)) sig.length p.d off0
      (by simp; omega) (by simp; omega) (by simp; omega) hctx hmsg (by simp; omega) rfl (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) hsl hKa (by omega) (by omega) (by omega) (by omega)
      (by simp; omega) (by omega)
      ((P ↦₆₄ 24#64) ∗ ((P + 20#64) ↦₃₂ BitVec.ofNat 32 p.d) ∗
       ((P + 24#64) ↦₃₂ BitVec.ofNat 32 p.hp) ∗ ((P + 28#64) ↦₃₂ BitVec.ofNat 32 p.a) ∗
       ((P + 32#64) ↦₃₂ BitVec.ofNat 32 p.k) ∗
       ((s1.sp + 8#64) ↦₆₄ x1) ∗ ((s1.sp + 16#64) ↦₆₄ x2) ∗ ((s1.sp + 124#64) ↦₃₂ y3))
      _ hpc1 hrun1 hal1 g0 (by rw [g1, hx1]) (by rw [g2, hx2]) g3 (by rw [g4, hx4]) (by rw [g5, hx5])
      g19 (by rw [g20]; congr 1; omega) g21 g22 g23 g25 g26 (by rw [g28, hX']) ?_)
    · simp only [Prm, sepConj_assoc]; ac_rfl
    intro s' hpc' hrun' hsp' h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 hv' capF pOff offF off'
      hp1 hp2 hp4 o1 o2
    refine ⟨fun hmf => ?_, by rw [hsp', hsp1]; bv_omega,
      e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, hv'.trans gv⟩
    have hres : s'.readReg64 (.gpr 0#5) =
        if _root_.Spec.slhVerify p msg sig ctx pk then 1#64 else 0#64 := by
      have hctxF : ¬ ctx.length > 255 := by omega
      simp only [_root_.Spec.slhVerify, hctxF, ↓reduceIte]
      rw [h0, vfy24_eq_spec p hfam hn hv (_root_.Spec.withContext msg ctx) sig pk
        (hlen.trans hsB.symm), ← wcBytes_eq_spec msg ctx]
      have hnode : foldF24 (pk.take 24) ((sig.drop 24).take (24 * (p.k * (p.a + 1))))
          (sig.drop (24 + 24 * (p.k * (p.a + 1))))
          (digF24 (sig.take 24) (pk.take 24) ((pk.drop 24).take 24) (wcBytes msg ctx) p.m)
          p.h p.hp p.a p.k p.d =
          nodeB24 p (wcBytes msg ctx) sig pk := by
        simp only [foldF24, nodeF24, digF24, nodeB24, forsOut24, dig24, treeB, leafB, treeI, leafI,
          hmd, htb, hlb, hfsB]
      rw [hnode]
      by_cases hq : nodeB24 p (wcBytes msg ctx) sig pk = (pk.drop 24).take 24
      · simp [hq]
      · simp [hq]
    have hfl := fold_len24 (pk.take 24) (sig.drop (24 + 24 * (p.k * (p.a + 1)))) p.hp
      (1224 + 24 * p.hp) (List.range' 0 p.d)
      (nodeF24 (pk.take 24) ((sig.drop 24).take (24 * (p.k * (p.a + 1))))
        (digF24 (sig.take 24) (pk.take 24) ((pk.drop 24).take 24) (wcBytes msg ctx) p.m)
        p.h p.hp p.a p.k,
       treeI ((p.a * p.k + 7) / 8) ((p.h - p.hp + 7) / 8) (p.h - p.hp)
        (digF24 (sig.take 24) (pk.take 24) ((pk.drop 24).take 24) (wcBytes msg ctx) p.m),
       leafI ((p.a * p.k + 7) / 8) ((p.h - p.hp + 7) / 8) ((p.hp + 7) / 8) p.hp
        (digF24 (sig.take 24) (pk.take 24) ((pk.drop 24).take 24) (wcBytes msg ctx) p.m))
      (Xpk24.finishRef_length _ _ _)
    have hX := heap_ent_wc off0 pOff (2 + ctx.length + msg.length) offF p.m off'
      (wcBytes msg ctx)
      (digF24 (sig.take 24) (pk.take 24) ((pk.drop 24).take 24) (wcBytes msg ctx) p.m)
      (wcBytes_length msg ctx) (Xpk24.finishRef_length _ _ _) hp1 hp2 o1 (by omega)
    have hY := pointsToBytes_entails_memRegion_of_length (a := s1.sp + 128#64) hfl
    have hrl : ((pk.drop 24).take 24).length = 24 := by simp; omega
    have hZ := pointsToBytes_entails_memRegion_of_length (a := s1.sp + 48#64) hrl
    have hS1936 : (stackFrameAt s1.sp 1920 ∗ stackFrameAt (s1.sp - BitVec.ofNat 64 1920) 16) =
        stackFrameAt s1.sp 1936 := (stackFrameAt_split s1.sp 1920 16).symm
    simp only [Ht16.Used] at hmf
    have h2 := Satisfies.mono (sepConj_mono_left (Entails.trans (Entails.of_eq (by sep_focus))
      (sepConj_mono_left (sepConj_mono hX (sepConj_mono hY hZ))))) hmf
    clear hmf
    simp only [Ht24.Inv, At, saved272, BitVec.add_assoc, BitVec.reduceAdd] at h2
    simp only [vfy24Spec, Prm]
    rw [VfyGen.pk_split 0x1244642#64 24 pk (by omega),
      VfyGen.sig_split 0x1244672#64 24 (24 * (p.k * (p.a + 1))) sig (by omega), pk24, sig24, hfr,
      stackFrameAt_eq_memRegion s0.sp 272, frame272v24post, ← hsp1, ← hS1936]
    sep_entail
  · -- the length does not match: return `0`
    rw [if_neg hlen] at hpc1
    refine vzero s1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpc1 hrun1 hal1 ?_
    intro s' hpc' hrun' hsp' h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 hv'
    refine ⟨fun hmf => ?_, by rw [hsp', hsp1]; bv_omega,
      e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, hv'.trans gv⟩
    have hres : s'.readReg64 (.gpr 0#5) =
        if _root_.Spec.slhVerify p msg sig ctx pk then 1#64 else 0#64 := by
      have hctxF : ¬ ctx.length > 255 := by omega
      have hf' : _root_.Spec.slhVerifyInternal p (_root_.Spec.withContext msg ctx) sig pk = false := by
        unfold _root_.Spec.slhVerifyInternal
        rw [if_pos (by rw [hsB]; exact hlen)]
      simp only [_root_.Spec.slhVerify, hctxF, ↓reduceIte, hf']
      rw [h0]; rfl
    have hX := heap0 off0 (by omega)
    have h2 := Satisfies.mono (sepConj_mono_left (Entails.trans (Entails.of_eq (by sep_focus))
      (sepConj_mono_left hX))) hmf
    clear hmf
    simp only [saved272] at h2
    rw [hsp1] at h2
    simp only [vfy24Spec, Prm]
    rw [hfr, stackFrameAt_eq_memRegion s0.sp 272, frame272v24]
    sep_entail

/-- Table 2's `SLH-DSA-SHAKE-192s` is a valid parameter set. -/
theorem shake_192s_valid : _root_.Spec.shake_192s.Valid := by
  constructor <;> decide

/-- Table 2's `SLH-DSA-SHAKE-192f` is a valid parameter set. -/
theorem shake_192f_valid : _root_.Spec.shake_192f.Valid := by
  constructor <;> decide

#print axioms vfy24_ok
#print axioms shake_192s_valid
#print axioms shake_192f_valid

end Harness.Shake.Vfy24
