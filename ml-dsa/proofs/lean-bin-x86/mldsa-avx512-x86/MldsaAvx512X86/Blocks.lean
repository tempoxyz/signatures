/-
Reusable compositional AVX-512 EVEX block lemmas and pure algebraic short-pair
scalar-equivalence proofs shared by `MldsaAvx512X86.NttFwd` and `MldsaAvx512X86.NttInv`.
-/
import MldsaAvx512X86.Code
import MldsaAvx512X86.Spec
import MldsaAvx512X86.Lanes
import MldsaAvx512X86.CtTrace
import MldsaAvx512X86.EvexStep
import MldsaAvx512X86.Rodata
import Janus.Amd64.Run
import Janus.Arm64.MemoryLemmas

namespace MldsaAvx512X86
open Janus.Amd64
open Janus.Arm64 (elem ofElems)
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1024

/-! ## Effective-address helpers -/

theorem eaNat_rip (s : State) (nextPc disp target : Nat)
    (hsum : (nextPc % 2 ^ 64 + disp % 2 ^ 64) % 2 ^ 64 = target) :
    eaNat s (BitVec.ofNat 64 nextPc)
      { base := none, index := none, scale := 0, disp := disp, rip := true, fs := false } = target := by
  simp only [eaNat, ea, eaOff, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat,
    show (0 : BitVec 64).toNat = 0 from rfl]
  simpa only [Nat.add_zero, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), Nat.add_mod] using hsum

theorem eaNat_reg_disp' (s : State) (next : W64) (r P disp : Nat)
    (hr : s.regs r = BitVec.ofNat 64 P) (hsum : P + disp < 2 ^ 64) :
    eaNat s next { base := some r, index := none, scale := 0, disp := disp, rip := false, fs := false } = P + disp := by
  simp only [eaNat, ea, eaOff, hr, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat,
    show (0 : BitVec 64).toNat = 0 from rfl]
  omega

theorem eaNat_reg_idx_scale_disp (s : State) (next : W64) (rb ri P I sc disp : Nat)
    (hrb : s.regs rb = BitVec.ofNat 64 P)
    (hri : s.regs ri = BitVec.ofNat 64 I)
    (hsc : sc < 4)
    (hsum : P + I * 2 ^ sc + disp < 2 ^ 64) :
    eaNat s next { base := some rb, index := some ri, scale := sc, disp := disp, rip := false, fs := false } =
      P + I * 2 ^ sc + disp := by
  have hsh : (BitVec.ofNat 64 I <<< sc).toNat = I * 2 ^ sc := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have hI : I < 2 ^ 64 := by
      have : 1 ≤ 2 ^ sc := Nat.two_pow_pos sc
      have : I ≤ I * 2 ^ sc := Nat.le_mul_of_pos_right I (by omega)
      omega
    rw [Nat.mod_eq_of_lt hI, Nat.mod_eq_of_lt (by omega)]
  simp only [eaNat, ea, eaOff, hrb, hri, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add,
    BitVec.toNat_ofNat, hsh]
  have hP : P < 2 ^ 64 := by omega
  have hd : disp < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hP, Nat.mod_eq_of_lt hd]
  omega

theorem eaNat_reg_idx_sub (s : State) (next : W64) (rb ri P I d : Nat)
    (hrb : s.regs rb = BitVec.ofNat 64 P)
    (hri : s.regs ri = BitVec.ofNat 64 I)
    (hd : d ≤ P + I) (hsum : P + I < 2 ^ 64) :
    eaNat s next { base := some rb, index := some ri, scale := 0, disp := 2 ^ 64 - d, rip := false, fs := false } =
      P + I - d := by
  have hsh : (BitVec.ofNat 64 I <<< (0 : Nat)).toNat = I := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_zero]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [eaNat, ea, eaOff, hrb, hri, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add,
    BitVec.toNat_ofNat, hsh]
  have hP : P < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hP]
  by_cases hd0 : d = 0
  · subst hd0; simp; omega
  · have hsub_lt : 2 ^ 64 - d < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hsub_lt]
    omega

theorem zmmHi32Mask_of_rodata {m : Memory} (hro : RodataLoaded m) :
    ExecEVEX.repl 64 512 (m.readLE (roBase + 880) 8 % 2 ^ 64) % 2 ^ 512 =
      ExecEVEX.repl 64 512 0xFFFFFFFF00000000 := by
  have hlt8 : m.readLE (roBase + 880) 8 < 2 ^ 64 := by rw [← pow256_8']; exact readLE_lt _ _ _
  rw [Nat.mod_eq_of_lt hlt8, hro.readLE8 (by decide), ro_hi32mask]
  have hlt512 : ExecEVEX.repl 64 512 0xFFFFFFFF00000000 < 2 ^ 512 := by
    dsimp only [ExecEVEX.repl]
    simpa [show 64 * 8 = 512 by decide] using ofElems_lt' 64 8 (fun _ => 0xFFFFFFFF00000000)
  exact Nat.mod_eq_of_lt hlt512

/-! ## 256-coefficient array memory predicate -/

/-- Memory at `[base, base + 1024)` holds the 256 `BitVec 32` coefficients of `f`. -/
def MemArray32 (m : Memory) (base : Nat) (f : Nat → BitVec 32) : Prop :=
  ∀ c < 16, MemChunk32 m base c (fun j => f (16 * c + j))

theorem MemArray32.of_coeffs {m : Memory} {base : Nat} {f : Nat → BitVec 32}
    (h : ∀ i < 256, m.readLE (base + 4 * i) 4 = (f i).toNat) :
    MemArray32 m base f := by
  intro c hc j hj
  rw [show base + 64 * c + 4 * j = base + 4 * (16 * c + j) by omega]
  exact h (16 * c + j) (by omega)

theorem MemArray32.to_coeffs {m : Memory} {base : Nat} {f : Nat → BitVec 32}
    (h : MemArray32 m base f) :
    ∀ i < 256, BitVec.ofNat 32 (m.readLE (base + 4 * i) 4) = f i := by
  intro i hi
  have hc := h (i / 16) (by omega) (i % 16) (by omega)
  dsimp only at hc
  rw [show base + 64 * (i / 16) + 4 * (i % 16) = base + 4 * i by omega,
      show 16 * (i / 16) + i % 16 = i by omega] at hc
  rw [hc, bv32_ofNat_toNat']

theorem MemArray32.of_write_disjoint {m : Memory} {base addr n v : Nat} {f : Nat → BitVec 32}
    (h : MemArray32 m base f) (hdisj : addr + n ≤ base ∨ base + 1024 ≤ addr) :
    MemArray32 (m.writeLE addr n v) base f := by
  intro c hc j hj
  rw [readLE_writeLE_of_disjoint _ _ (by omega)]
  exact h c hc j hj

/-! ## Pure 32-bit lane operations & lemmas -/

def shoupQhat (b zbar : BitVec 32) : BitVec 32 :=
  ((BitVec.signExtend 64 b * BitVec.signExtend 64 zbar) >>> 32).truncate 32

theorem shoupMul_eq_qhat (b z zbar : BitVec 32) :
    shoupMul b z zbar = b * z + shoupQhat b zbar * negQ32 := rfl

theorem shoupMul_eq_qhat_comm (b z zbar : BitVec 32) :
    shoupMul b z zbar = shoupQhat b zbar * negQ32 + b * z := by
  rw [shoupMul_eq_qhat, BitVec.add_comm]

theorem muldq_comm_sext (a b : BitVec 32) :
    BitVec.signExtend 64 a * BitVec.signExtend 64 b =
      BitVec.signExtend 64 b * BitVec.signExtend 64 a :=
  BitVec.mul_comm _ _

theorem lane64_muldq_comm (old x y : Nat) (f g : Nat → BitVec 32)
    (hx : ∀ k < 8, elem x 32 (2 * k) = (f k).toNat)
    (hy : ∀ k < 8, elem y 32 (2 * k) = (g k).toNat) :
    ∀ k < 8, elem (ExecEVEX.evalOp (.pint (.muldq true)) 64 512 old x y % 2 ^ 512) 64 k =
      (BitVec.signExtend 64 (g k) * BitVec.signExtend 64 (f k)).toNat := by
  intro k hk
  rw [lane64_muldq old x y f g hx hy k hk, muldq_comm_sext]

theorem lane32_ternlog248_shoupQhat (ev od : Nat) (fb fzb : Nat → BitVec 32)
    (hev_lt : ev < 2 ^ 512) (hod_lt : od < 2 ^ 512)
    (hev : ∀ k < 8, elem ev 64 k = ((BitVec.signExtend 64 (fb (2 * k)) * BitVec.signExtend 64 (fzb (2 * k))) >>> 32).toNat)
    (hod : ∀ k < 8, elem od 64 k = (BitVec.signExtend 64 (fb (2 * k + 1)) * BitVec.signExtend 64 (fzb (2 * k + 1))).toNat) :
    ∀ j < 16, elem (ExecEVEX.evalOp (.ternlog 248) 32 512 ev od (ExecEVEX.repl 64 512 0xFFFFFFFF00000000) % 2 ^ 512) 32 j =
      (shoupQhat (fb j) (fzb j)).toNat := by
  intro j hj
  have h := lane32_ternlog248_pack ev od
    (fun k => BitVec.signExtend 64 (fb (2 * k)) * BitVec.signExtend 64 (fzb (2 * k)))
    (fun k => BitVec.signExtend 64 (fb (2 * k + 1)) * BitVec.signExtend 64 (fzb (2 * k + 1)))
    hev_lt hod_lt hev hod j hj
  change elem (ExecEVEX.evalOp (.ternlog 248) 64 512 ev od (ExecEVEX.repl 64 512 0xFFFFFFFF00000000) % 2 ^ 512) 32 j = _
  rw [h]
  rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with hp | hp
  · simp only [hp, ↓reduceIte, show 2 * (j / 2) = j by omega, shoupQhat]
  · simp only [hp, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, show 2 * (j / 2) + 1 = j by omega, shoupQhat]

-- 32-bit lane shuffle / permute functional specs (matching Lanes.lean)
def shuf128_32F (imm : Nat) (a b : Nat → BitVec 32) (j : Nat) : BitVec 32 :=
  let blk := j / 4
  let sel := (imm / 2 ^ (2 * blk)) % 4
  if blk < 2 then a (4 * sel + j % 4) else b (4 * sel + j % 4)

def unpckl64_32F (a b : Nat → BitVec 32) (j : Nat) : BitVec 32 :=
  let q := j / 2
  if q % 2 = 0 then a (4 * (q / 2) + j % 2) else b (4 * (q / 2) + j % 2)

def unpckh64_32F (a b : Nat → BitVec 32) (j : Nat) : BitVec 32 :=
  let q := j / 2
  if q % 2 = 0 then a (4 * (q / 2) + 2 + j % 2) else b (4 * (q / 2) + 2 + j % 2)

def insert256_1_32F (a b : Nat → BitVec 32) (j : Nat) : BitVec 32 :=
  if j < 8 then a j else b (j - 8)

def shufps_32F (imm : Nat) (a b : Nat → BitVec 32) (j : Nat) : BitVec 32 :=
  let lane := j / 4
  let k := j % 4
  let sel := (imm / 4 ^ k) % 4
  if k < 2 then a (4 * lane + sel) else b (4 * lane + sel)

def permt2d_32F (idx a b : Nat → BitVec 32) (j : Nat) : BitVec 32 :=
  let sel := (idx j).toNat % 32
  if sel < 16 then a sel else b (sel - 16)

def permt2q_32F (idx : Nat → BitVec 64) (a b : Nat → BitVec 32) (j : Nat) : BitVec 32 :=
  let sel := (idx (j / 2)).toNat % 16
  if sel < 8 then a (2 * sel + j % 2) else b (2 * (sel - 8) + j % 2)

theorem lane32_shuf128 (imm e old x y : Nat) (f g : Nat → BitVec 32)
    (hx : ∀ j < 16, elem x 32 j = (f j).toNat)
    (hy : ∀ j < 16, elem y 32 j = (g j).toNat) :
    ∀ j < 16, elem (ExecEVEX.evalOp (.shuf128 imm) e 512 old x y % 2 ^ 512) 32 j =
      (shuf128_32F imm f g j).toNat := by
  intro j hj
  rw [elem32_mod512 _ hj, elem32_shuf128 imm e old x y hj]
  unfold shuf128_32F
  dsimp only
  split
  · exact hx _ (by omega)
  · exact hy _ (by omega)

theorem lane32_unpckl64 (old x y : Nat) (f g : Nat → BitVec 32)
    (hx : ∀ j < 16, elem x 32 j = (f j).toNat)
    (hy : ∀ j < 16, elem y 32 j = (g j).toNat) :
    ∀ j < 16, elem (ExecEVEX.evalOp (.pint (.unpckl 64)) 64 512 old x y % 2 ^ 512) 32 j =
      (unpckl64_32F f g j).toNat := by
  intro j hj
  rw [elem32_mod512 _ hj, elem32_unpckl64 old x y hj]
  unfold unpckl64_32F
  dsimp only
  split
  · exact hx _ (by omega)
  · exact hy _ (by omega)

theorem lane32_unpckh64 (old x y : Nat) (f g : Nat → BitVec 32)
    (hx : ∀ j < 16, elem x 32 j = (f j).toNat)
    (hy : ∀ j < 16, elem y 32 j = (g j).toNat) :
    ∀ j < 16, elem (ExecEVEX.evalOp (.pint (.unpckh 64)) 64 512 old x y % 2 ^ 512) 32 j =
      (unpckh64_32F f g j).toNat := by
  intro j hj
  rw [elem32_mod512 _ hj, elem32_unpckh64 old x y hj]
  unfold unpckh64_32F
  dsimp only
  split
  · exact hx _ (by omega)
  · exact hy _ (by omega)

theorem lane32_insert256_1 (x y : Nat) (f g : Nat → BitVec 32)
    (hx : ∀ j < 16, elem x 32 j = (f j).toNat)
    (hy : ∀ j < 16, elem y 32 j = (g j).toNat) :
    ∀ j < 16, elem (ofElems 256 2 (fun i => if i = 1 then y % 2 ^ 256 else elem x 256 i) % 2 ^ 512) 32 j =
      (insert256_1_32F f g j).toNat := by
  intro j hj
  rw [elem32_mod512 _ hj, elem32_insert256_1 x y hj]
  unfold insert256_1_32F
  split
  · exact hx _ (by omega)
  · exact hy _ (by omega)

theorem lane32_shufps (imm old x y : Nat) (f g : Nat → BitVec 32)
    (hx : ∀ j < 16, elem x 32 j = (f j).toNat)
    (hy : ∀ j < 16, elem y 32 j = (g j).toNat) :
    ∀ j < 16, elem (ExecEVEX.evalOp (.shufps imm) 32 512 old x y % 2 ^ 512) 32 j =
      (shufps_32F imm f g j).toNat := by
  intro j hj
  rw [elem32_mod512 _ hj, elem32_shufps imm old x y hj]
  unfold shufps_32F
  dsimp only
  split
  · exact hx _ (by omega)
  · exact hy _ (by omega)

theorem lane32_permt2d (d idx y : Nat) (fd fidx fy : Nat → BitVec 32)
    (hd : ∀ j < 16, elem d 32 j = (fd j).toNat)
    (hidx : ∀ j < 16, elem idx 32 j = (fidx j).toNat)
    (hy : ∀ j < 16, elem y 32 j = (fy j).toNat) :
    ∀ j < 16, elem (ExecEVEX.evalOp .permt2 32 512 d idx y % 2 ^ 512) 32 j =
      (permt2d_32F fidx fd fy j).toNat := by
  intro j hj
  rw [elem32_mod512 _ hj, elem32_permt2d d idx y hj, hidx j hj]
  unfold permt2d_32F
  dsimp only
  split
  · exact hd _ (by omega)
  · exact hy _ (by omega)

theorem lane32_permt2q (d idx y : Nat) (fd fy : Nat → BitVec 32) (fidx : Nat → BitVec 64)
    (hd : ∀ j < 16, elem d 32 j = (fd j).toNat)
    (hidx : ∀ k < 8, elem idx 64 k = (fidx k).toNat)
    (hy : ∀ j < 16, elem y 32 j = (fy j).toNat) :
    ∀ j < 16, elem (ExecEVEX.evalOp .permt2 64 512 d idx y % 2 ^ 512) 32 j =
      (permt2q_32F fidx fd fy j).toNat := by
  intro j hj
  rw [elem32_mod512 _ hj, elem32_permt2q d idx y hj, hidx (j / 2) (by omega)]
  unfold permt2q_32F
  dsimp only
  split
  · exact hd _ (by omega)
  · exact hy _ (by omega)

/-! ## Pure algebraic 32-coefficient short-pair equivalence proofs -/

theorem scalarFwdLayer_lo {len : Nat} {z zb f : Nat → BitVec 32} {i : Nat}
    (h : i % (2 * len) < len) :
    scalarFwdLayer len z zb f i =
      f i + shoupMul (f (i + len)) (z (i / (2 * len))) (zb (i / (2 * len))) := by
  unfold scalarFwdLayer; simp [h]

theorem scalarFwdLayer_hi {len : Nat} {z zb f : Nat → BitVec 32} {i : Nat}
    (h : ¬(i % (2 * len) < len)) :
    scalarFwdLayer len z zb f i =
      f (i - len) - shoupMul (f i) (z (i / (2 * len))) (zb (i / (2 * len))) := by
  unfold scalarFwdLayer; simp [h]

theorem scalarInvLayer_lo {len : Nat} {z zb f : Nat → BitVec 32} {i : Nat}
    (h : i % (2 * len) < len) :
    scalarInvLayer len z zb f i = f i + f (i + len) := by
  unfold scalarInvLayer; simp [h]

theorem scalarInvLayer_hi {len : Nat} {z zb f : Nat → BitVec 32} {i : Nat}
    (h : ¬(i % (2 * len) < len)) :
    scalarInvLayer len z zb f i =
      shoupMul (f (i - len) - f i) (z (i / (2 * len))) (zb (i / (2 * len))) := by
  unfold scalarInvLayer; simp [h]

-- Per-stage index maps for forward & inverse short pairs
private def p4Lo (j : Nat) : Nat := if j < 8 then j else j + 8
private def p4Hi (j : Nat) : Nat := if j < 8 then j + 8 else j + 16
private def p5Lo (j : Nat) : Nat :=
  match j / 4 with | 0 => j % 4 | 1 => 16 + j % 4 | 2 => 8 + j % 4 | _ => 24 + j % 4
private def p5Hi (j : Nat) : Nat := p5Lo j + 4
private def p6Lo (j : Nat) : Nat :=
  match j / 2 with
  | 0 => j % 2 | 1 => 4 + j % 2 | 2 => 16 + j % 2 | 3 => 20 + j % 2
  | 4 => 8 + j % 2 | 5 => 12 + j % 2 | 6 => 24 + j % 2 | _ => 28 + j % 2
private def p6Hi (j : Nat) : Nat := p6Lo j + 2
private def p7Lo (j : Nat) : Nat := 2 * fwdZ7Blk j
private def p7Hi (j : Nat) : Nat := 2 * fwdZ7Blk j + 1

private theorem fwd_stage4 (z zb f : Nat → BitVec 32) :
    let a := insert256_1_32F (fun j => f j) (fun j => f (16 + j))
    let b := shuf128_32F 238 (fun j => f j) (fun j => f (16 + j))
    ∀ j < 16,
      a j + shoupMul (b j) (z (fwdZ4Blk j)) (zb (fwdZ4Blk j)) = scalarFwdLayer 8 z zb f (p4Lo j) ∧
      a j - shoupMul (b j) (z (fwdZ4Blk j)) (zb (fwdZ4Blk j)) = scalarFwdLayer 8 z zb f (p4Hi j) := by
  intro a b j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
               j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact ⟨by rw [scalarFwdLayer_lo (by decide)]; simp only [a, b, insert256_1_32F, shuf128_32F, fwdZ4Blk, p4Lo]; rfl,
         by rw [scalarFwdLayer_hi (by decide)]; simp only [a, b, insert256_1_32F, shuf128_32F, fwdZ4Blk, p4Hi]; rfl⟩

private theorem fwd_stage5 (z zb g4 : Nat → BitVec 32) :
    let a := shuf128_32F 136 (fun j => g4 (p4Lo j)) (fun j => g4 (p4Hi j))
    let b := shuf128_32F 221 (fun j => g4 (p4Lo j)) (fun j => g4 (p4Hi j))
    ∀ j < 16,
      a j + shoupMul (b j) (z (fwdZ5Blk j)) (zb (fwdZ5Blk j)) = scalarFwdLayer 4 z zb g4 (p5Lo j) ∧
      a j - shoupMul (b j) (z (fwdZ5Blk j)) (zb (fwdZ5Blk j)) = scalarFwdLayer 4 z zb g4 (p5Hi j) := by
  intro a b j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
               j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact ⟨by rw [scalarFwdLayer_lo (by decide)]; simp only [a, b, shuf128_32F, fwdZ5Blk, p4Lo, p4Hi, p5Lo]; rfl,
         by rw [scalarFwdLayer_hi (by decide)]; simp only [a, b, shuf128_32F, fwdZ5Blk, p4Lo, p4Hi, p5Hi, p5Lo]; rfl⟩

private theorem fwd_stage6 (z zb g5 : Nat → BitVec 32) :
    let a := unpckl64_32F (fun j => g5 (p5Lo j)) (fun j => g5 (p5Hi j))
    let b := unpckh64_32F (fun j => g5 (p5Lo j)) (fun j => g5 (p5Hi j))
    ∀ j < 16,
      a j + shoupMul (b j) (z (fwdZ6Blk j)) (zb (fwdZ6Blk j)) = scalarFwdLayer 2 z zb g5 (p6Lo j) ∧
      a j - shoupMul (b j) (z (fwdZ6Blk j)) (zb (fwdZ6Blk j)) = scalarFwdLayer 2 z zb g5 (p6Hi j) := by
  intro a b j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
               j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact ⟨by rw [scalarFwdLayer_lo (by decide)]; simp only [a, b, unpckl64_32F, unpckh64_32F, fwdZ6Blk, p5Lo, p5Hi, p6Lo]; rfl,
         by rw [scalarFwdLayer_hi (by decide)]; simp only [a, b, unpckl64_32F, unpckh64_32F, fwdZ6Blk, p5Lo, p5Hi, p6Hi, p6Lo]; rfl⟩

private theorem fwd_stage7 (z zb g6 : Nat → BitVec 32) :
    let a := shufps_32F 136 (fun j => g6 (p6Lo j)) (fun j => g6 (p6Hi j))
    let b := shufps_32F 221 (fun j => g6 (p6Lo j)) (fun j => g6 (p6Hi j))
    ∀ j < 16,
      a j + shoupMul (b j) (z (fwdZ7Blk j)) (zb (fwdZ7Blk j)) = scalarFwdLayer 1 z zb g6 (p7Lo j) ∧
      a j - shoupMul (b j) (z (fwdZ7Blk j)) (zb (fwdZ7Blk j)) = scalarFwdLayer 1 z zb g6 (p7Hi j) := by
  intro a b j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
               j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact ⟨by rw [scalarFwdLayer_lo (by decide)]; simp only [a, b, shufps_32F, fwdZ7Blk, p6Lo, p6Hi, p7Lo]; rfl,
         by rw [scalarFwdLayer_hi (by decide)]; simp only [a, b, shufps_32F, fwdZ7Blk, p6Lo, p6Hi, p7Hi]; rfl⟩

private theorem fwd_unshuffle (g7 : Nat → BitVec 32) :
    (∀ j < 16, permt2d_32F fwdPermt2dLo (fun j => g7 (p7Lo j)) (fun j => g7 (p7Hi j)) j = g7 j) ∧
    (∀ j < 16, permt2d_32F fwdPermt2dHi (fun j => g7 (p7Lo j)) (fun j => g7 (p7Hi j)) j = g7 (16 + j)) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
               j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rfl

private theorem shuf128_32F_congr {imm : Nat} {a1 a2 b1 b2 : Nat → BitVec 32}
    (ha : ∀ j < 16, a1 j = a2 j) (hb : ∀ j < 16, b1 j = b2 j) {j : Nat} (hj : j < 16) :
    shuf128_32F imm a1 b1 j = shuf128_32F imm a2 b2 j := by
  unfold shuf128_32F; dsimp only; split
  · exact ha _ (by omega)
  · exact hb _ (by omega)

private theorem unpckl64_32F_congr {a1 a2 b1 b2 : Nat → BitVec 32}
    (ha : ∀ j < 16, a1 j = a2 j) (hb : ∀ j < 16, b1 j = b2 j) {j : Nat} (hj : j < 16) :
    unpckl64_32F a1 b1 j = unpckl64_32F a2 b2 j := by
  unfold unpckl64_32F; dsimp only; split
  · exact ha _ (by omega)
  · exact hb _ (by omega)

private theorem unpckh64_32F_congr {a1 a2 b1 b2 : Nat → BitVec 32}
    (ha : ∀ j < 16, a1 j = a2 j) (hb : ∀ j < 16, b1 j = b2 j) {j : Nat} (hj : j < 16) :
    unpckh64_32F a1 b1 j = unpckh64_32F a2 b2 j := by
  unfold unpckh64_32F; dsimp only; split
  · exact ha _ (by omega)
  · exact hb _ (by omega)

private theorem shufps_32F_congr {imm : Nat} {a1 a2 b1 b2 : Nat → BitVec 32}
    (ha : ∀ j < 16, a1 j = a2 j) (hb : ∀ j < 16, b1 j = b2 j) {j : Nat} (hj : j < 16) :
    shufps_32F imm a1 b1 j = shufps_32F imm a2 b2 j := by
  unfold shufps_32F; dsimp only; split
  · exact ha _ (by omega)
  · exact hb _ (by omega)

private theorem permt2d_32F_congr {idx a1 a2 b1 b2 : Nat → BitVec 32}
    (ha : ∀ j < 16, a1 j = a2 j) (hb : ∀ j < 16, b1 j = b2 j) {j : Nat} (hj : j < 16) :
    permt2d_32F idx a1 b1 j = permt2d_32F idx a2 b2 j := by
  unfold permt2d_32F; dsimp only; split
  · exact ha _ (by omega)
  · exact hb _ (by omega)

private theorem permt2q_32F_congr {idx : Nat → BitVec 64} {a1 a2 b1 b2 : Nat → BitVec 32}
    (ha : ∀ j < 16, a1 j = a2 j) (hb : ∀ j < 16, b1 j = b2 j) {j : Nat} (hj : j < 16) :
    permt2q_32F idx a1 b1 j = permt2q_32F idx a2 b2 j := by
  unfold permt2q_32F; dsimp only; split
  · exact ha _ (by omega)
  · exact hb _ (by omega)

/-- Forward short pair (layers 4, 5, 6, 7 + `vpermt2d` unshuffle) on two 16-lane vectors
    equals `scalarFwdShort32` on the 32-coefficient array. -/
theorem fwdShortPair_eq_scalar
    (z4 z4b z5 z5b z6 z6b z7 z7b : Nat → BitVec 32)
    (f : Nat → BitVec 32) :
    let lo : Nat → BitVec 32 := fun j => f j
    let hi : Nat → BitVec 32 := fun j => f (16 + j)
    let a4 := insert256_1_32F lo hi
    let b4 := shuf128_32F 238 lo hi
    let t4 : Nat → BitVec 32 := fun j => shoupMul (b4 j) (z4 (fwdZ4Blk j)) (z4b (fwdZ4Blk j))
    let lo4 : Nat → BitVec 32 := fun j => a4 j + t4 j
    let hi4 : Nat → BitVec 32 := fun j => a4 j - t4 j
    let a5 := shuf128_32F 136 lo4 hi4
    let b5 := shuf128_32F 221 lo4 hi4
    let t5 : Nat → BitVec 32 := fun j => shoupMul (b5 j) (z5 (fwdZ5Blk j)) (z5b (fwdZ5Blk j))
    let lo5 : Nat → BitVec 32 := fun j => a5 j + t5 j
    let hi5 : Nat → BitVec 32 := fun j => a5 j - t5 j
    let a6 := unpckl64_32F lo5 hi5
    let b6 := unpckh64_32F lo5 hi5
    let t6 : Nat → BitVec 32 := fun j => shoupMul (b6 j) (z6 (fwdZ6Blk j)) (z6b (fwdZ6Blk j))
    let lo6 : Nat → BitVec 32 := fun j => a6 j + t6 j
    let hi6 : Nat → BitVec 32 := fun j => a6 j - t6 j
    let a7 := shufps_32F 136 lo6 hi6
    let b7 := shufps_32F 221 lo6 hi6
    let t7 : Nat → BitVec 32 := fun j => shoupMul (b7 j) (z7 (fwdZ7Blk j)) (z7b (fwdZ7Blk j))
    let lo7 : Nat → BitVec 32 := fun j => a7 j + t7 j
    let hi7 : Nat → BitVec 32 := fun j => a7 j - t7 j
    let outLo := permt2d_32F fwdPermt2dLo lo7 hi7
    let outHi := permt2d_32F fwdPermt2dHi lo7 hi7
    let g := scalarFwdLayer 1 z7 z7b (scalarFwdLayer 2 z6 z6b (scalarFwdLayer 4 z5 z5b (scalarFwdLayer 8 z4 z4b f)))
    (∀ j < 16, outLo j = g j) ∧ (∀ j < 16, outHi j = g (16 + j)) := by
  intro lo hi a4 b4 t4 lo4 hi4 a5 b5 t5 lo5 hi5 a6 b6 t6 lo6 hi6 a7 b7 t7 lo7 hi7 outLo outHi g
  have h4 := fwd_stage4 z4 z4b f
  have h5 : ∀ j < 16, lo5 j = scalarFwdLayer 4 z5 z5b (scalarFwdLayer 8 z4 z4b f) (p5Lo j) ∧
                       hi5 j = scalarFwdLayer 4 z5 z5b (scalarFwdLayer 8 z4 z4b f) (p5Hi j) := by
    intro j hj
    have ha := shuf128_32F_congr (imm := 136) (fun i hi => (h4 i hi).1) (fun i hi => (h4 i hi).2) hj
    have hb := shuf128_32F_congr (imm := 221) (fun i hi => (h4 i hi).1) (fun i hi => (h4 i hi).2) hj
    dsimp only [lo5, hi5, t5, a5, b5]
    rw [ha, hb]; exact fwd_stage5 z5 z5b (scalarFwdLayer 8 z4 z4b f) j hj
  have h6 : ∀ j < 16, lo6 j = scalarFwdLayer 2 z6 z6b (scalarFwdLayer 4 z5 z5b (scalarFwdLayer 8 z4 z4b f)) (p6Lo j) ∧
                       hi6 j = scalarFwdLayer 2 z6 z6b (scalarFwdLayer 4 z5 z5b (scalarFwdLayer 8 z4 z4b f)) (p6Hi j) := by
    intro j hj
    have ha := unpckl64_32F_congr (fun i hi => (h5 i hi).1) (fun i hi => (h5 i hi).2) hj
    have hb := unpckh64_32F_congr (fun i hi => (h5 i hi).1) (fun i hi => (h5 i hi).2) hj
    dsimp only [lo6, hi6, t6, a6, b6]
    rw [ha, hb]; exact fwd_stage6 z6 z6b _ j hj
  have h7 : ∀ j < 16, lo7 j = g (p7Lo j) ∧ hi7 j = g (p7Hi j) := by
    intro j hj
    have ha := shufps_32F_congr (imm := 136) (fun i hi => (h6 i hi).1) (fun i hi => (h6 i hi).2) hj
    have hb := shufps_32F_congr (imm := 221) (fun i hi => (h6 i hi).1) (fun i hi => (h6 i hi).2) hj
    dsimp only [lo7, hi7, t7, a7, b7]
    rw [ha, hb]; exact fwd_stage7 z7 z7b _ j hj
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · dsimp only [outLo]; rw [permt2d_32F_congr (fun i hi => (h7 i hi).1) (fun i hi => (h7 i hi).2) hj]
    exact (fwd_unshuffle g).1 j hj
  · dsimp only [outHi]; rw [permt2d_32F_congr (fun i hi => (h7 i hi).1) (fun i hi => (h7 i hi).2) hj]
    exact (fwd_unshuffle g).2 j hj

private def q7Lo (j : Nat) : Nat := 2 * invZ7Blk j
private def q7Hi (j : Nat) : Nat := 2 * invZ7Blk j + 1
private def q6Lo (j : Nat) : Nat := 4 * invZ6Blk j + j % 2
private def q6Hi (j : Nat) : Nat := 4 * invZ6Blk j + 2 + j % 2
private def q5Lo (j : Nat) : Nat := 8 * invZ5Blk j + j % 4
private def q5Hi (j : Nat) : Nat := 8 * invZ5Blk j + 4 + j % 4
private def q4Lo (j : Nat) : Nat :=
  match j / 4 with | 0 => j % 4 | 1 => 16 + j % 4 | 2 => 4 + j % 4 | _ => 20 + j % 4
private def q4Hi (j : Nat) : Nat := q4Lo j + 8

private theorem inv_stage7 (z zb f : Nat → BitVec 32) :
    let a := shufps_32F 136 (fun j => f j) (fun j => f (16 + j))
    let b := shufps_32F 221 (fun j => f j) (fun j => f (16 + j))
    ∀ j < 16,
      a j + b j = scalarInvLayer 1 z zb f (q7Lo j) ∧
      shoupMul (a j - b j) (z (invZ7Blk j)) (zb (invZ7Blk j)) = scalarInvLayer 1 z zb f (q7Hi j) := by
  intro a b j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
               j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact ⟨by rw [scalarInvLayer_lo (by decide)]; simp only [a, b, shufps_32F, invZ7Blk, q7Lo]; rfl,
         by rw [scalarInvLayer_hi (by decide)]; simp only [a, b, shufps_32F, invZ7Blk, q7Hi]; rfl⟩

private theorem inv_stage6 (z zb h7 : Nat → BitVec 32) :
    let a := permt2d_32F invPermt2dLo (fun j => h7 (q7Lo j)) (fun j => h7 (q7Hi j))
    let b := permt2d_32F invPermt2dHi (fun j => h7 (q7Lo j)) (fun j => h7 (q7Hi j))
    ∀ j < 16,
      a j + b j = scalarInvLayer 2 z zb h7 (q6Lo j) ∧
      shoupMul (a j - b j) (z (invZ6Blk j)) (zb (invZ6Blk j)) = scalarInvLayer 2 z zb h7 (q6Hi j) := by
  intro a b j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
               j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact ⟨by rw [scalarInvLayer_lo (by decide)]; simp only [a, b, permt2d_32F, invPermt2dLo, invPermt2dHi, invZ6Blk, invZ7Blk, q7Lo, q7Hi, q6Lo]; rfl,
         by rw [scalarInvLayer_hi (by decide)]; simp only [a, b, permt2d_32F, invPermt2dLo, invPermt2dHi, invZ6Blk, invZ7Blk, q7Lo, q7Hi, q6Hi]; rfl⟩

private theorem inv_stage5 (z zb h6 : Nat → BitVec 32) :
    let a := permt2q_32F invPermt2qLo (fun j => h6 (q6Lo j)) (fun j => h6 (q6Hi j))
    let b := permt2q_32F invPermt2qHi (fun j => h6 (q6Lo j)) (fun j => h6 (q6Hi j))
    ∀ j < 16,
      a j + b j = scalarInvLayer 4 z zb h6 (q5Lo j) ∧
      shoupMul (a j - b j) (z (invZ5Blk j)) (zb (invZ5Blk j)) = scalarInvLayer 4 z zb h6 (q5Hi j) := by
  intro a b j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
               j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact ⟨by rw [scalarInvLayer_lo (by decide)]; simp only [a, b, permt2q_32F, invPermt2qLo, invPermt2qHi, invZ5Blk, invZ6Blk, q6Lo, q6Hi, q5Lo]; rfl,
         by rw [scalarInvLayer_hi (by decide)]; simp only [a, b, permt2q_32F, invPermt2qLo, invPermt2qHi, invZ5Blk, invZ6Blk, q6Lo, q6Hi, q5Hi]; rfl⟩

private theorem inv_stage4 (z zb h5 : Nat → BitVec 32) :
    let a := shuf128_32F 136 (fun j => h5 (q5Lo j)) (fun j => h5 (q5Hi j))
    let b := shuf128_32F 221 (fun j => h5 (q5Lo j)) (fun j => h5 (q5Hi j))
    ∀ j < 16,
      a j + b j = scalarInvLayer 8 z zb h5 (q4Lo j) ∧
      shoupMul (a j - b j) (z (invZ4Blk j)) (zb (invZ4Blk j)) = scalarInvLayer 8 z zb h5 (q4Hi j) := by
  intro a b j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
               j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  exact ⟨by rw [scalarInvLayer_lo (by decide)]; simp only [a, b, shuf128_32F, invZ4Blk, invZ5Blk, q5Lo, q5Hi, q4Lo]; rfl,
         by rw [scalarInvLayer_hi (by decide)]; simp only [a, b, shuf128_32F, invZ4Blk, invZ5Blk, q5Lo, q5Hi, q4Hi, q4Lo]; rfl⟩

private theorem inv_unshuffle (h4 : Nat → BitVec 32) :
    (∀ j < 16, shuf128_32F 136 (fun j => h4 (q4Lo j)) (fun j => h4 (q4Hi j)) j = h4 j) ∧
    (∀ j < 16, shuf128_32F 221 (fun j => h4 (q4Lo j)) (fun j => h4 (q4Hi j)) j = h4 (16 + j)) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
               j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rfl

/-- Inverse short pair (layers 7, 6, 5, 4 + `vshufi64x2` unshuffle) on two 16-lane vectors
    equals `scalarInvShort32` on the 32-coefficient array. -/
theorem invShortPair_eq_scalar
    (z4 z4b z5 z5b z6 z6b z7 z7b : Nat → BitVec 32)
    (f : Nat → BitVec 32) :
    let lo : Nat → BitVec 32 := fun j => f j
    let hi : Nat → BitVec 32 := fun j => f (16 + j)
    let a7 := shufps_32F 136 lo hi
    let b7 := shufps_32F 221 lo hi
    let lo7 : Nat → BitVec 32 := fun j => a7 j + b7 j
    let hi7 : Nat → BitVec 32 := fun j => shoupMul (a7 j - b7 j) (z7 (invZ7Blk j)) (z7b (invZ7Blk j))
    let a6 := permt2d_32F invPermt2dLo lo7 hi7
    let b6 := permt2d_32F invPermt2dHi lo7 hi7
    let lo6 : Nat → BitVec 32 := fun j => a6 j + b6 j
    let hi6 : Nat → BitVec 32 := fun j => shoupMul (a6 j - b6 j) (z6 (invZ6Blk j)) (z6b (invZ6Blk j))
    let a5 := permt2q_32F invPermt2qLo lo6 hi6
    let b5 := permt2q_32F invPermt2qHi lo6 hi6
    let lo5 : Nat → BitVec 32 := fun j => a5 j + b5 j
    let hi5 : Nat → BitVec 32 := fun j => shoupMul (a5 j - b5 j) (z5 (invZ5Blk j)) (z5b (invZ5Blk j))
    let a4 := shuf128_32F 136 lo5 hi5
    let b4 := shuf128_32F 221 lo5 hi5
    let lo4 : Nat → BitVec 32 := fun j => a4 j + b4 j
    let hi4 : Nat → BitVec 32 := fun j => shoupMul (a4 j - b4 j) (z4 (invZ4Blk j)) (z4b (invZ4Blk j))
    let outLo := shuf128_32F 136 lo4 hi4
    let outHi := shuf128_32F 221 lo4 hi4
    let h := scalarInvLayer 8 z4 z4b (scalarInvLayer 4 z5 z5b (scalarInvLayer 2 z6 z6b (scalarInvLayer 1 z7 z7b f)))
    (∀ j < 16, outLo j = h j) ∧ (∀ j < 16, outHi j = h (16 + j)) := by
  intro lo hi a7 b7 lo7 hi7 a6 b6 lo6 hi6 a5 b5 lo5 hi5 a4 b4 lo4 hi4 outLo outHi h
  have h7 := inv_stage7 z7 z7b f
  have h6 : ∀ j < 16, lo6 j = scalarInvLayer 2 z6 z6b (scalarInvLayer 1 z7 z7b f) (q6Lo j) ∧
                       hi6 j = scalarInvLayer 2 z6 z6b (scalarInvLayer 1 z7 z7b f) (q6Hi j) := by
    intro j hj
    have ha := permt2d_32F_congr (idx := invPermt2dLo) (fun i hi => (h7 i hi).1) (fun i hi => (h7 i hi).2) hj
    have hb := permt2d_32F_congr (idx := invPermt2dHi) (fun i hi => (h7 i hi).1) (fun i hi => (h7 i hi).2) hj
    dsimp only [lo6, hi6, a6, b6]
    rw [ha, hb]; exact inv_stage6 z6 z6b _ j hj
  have h5 : ∀ j < 16, lo5 j = scalarInvLayer 4 z5 z5b (scalarInvLayer 2 z6 z6b (scalarInvLayer 1 z7 z7b f)) (q5Lo j) ∧
                       hi5 j = scalarInvLayer 4 z5 z5b (scalarInvLayer 2 z6 z6b (scalarInvLayer 1 z7 z7b f)) (q5Hi j) := by
    intro j hj
    have ha := permt2q_32F_congr (idx := invPermt2qLo) (fun i hi => (h6 i hi).1) (fun i hi => (h6 i hi).2) hj
    have hb := permt2q_32F_congr (idx := invPermt2qHi) (fun i hi => (h6 i hi).1) (fun i hi => (h6 i hi).2) hj
    dsimp only [lo5, hi5, a5, b5]
    rw [ha, hb]; exact inv_stage5 z5 z5b _ j hj
  have h4 : ∀ j < 16, lo4 j = h (q4Lo j) ∧ hi4 j = h (q4Hi j) := by
    intro j hj
    have ha := shuf128_32F_congr (imm := 136) (fun i hi => (h5 i hi).1) (fun i hi => (h5 i hi).2) hj
    have hb := shuf128_32F_congr (imm := 221) (fun i hi => (h5 i hi).1) (fun i hi => (h5 i hi).2) hj
    dsimp only [lo4, hi4, a4, b4]
    rw [ha, hb]; exact inv_stage4 z4 z4b _ j hj
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · dsimp only [outLo]; rw [shuf128_32F_congr (fun i hi => (h4 i hi).1) (fun i hi => (h4 i hi).2) hj]
    exact (inv_unshuffle h).1 j hj
  · dsimp only [outHi]; rw [shuf128_32F_congr (fun i hi => (h4 i hi).1) (fun i hi => (h4 i hi).2) hj]
    exact (inv_unshuffle h).2 j hj

/-! ## Compositional multi-instruction EVEX block stepping lemmas -/

/-- 4-instruction `canonical` block:
    `vpcmpgtd k1, zZero, zVal; vpaddd zVal{k1}, zVal, zPosQ; vpaddd zTmp, zVal, zNegQ; vpminud zVal, zTmp, zVal`. -/
theorem exec_canonical_block {s : State} {w0 w1 w2 w3 : List Nat}
    {pc0 pc1 pc2 pc3 l0 l1 l2 l3 rVal rTmp rZero rPosQ rNegQ : Nat}
    {f : Nat → BitVec 32}
    (hpc0 : 0 < pc0) (h01 : pc0 + l0 = pc1) (h12 : pc1 + l1 = pc2) (h23 : pc2 + l2 = pc3)
    (hlt3 : pc3 + l3 < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc0)
    (hf0 : program.fetch pc0 = some w0) (hd0 : decode w0 = some (.evex (.cmp (.int true 6) 32 512 1 rZero (.xmm rVal) 0 0), l0))
    (hf1 : program.fetch pc1 = some w1) (hd1 : decode w1 = some (.evex (.op (.pint (.add 32)) 32 512 rVal rVal (.xmm rPosQ) 0 1 false), l1))
    (hf2 : program.fetch pc2 = some w2) (hd2 : decode w2 = some (.evex (.op (.pint (.add 32)) 32 512 rTmp rVal (.xmm rNegQ) 0 0 false), l2))
    (hf3 : program.fetch pc3 = some w3) (hd3 : decode w3 = some (.evex (.op (.pint (.minu 32)) 32 512 rVal rTmp (.xmm rVal) 0 0 false), l3))
    (hne_tv : rTmp ≠ rVal) (hne_vn : rVal ≠ rNegQ) (hne_vp : rVal ≠ rPosQ)
    (hVal : Zmm32 s rVal f)
    (hZero : s.zmm rZero = 0)
    (hPosQ : Zmm32 s rPosQ (fun _ => posQ32))
    (hNegQ : Zmm32 s rNegQ (fun _ => negQ32)) :
    ∃ s', ExecTo 4 s s' [
      { rip := pc0, mem := [] }, { rip := pc1, mem := [] },
      { rip := pc2, mem := [] }, { rip := pc3, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc3 + l3) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧
      Zmm32 s' rVal (fun j => canonicalLane (f j)) ∧
      (∀ m, m ≠ rVal → m ≠ rTmp → s'.zmm m = s.zmm m) := by
  obtain ⟨s1, ht0, hrip1, hm1, hr1, hz1, hk1⟩ :=
    exec_vpcmpgtd_zero hpc0 (by omega) hrip hf0 hd0 hZero hVal
  rw [h01] at hrip1
  obtain ⟨s2, ht1, hrip2, hm2, hr2, _, hz2_v, hz2_ne⟩ :=
    exec_evex_op_rr_masked (by omega) (by omega) hrip1 hf1 hd1 (by decide)
  rw [h12] at hrip2
  have hNonneg : Zmm32 s2 rVal (fun j => canonicalCenteredLane (f j)) := by
    intro j hj
    rw [hz2_v, elem32_mod512 _ hj, elem32_merge_masked s1 rVal 1 _ (by decide) hj, hk1 j hj]
    have hadd := lane32_add (s1.zmm rVal) (s1.zmm rVal) (s1.zmm rPosQ) f (fun _ => posQ32)
      (fun i hi => by rw [hz1]; exact hVal i hi) (fun i hi => by rw [hz1]; exact hPosQ i hi) j hj
    rw [elem32_mod512 _ hj] at hadd
    unfold canonicalCenteredLane
    dsimp only
    by_cases hneg : (f j).toInt < 0
    · rw [ite_eq_left (decide_eq_true hneg), ite_eq_left hneg]; exact hadd
    · rw [ite_eq_right (by rw [decide_eq_false hneg]; decide), ite_eq_right hneg]; rw [hz1]; exact hVal j hj
  obtain ⟨s3, ht2, hrip3, hm3, hr3, _, hz3_t, hz3_ne⟩ :=
    exec_evex_op_rr (by omega) (by omega) hrip2 hf2 hd2 (by rfl)
  rw [h23] at hrip3
  have hSubQ : Zmm32 s3 rTmp (fun j => canonicalCenteredLane (f j) + negQ32) := by
    intro j hj
    rw [hz3_t]
    exact lane32_add _ _ _ (fun j => canonicalCenteredLane (f j)) (fun _ => negQ32) hNonneg
      (fun i hi => by rw [hz2_ne _ hne_vn.symm, hz1]; exact hNegQ i hi) j hj
  obtain ⟨s4, ht3, hrip4, hm4, hr4, _, hz4_v, hz4_ne⟩ :=
    exec_evex_op_rr (by omega) (by omega) hrip3 hf3 hd3 (by rfl)
  have hCan : Zmm32 s4 rVal (fun j => canonicalLane (f j)) := by
    intro j hj
    rw [hz4_v, lane32_minu _ _ _ (fun j => canonicalCenteredLane (f j) + negQ32)
      (fun j => canonicalCenteredLane (f j)) hSubQ
      (fun i hi => by rw [hz3_ne _ hne_tv.symm]; exact hNonneg i hi) j hj]
    dsimp only
    rw [Nat.min_comm, canonicalLane_eq_minu (f j)]
  refine ⟨s4, ?_, hrip4, by rw [hm4, hm3, hm2, hm1], by rw [hr4, hr3, hr2, hr1], hCan, ?_⟩
  · have h := ht0.trans ht1 |>.trans ht2 |>.trans ht3
    simpa only [List.cons_append, List.nil_append] using h
  · intro m hmv hmt
    rw [hz4_ne m hmv, hz3_ne m hmt, hz2_ne m hmv, hz1 m]

/-- 8-instruction `reduce + canonical` block (in-place: result in `rVal`, scratch `rTmp`). -/
theorem exec_reduce_canonical_inplace {s : State} {w0 w1 w2 w3 w4 w5 w6 w7 : List Nat}
    {pc0 pc1 pc2 pc3 pc4 pc5 pc6 pc7 l0 l1 l2 l3 l4 l5 l6 l7 rVal rTmp rHalf rZero rPosQ rNegQ : Nat}
    {f : Nat → BitVec 32}
    (hpc0 : 0 < pc0) (h01 : pc0 + l0 = pc1) (h12 : pc1 + l1 = pc2) (h23 : pc2 + l2 = pc3)
    (h34 : pc3 + l3 = pc4) (h45 : pc4 + l4 = pc5) (h56 : pc5 + l5 = pc6) (h67 : pc6 + l6 = pc7)
    (hlt7 : pc7 + l7 < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc0)
    (hf0 : program.fetch pc0 = some w0) (hd0 : decode w0 = some (.evex (.op (.pint (.add 32)) 32 512 rTmp rVal (.xmm rHalf) 0 0 false), l0))
    (hf1 : program.fetch pc1 = some w1) (hd1 : decode w1 = some (.evex (.uop (.shift .sra) 32 512 rTmp (.xmm rTmp) 0 23 0 false), l1))
    (hf2 : program.fetch pc2 = some w2) (hd2 : decode w2 = some (.evex (.op (.pint (.mull 32)) 32 512 rTmp rTmp (.xmm rNegQ) 0 0 false), l2))
    (hf3 : program.fetch pc3 = some w3) (hd3 : decode w3 = some (.evex (.op (.pint (.add 32)) 32 512 rVal rTmp (.xmm rVal) 0 0 false), l3))
    (hf4 : program.fetch pc4 = some w4) (hd4 : decode w4 = some (.evex (.cmp (.int true 6) 32 512 1 rZero (.xmm rVal) 0 0), l4))
    (hf5 : program.fetch pc5 = some w5) (hd5 : decode w5 = some (.evex (.op (.pint (.add 32)) 32 512 rVal rVal (.xmm rPosQ) 0 1 false), l5))
    (hf6 : program.fetch pc6 = some w6) (hd6 : decode w6 = some (.evex (.op (.pint (.add 32)) 32 512 rTmp rVal (.xmm rNegQ) 0 0 false), l6))
    (hf7 : program.fetch pc7 = some w7) (hd7 : decode w7 = some (.evex (.op (.pint (.minu 32)) 32 512 rVal rTmp (.xmm rVal) 0 0 false), l7))
    (hne_tv : rTmp ≠ rVal) (hne_tn : rTmp ≠ rNegQ) (hne_tz : rTmp ≠ rZero) (hne_tp : rTmp ≠ rPosQ)
    (hne_vn : rVal ≠ rNegQ) (hne_vp : rVal ≠ rPosQ) (hne_vz : rVal ≠ rZero)
    (hVal : Zmm32 s rVal f)
    (hHalf : Zmm32 s rHalf (fun _ => half23))
    (hZero : s.zmm rZero = 0)
    (hPosQ : Zmm32 s rPosQ (fun _ => posQ32))
    (hNegQ : Zmm32 s rNegQ (fun _ => negQ32)) :
    ∃ s', ExecTo 8 s s' [
      { rip := pc0, mem := [] }, { rip := pc1, mem := [] },
      { rip := pc2, mem := [] }, { rip := pc3, mem := [] },
      { rip := pc4, mem := [] }, { rip := pc5, mem := [] },
      { rip := pc6, mem := [] }, { rip := pc7, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc7 + l7) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧
      Zmm32 s' rVal (fun j => canonicalLane (reduceLane (f j))) ∧
      (∀ m, m ≠ rVal → m ≠ rTmp → s'.zmm m = s.zmm m) := by
  obtain ⟨s1, ht0, hrip1, hm1, hr1, _, hz1_t, hz1_ne⟩ := exec_evex_op_rr hpc0 (by omega) hrip hf0 hd0 (by rfl)
  rw [h01] at hrip1
  have h1 : Zmm32 s1 rTmp (fun j => f j + half23) := fun j hj => by
    rw [hz1_t]; exact lane32_add _ _ _ f (fun _ => half23) hVal hHalf j hj
  obtain ⟨s2, ht1, hrip2, hm2, hr2, _, hz2_t, hz2_ne⟩ := exec_evex_uop_r (by omega) (by omega) hrip1 hf1 hd1
  rw [h12] at hrip2
  have h2 : Zmm32 s2 rTmp (fun j => BitVec.sshiftRight (f j + half23) 23) := fun j hj => by
    rw [hz2_t]; exact lane32_sra23 _ _ h1 j hj
  obtain ⟨s3, ht2, hrip3, hm3, hr3, _, hz3_t, hz3_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip2 hf2 hd2 (by rfl)
  rw [h23] at hrip3
  have h3 : Zmm32 s3 rTmp (fun j => BitVec.sshiftRight (f j + half23) 23 * negQ32) := fun j hj => by
    rw [hz3_t]
    exact lane32_mull _ _ _ _ (fun _ => negQ32) h2
      (fun i hi => by rw [hz2_ne _ hne_tn.symm, hz1_ne _ hne_tn.symm]; exact hNegQ i hi) j hj
  obtain ⟨s4, ht3, hrip4, hm4, hr4, _, hz4_v, hz4_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip3 hf3 hd3 (by rfl)
  rw [h34] at hrip4
  have h4 : Zmm32 s4 rVal (fun j => reduceLane (f j)) := fun j hj => by
    rw [hz4_v]
    have ha := lane32_add (s3.zmm rVal) (s3.zmm rTmp) (s3.zmm rVal)
      (fun j => BitVec.sshiftRight (f j + half23) 23 * negQ32) f h3
      (fun i hi => by rw [hz3_ne _ hne_tv.symm, hz2_ne _ hne_tv.symm, hz1_ne _ hne_tv.symm]; exact hVal i hi) j hj
    rw [ha]; exact congrArg BitVec.toNat (by unfold reduceLane; exact BitVec.add_comm _ _)
  have hs4_unch : ∀ m, m ≠ rVal → m ≠ rTmp → s4.zmm m = s.zmm m := fun m hv ht => by
    rw [hz4_ne m hv, hz3_ne m ht, hz2_ne m ht, hz1_ne m ht]
  obtain ⟨s8, ht47, hrip8, hm8, hr8, hCan, hz8_ne⟩ :=
    exec_canonical_block (by omega) h45 h56 h67 hlt7 hrip4 hf4 hd4 hf5 hd5 hf6 hd6 hf7 hd7
      hne_tv hne_vn hne_vp h4
      (by rw [hs4_unch _ hne_vz.symm hne_tz.symm, hZero])
      (hPosQ.of_zmm_eq (hs4_unch _ hne_vp.symm hne_tp.symm))
      (hNegQ.of_zmm_eq (hs4_unch _ hne_vn.symm hne_tn.symm))
  refine ⟨s8, ?_, hrip8, by rw [hm8, hm4, hm3, hm2, hm1], by rw [hr8, hr4, hr3, hr2, hr1], hCan, ?_⟩
  · have h := ht0.trans ht1 |>.trans ht2 |>.trans ht3 |>.trans ht47
    simpa only [List.cons_append, List.nil_append] using h
  · intro m hmv hmt; rw [hz8_ne m hmv hmt, hs4_unch m hmv hmt]

/-- Out-of-place variant of `reduce + canonical` (result in `rOut`, reusing `rIn` as scratch in canonical). -/
theorem exec_reduce_canonical_out {s : State} {w0 w1 w2 w3 w4 w5 w6 w7 : List Nat}
    {pc0 pc1 pc2 pc3 pc4 pc5 pc6 pc7 l0 l1 l2 l3 l4 l5 l6 l7 rIn rOut rHalf rZero rPosQ rNegQ : Nat}
    {f : Nat → BitVec 32}
    (hpc0 : 0 < pc0) (h01 : pc0 + l0 = pc1) (h12 : pc1 + l1 = pc2) (h23 : pc2 + l2 = pc3)
    (h34 : pc3 + l3 = pc4) (h45 : pc4 + l4 = pc5) (h56 : pc5 + l5 = pc6) (h67 : pc6 + l6 = pc7)
    (hlt7 : pc7 + l7 < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc0)
    (hf0 : program.fetch pc0 = some w0) (hd0 : decode w0 = some (.evex (.op (.pint (.add 32)) 32 512 rOut rIn (.xmm rHalf) 0 0 false), l0))
    (hf1 : program.fetch pc1 = some w1) (hd1 : decode w1 = some (.evex (.uop (.shift .sra) 32 512 rOut (.xmm rOut) 0 23 0 false), l1))
    (hf2 : program.fetch pc2 = some w2) (hd2 : decode w2 = some (.evex (.op (.pint (.mull 32)) 32 512 rOut rOut (.xmm rNegQ) 0 0 false), l2))
    (hf3 : program.fetch pc3 = some w3) (hd3 : decode w3 = some (.evex (.op (.pint (.add 32)) 32 512 rOut rOut (.xmm rIn) 0 0 false), l3))
    (hf4 : program.fetch pc4 = some w4) (hd4 : decode w4 = some (.evex (.cmp (.int true 6) 32 512 1 rZero (.xmm rOut) 0 0), l4))
    (hf5 : program.fetch pc5 = some w5) (hd5 : decode w5 = some (.evex (.op (.pint (.add 32)) 32 512 rOut rOut (.xmm rPosQ) 0 1 false), l5))
    (hf6 : program.fetch pc6 = some w6) (hd6 : decode w6 = some (.evex (.op (.pint (.add 32)) 32 512 rIn rOut (.xmm rNegQ) 0 0 false), l6))
    (hf7 : program.fetch pc7 = some w7) (hd7 : decode w7 = some (.evex (.op (.pint (.minu 32)) 32 512 rOut rIn (.xmm rOut) 0 0 false), l7))
    (hne_io : rIn ≠ rOut) (hne_on : rOut ≠ rNegQ) (hne_oz : rOut ≠ rZero) (hne_op : rOut ≠ rPosQ)
    (hIn : Zmm32 s rIn f)
    (hHalf : Zmm32 s rHalf (fun _ => half23))
    (hZero : s.zmm rZero = 0)
    (hPosQ : Zmm32 s rPosQ (fun _ => posQ32))
    (hNegQ : Zmm32 s rNegQ (fun _ => negQ32)) :
    ∃ s', ExecTo 8 s s' [
      { rip := pc0, mem := [] }, { rip := pc1, mem := [] },
      { rip := pc2, mem := [] }, { rip := pc3, mem := [] },
      { rip := pc4, mem := [] }, { rip := pc5, mem := [] },
      { rip := pc6, mem := [] }, { rip := pc7, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc7 + l7) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧
      Zmm32 s' rOut (fun j => canonicalLane (reduceLane (f j))) ∧
      (∀ m, m ≠ rOut → m ≠ rIn → s'.zmm m = s.zmm m) := by
  obtain ⟨s1, ht0, hrip1, hm1, hr1, _, hz1_o, hz1_ne⟩ := exec_evex_op_rr hpc0 (by omega) hrip hf0 hd0 (by rfl)
  rw [h01] at hrip1
  have h1 : Zmm32 s1 rOut (fun j => f j + half23) := fun j hj => by
    rw [hz1_o]; exact lane32_add _ _ _ f (fun _ => half23) hIn hHalf j hj
  obtain ⟨s2, ht1, hrip2, hm2, hr2, _, hz2_o, hz2_ne⟩ := exec_evex_uop_r (by omega) (by omega) hrip1 hf1 hd1
  rw [h12] at hrip2
  have h2 : Zmm32 s2 rOut (fun j => BitVec.sshiftRight (f j + half23) 23) := fun j hj => by
    rw [hz2_o]; exact lane32_sra23 _ _ h1 j hj
  obtain ⟨s3, ht2, hrip3, hm3, hr3, _, hz3_o, hz3_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip2 hf2 hd2 (by rfl)
  rw [h23] at hrip3
  have h3 : Zmm32 s3 rOut (fun j => BitVec.sshiftRight (f j + half23) 23 * negQ32) := fun j hj => by
    rw [hz3_o]
    exact lane32_mull _ _ _ _ (fun _ => negQ32) h2
      (fun i hi => by rw [hz2_ne _ hne_on.symm, hz1_ne _ hne_on.symm]; exact hNegQ i hi) j hj
  obtain ⟨s4, ht3, hrip4, hm4, hr4, _, hz4_o, hz4_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip3 hf3 hd3 (by rfl)
  rw [h34] at hrip4
  have h4 : Zmm32 s4 rOut (fun j => reduceLane (f j)) := fun j hj => by
    rw [hz4_o]
    have ha := lane32_add (s3.zmm rOut) (s3.zmm rOut) (s3.zmm rIn)
      (fun j => BitVec.sshiftRight (f j + half23) 23 * negQ32) f h3
      (fun i hi => by rw [hz3_ne _ hne_io, hz2_ne _ hne_io, hz1_ne _ hne_io]; exact hIn i hi) j hj
    rw [ha]; exact congrArg BitVec.toNat (by unfold reduceLane; exact BitVec.add_comm _ _)
  have hs4_unch : ∀ m, m ≠ rOut → s4.zmm m = s.zmm m := fun m ho => by
    rw [hz4_ne m ho, hz3_ne m ho, hz2_ne m ho, hz1_ne m ho]
  obtain ⟨s8, ht47, hrip8, hm8, hr8, hCan, hz8_ne⟩ :=
    exec_canonical_block (by omega) h45 h56 h67 hlt7 hrip4 hf4 hd4 hf5 hd5 hf6 hd6 hf7 hd7
      hne_io hne_on hne_op h4
      (by rw [hs4_unch _ hne_oz.symm, hZero])
      (hPosQ.of_zmm_eq (hs4_unch _ hne_op.symm))
      (hNegQ.of_zmm_eq (hs4_unch _ hne_on.symm))
  refine ⟨s8, ?_, hrip8, by rw [hm8, hm4, hm3, hm2, hm1], by rw [hr8, hr4, hr3, hr2, hr1], hCan, ?_⟩
  · have h := ht0.trans ht1 |>.trans ht2 |>.trans ht3 |>.trans ht47
    simpa only [List.cons_append, List.nil_append] using h
  · intro m hmo hmi; rw [hz8_ne m hmo hmi, hs4_unch m hmo]

/-- 4-instruction Shoup `qhat` even/odd product prefix (handles both `vpmuldq` operand orders). -/
theorem exec_shoup_qhat4 {s : State} {w0 w1 w2 w3 : List Nat}
    {pc0 pc1 pc2 pc3 l0 l1 l2 l3 rE rT rO rB rZB s1a s2a s1b s2b : Nat}
    {fb fzb : Nat → BitVec 32}
    (hpc0 : 0 < pc0) (h01 : pc0 + l0 = pc1) (h12 : pc1 + l1 = pc2) (h23 : pc2 + l2 = pc3)
    (hlt3 : pc3 + l3 < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc0)
    (hf0 : program.fetch pc0 = some w0) (hd0 : decode w0 = some (.evex (.op (.pint (.muldq true)) 64 512 rE s1a (.xmm s2a) 0 0 false), l0))
    (hf1 : program.fetch pc1 = some w1) (hd1 : decode w1 = some (.evex (.uop (.shift .srl) 64 512 rT (.xmm rB) 0 32 0 false), l1))
    (hf2 : program.fetch pc2 = some w2) (hd2 : decode w2 = some (.evex (.op (.pint (.muldq true)) 64 512 rO s1b (.xmm s2b) 0 0 false), l2))
    (hf3 : program.fetch pc3 = some w3) (hd3 : decode w3 = some (.evex (.uop (.shift .srl) 64 512 rE (.xmm rE) 0 32 0 false), l3))
    (hord0 : (s1a = rB ∧ s2a = rZB) ∨ (s1a = rZB ∧ s2a = rB))
    (hord2 : (s1b = rT ∧ s2b = rZB) ∨ (s1b = rZB ∧ s2b = rT))
    (hne_EB : rE ≠ rB) (hne_EZ : rE ≠ rZB) (hne_TZ : rT ≠ rZB) (hne_TE : rT ≠ rE) (hne_OE : rO ≠ rE)
    (hB : Zmm32 s rB fb)
    (hZB : ZmmEven32 s rZB (fun k => fzb (2 * k)))
    (hZB_pair : ∀ k < 8, fzb (2 * k + 1) = fzb (2 * k)) :
    ∃ s', ExecTo 4 s s' [
      { rip := pc0, mem := [] }, { rip := pc1, mem := [] },
      { rip := pc2, mem := [] }, { rip := pc3, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc3 + l3) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      Zmm64 s' rE (fun k => (BitVec.signExtend 64 (fb (2 * k)) * BitVec.signExtend 64 (fzb (2 * k))) >>> 32) ∧
      Zmm64 s' rO (fun k => BitVec.signExtend 64 (fb (2 * k + 1)) * BitVec.signExtend 64 (fzb (2 * k + 1))) ∧
      (∀ m, m ≠ rE → m ≠ rT → m ≠ rO → s'.zmm m = s.zmm m) := by
  obtain ⟨s1, ht0, hrip1, hm1, hr1, hk1, hz1_E, hz1_ne⟩ := exec_evex_op_rr hpc0 (by omega) hrip hf0 hd0 (by rfl)
  rw [h01] at hrip1
  have hE0 : Zmm64 s1 rE (fun k => BitVec.signExtend 64 (fb (2 * k)) * BitVec.signExtend 64 (fzb (2 * k))) := by
    intro k hk; rw [hz1_E]
    rcases hord0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lane64_muldq _ _ _ (fun k => fb (2 * k)) (fun k => fzb (2 * k)) hB.toEven hZB k hk
    · exact lane64_muldq_comm _ _ _ (fun k => fzb (2 * k)) (fun k => fb (2 * k)) hZB hB.toEven k hk
  obtain ⟨s2, ht1, hrip2, hm2, hr2, hk2, hz2_T, hz2_ne⟩ := exec_evex_uop_r (by omega) (by omega) hrip1 hf1 hd1
  rw [h12] at hrip2
  have hT : ZmmEven32 s2 rT (fun k => fb (2 * k + 1)) := fun k hk => by
    rw [hz2_T]
    exact lane32_even_srl32 _ fb (hB.of_zmm_eq (hz1_ne _ hne_EB.symm)) k hk
  have hZB2 : ZmmEven32 s2 rZB (fun k => fzb (2 * k)) :=
    hZB.of_zmm_eq (by rw [hz2_ne _ hne_TZ.symm, hz1_ne _ hne_EZ.symm])
  obtain ⟨s3, ht2, hrip3, hm3, hr3, hk3, hz3_O, hz3_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip2 hf2 hd2 (by rfl)
  rw [h23] at hrip3
  have hO : Zmm64 s3 rO (fun k => BitVec.signExtend 64 (fb (2 * k + 1)) * BitVec.signExtend 64 (fzb (2 * k + 1))) := by
    intro k hk; dsimp only; rw [hz3_O, hZB_pair k hk]
    rcases hord2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lane64_muldq _ _ _ (fun k => fb (2 * k + 1)) (fun k => fzb (2 * k)) hT hZB2 k hk
    · exact lane64_muldq_comm _ _ _ (fun k => fzb (2 * k)) (fun k => fb (2 * k + 1)) hZB2 hT k hk
  obtain ⟨s4, ht3, hrip4, hm4, hr4, hk4, hz4_E, hz4_ne⟩ := exec_evex_uop_r (by omega) (by omega) hrip3 hf3 hd3
  have hE : Zmm64 s4 rE (fun k => (BitVec.signExtend 64 (fb (2 * k)) * BitVec.signExtend 64 (fzb (2 * k))) >>> 32) := by
    intro k hk; rw [hz4_E]
    exact lane64_srl32 _ _ (hE0.of_zmm_eq (by rw [hz3_ne _ hne_OE.symm, hz2_ne _ hne_TE.symm])) k hk
  refine ⟨s4, ?_, hrip4, by rw [hm4, hm3, hm2, hm1], by rw [hr4, hr3, hr2, hr1], by rw [hk4, hk3, hk2, hk1],
    hE, hO.of_zmm_eq (hz4_ne _ hne_OE), ?_⟩
  · have h := ht0.trans ht1 |>.trans ht2 |>.trans ht3
    simpa only [List.cons_append, List.nil_append] using h
  · intro m hmE hmT hmO; rw [hz4_ne m hmE, hz3_ne m hmO, hz2_ne m hmT, hz1_ne m hmE]

/-- 5-instruction Shoup `qhat` block (`exec_shoup_qhat4` + `vpternlogd 248`). -/
theorem exec_shoup_qhat5 {s : State} {w0 w1 w2 w3 w4 : List Nat}
    {pc0 pc1 pc2 pc3 pc4 l0 l1 l2 l3 l4 rE rT rO rB rZB rHm s1a s2a s1b s2b : Nat}
    {fb fzb : Nat → BitVec 32}
    (hpc0 : 0 < pc0) (h01 : pc0 + l0 = pc1) (h12 : pc1 + l1 = pc2) (h23 : pc2 + l2 = pc3)
    (h34 : pc3 + l3 = pc4) (hlt4 : pc4 + l4 < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc0)
    (hf0 : program.fetch pc0 = some w0) (hd0 : decode w0 = some (.evex (.op (.pint (.muldq true)) 64 512 rE s1a (.xmm s2a) 0 0 false), l0))
    (hf1 : program.fetch pc1 = some w1) (hd1 : decode w1 = some (.evex (.uop (.shift .srl) 64 512 rT (.xmm rB) 0 32 0 false), l1))
    (hf2 : program.fetch pc2 = some w2) (hd2 : decode w2 = some (.evex (.op (.pint (.muldq true)) 64 512 rO s1b (.xmm s2b) 0 0 false), l2))
    (hf3 : program.fetch pc3 = some w3) (hd3 : decode w3 = some (.evex (.uop (.shift .srl) 64 512 rE (.xmm rE) 0 32 0 false), l3))
    (hf4 : program.fetch pc4 = some w4) (hd4 : decode w4 = some (.evex (.op (.ternlog 248) 32 512 rE rO (.xmm rHm) 0 0 false), l4))
    (hord0 : (s1a = rB ∧ s2a = rZB) ∨ (s1a = rZB ∧ s2a = rB))
    (hord2 : (s1b = rT ∧ s2b = rZB) ∨ (s1b = rZB ∧ s2b = rT))
    (hne_EB : rE ≠ rB) (hne_EZ : rE ≠ rZB) (hne_TZ : rT ≠ rZB) (hne_TE : rT ≠ rE) (hne_OE : rO ≠ rE)
    (hne_EH : rE ≠ rHm) (hne_TH : rT ≠ rHm) (hne_OH : rO ≠ rHm)
    (hB : Zmm32 s rB fb)
    (hZB : ZmmEven32 s rZB (fun k => fzb (2 * k)))
    (hZB_pair : ∀ k < 8, fzb (2 * k + 1) = fzb (2 * k))
    (hHm : ZmmHi32Mask s rHm) :
    ∃ s', ExecTo 5 s s' [
      { rip := pc0, mem := [] }, { rip := pc1, mem := [] },
      { rip := pc2, mem := [] }, { rip := pc3, mem := [] }, { rip := pc4, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc4 + l4) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      Zmm32 s' rE (fun j => shoupQhat (fb j) (fzb j)) ∧
      (∀ m, m ≠ rE → m ≠ rT → m ≠ rO → s'.zmm m = s.zmm m) := by
  obtain ⟨s4, ht03, hrip4, hm4, hr4, hk4, hE, hO, hz4_ne⟩ :=
    exec_shoup_qhat4 hpc0 h01 h12 h23 (by omega) hrip hf0 hd0 hf1 hd1 hf2 hd2 hf3 hd3
      hord0 hord2 hne_EB hne_EZ hne_TZ hne_TE hne_OE hB hZB hZB_pair
  rw [h34] at hrip4
  obtain ⟨s5, ht4, hrip5, hm5, hr5, hk5, hz5_E, hz5_ne⟩ := exec_evex_op_rr (by omega) hlt4 hrip4 hf4 hd4 (by rfl)
  have hHm4 : s4.zmm rHm = ExecEVEX.repl 64 512 0xFFFFFFFF00000000 := by
    rw [hz4_ne _ hne_EH.symm hne_TH.symm hne_OH.symm]; exact hHm
  have hQ : Zmm32 s5 rE (fun j => shoupQhat (fb j) (fzb j)) := fun j hj => by
    rw [hz5_E, hHm4]
    exact lane32_ternlog248_shoupQhat _ _ fb fzb (zmm_lt s4 rE) (zmm_lt s4 rO) hE hO j hj
  refine ⟨s5, ?_, hrip5, by rw [hm5, hm4], by rw [hr5, hr4], by rw [hk5, hk4], hQ, ?_⟩
  · have h := ht03.trans ht4
    simpa only [List.cons_append, List.nil_append] using h
  · intro m hmE hmT hmO; rw [hz5_ne m hmE, hz4_ne m hmE hmT hmO]

/-- 5-instruction full-vector Shoup `qhat` prefix for Layer 7 (where `z7q` has distinct even/odd bars). -/
theorem exec_shoup_qhat5_vec {s : State} {w0 w1 w2 w3 w4 : List Nat}
    {pc0 pc1 pc2 pc3 pc4 l0 l1 l2 l3 l4 rE rT rO rB rZB s1a s2a s1b s2b : Nat}
    {fb fzb : Nat → BitVec 32}
    (hpc0 : 0 < pc0) (h01 : pc0 + l0 = pc1) (h12 : pc1 + l1 = pc2) (h23 : pc2 + l2 = pc3)
    (h34 : pc3 + l3 = pc4) (hlt4 : pc4 + l4 < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc0)
    (hf0 : program.fetch pc0 = some w0) (hd0 : decode w0 = some (.evex (.op (.pint (.muldq true)) 64 512 rE s1a (.xmm s2a) 0 0 false), l0))
    (hf1 : program.fetch pc1 = some w1) (hd1 : decode w1 = some (.evex (.uop (.shift .srl) 64 512 rT (.xmm rB) 0 32 0 false), l1))
    (hf2 : program.fetch pc2 = some w2) (hd2 : decode w2 = some (.evex (.uop (.shift .srl) 64 512 rZB (.xmm rZB) 0 32 0 false), l2))
    (hf3 : program.fetch pc3 = some w3) (hd3 : decode w3 = some (.evex (.op (.pint (.muldq true)) 64 512 rO s1b (.xmm s2b) 0 0 false), l3))
    (hf4 : program.fetch pc4 = some w4) (hd4 : decode w4 = some (.evex (.uop (.shift .srl) 64 512 rE (.xmm rE) 0 32 0 false), l4))
    (hord0 : (s1a = rB ∧ s2a = rZB) ∨ (s1a = rZB ∧ s2a = rB))
    (hord3 : (s1b = rT ∧ s2b = rZB) ∨ (s1b = rZB ∧ s2b = rT))
    (hne_EB : rE ≠ rB) (hne_EZ : rE ≠ rZB) (hne_TZ : rT ≠ rZB) (hne_TE : rT ≠ rE) (hne_OE : rO ≠ rE)
    (hB : Zmm32 s rB fb)
    (hZB : Zmm32 s rZB fzb) :
    ∃ s', ExecTo 5 s s' [
      { rip := pc0, mem := [] }, { rip := pc1, mem := [] },
      { rip := pc2, mem := [] }, { rip := pc3, mem := [] }, { rip := pc4, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc4 + l4) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      Zmm64 s' rE (fun k => (BitVec.signExtend 64 (fb (2 * k)) * BitVec.signExtend 64 (fzb (2 * k))) >>> 32) ∧
      Zmm64 s' rO (fun k => BitVec.signExtend 64 (fb (2 * k + 1)) * BitVec.signExtend 64 (fzb (2 * k + 1))) ∧
      (∀ m, m ≠ rE → m ≠ rT → m ≠ rZB → m ≠ rO → s'.zmm m = s.zmm m) := by
  obtain ⟨s1, ht0, hrip1, hm1, hr1, hk1, hz1_E, hz1_ne⟩ := exec_evex_op_rr hpc0 (by omega) hrip hf0 hd0 (by rfl)
  rw [h01] at hrip1
  have hE0 : Zmm64 s1 rE (fun k => BitVec.signExtend 64 (fb (2 * k)) * BitVec.signExtend 64 (fzb (2 * k))) := by
    intro k hk; rw [hz1_E]
    rcases hord0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lane64_muldq _ _ _ (fun k => fb (2 * k)) (fun k => fzb (2 * k)) hB.toEven hZB.toEven k hk
    · exact lane64_muldq_comm _ _ _ (fun k => fzb (2 * k)) (fun k => fb (2 * k)) hZB.toEven hB.toEven k hk
  obtain ⟨s2, ht1, hrip2, hm2, hr2, hk2, hz2_T, hz2_ne⟩ := exec_evex_uop_r (by omega) (by omega) hrip1 hf1 hd1
  rw [h12] at hrip2
  have hT : ZmmEven32 s2 rT (fun k => fb (2 * k + 1)) := fun k hk => by
    rw [hz2_T]; exact lane32_even_srl32 _ fb (hB.of_zmm_eq (hz1_ne _ hne_EB.symm)) k hk
  obtain ⟨s3, ht2, hrip3, hm3, hr3, hk3, hz3_Z, hz3_ne⟩ := exec_evex_uop_r (by omega) (by omega) hrip2 hf2 hd2
  rw [h23] at hrip3
  have hZO : ZmmEven32 s3 rZB (fun k => fzb (2 * k + 1)) := fun k hk => by
    rw [hz3_Z]; exact lane32_even_srl32 _ fzb (hZB.of_zmm_eq (by rw [hz2_ne _ hne_TZ.symm, hz1_ne _ hne_EZ.symm])) k hk
  have hT3 : ZmmEven32 s3 rT (fun k => fb (2 * k + 1)) := hT.of_zmm_eq (hz3_ne _ hne_TZ)
  obtain ⟨s4, ht3, hrip4, hm4, hr4, hk4, hz4_O, hz4_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip3 hf3 hd3 (by rfl)
  rw [h34] at hrip4
  have hO : Zmm64 s4 rO (fun k => BitVec.signExtend 64 (fb (2 * k + 1)) * BitVec.signExtend 64 (fzb (2 * k + 1))) := by
    intro k hk; rw [hz4_O]
    rcases hord3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lane64_muldq _ _ _ (fun k => fb (2 * k + 1)) (fun k => fzb (2 * k + 1)) hT3 hZO k hk
    · exact lane64_muldq_comm _ _ _ (fun k => fzb (2 * k + 1)) (fun k => fb (2 * k + 1)) hZO hT3 k hk
  obtain ⟨s5, ht4, hrip5, hm5, hr5, hk5, hz5_E, hz5_ne⟩ := exec_evex_uop_r (by omega) hlt4 hrip4 hf4 hd4
  have hE : Zmm64 s5 rE (fun k => (BitVec.signExtend 64 (fb (2 * k)) * BitVec.signExtend 64 (fzb (2 * k))) >>> 32) := by
    intro k hk; rw [hz5_E]
    exact lane64_srl32 _ _ (hE0.of_zmm_eq (by rw [hz4_ne _ hne_OE.symm, hz3_ne _ hne_EZ, hz2_ne _ hne_TE.symm])) k hk
  refine ⟨s5, ?_, hrip5, by rw [hm5, hm4, hm3, hm2, hm1], by rw [hr5, hr4, hr3, hr2, hr1],
    by rw [hk5, hk4, hk3, hk2, hk1], hE, hO.of_zmm_eq (hz5_ne _ hne_OE), ?_⟩
  · have h := ht0.trans ht1 |>.trans ht2 |>.trans ht3 |>.trans ht4
    simpa only [List.cons_append, List.nil_append] using h
  · intro m hmE hmT hmZ hmO; rw [hz5_ne m hmE, hz4_ne m hmO, hz3_ne m hmZ, hz2_ne m hmT, hz1_ne m hmE]

/-- 3-instruction register Shoup tail:
    `vpmulld rBZ, s1a, s2a; vpmulld rQN, rQ, rNegQ; vpaddd rOut, s1c, s2c` → `shoupMul`. -/
theorem exec_shoup_tail3_rr {s : State} {w0 w1 w2 : List Nat}
    {pc0 pc1 pc2 l0 l1 l2 rBZ rQN rOut rB rZ rQ rNegQ s1a s2a s1c s2c : Nat}
    {fb fz fzb : Nat → BitVec 32}
    (hpc0 : 0 < pc0) (h01 : pc0 + l0 = pc1) (h12 : pc1 + l1 = pc2) (hlt2 : pc2 + l2 < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc0)
    (hf0 : program.fetch pc0 = some w0) (hd0 : decode w0 = some (.evex (.op (.pint (.mull 32)) 32 512 rBZ s1a (.xmm s2a) 0 0 false), l0))
    (hf1 : program.fetch pc1 = some w1) (hd1 : decode w1 = some (.evex (.op (.pint (.mull 32)) 32 512 rQN rQ (.xmm rNegQ) 0 0 false), l1))
    (hf2 : program.fetch pc2 = some w2) (hd2 : decode w2 = some (.evex (.op (.pint (.add 32)) 32 512 rOut s1c (.xmm s2c) 0 0 false), l2))
    (hord0 : (s1a = rB ∧ s2a = rZ) ∨ (s1a = rZ ∧ s2a = rB))
    (hord2 : (s1c = rBZ ∧ s2c = rQN) ∨ (s1c = rQN ∧ s2c = rBZ))
    (hne_BZQ : rBZ ≠ rQ) (hne_BZN : rBZ ≠ rNegQ) (hne_QNBZ : rQN ≠ rBZ)
    (hB : Zmm32 s rB fb)
    (hZ : Zmm32 s rZ fz)
    (hQ : Zmm32 s rQ (fun j => shoupQhat (fb j) (fzb j)))
    (hNegQ : Zmm32 s rNegQ (fun _ => negQ32)) :
    ∃ s', ExecTo 3 s s' [
      { rip := pc0, mem := [] }, { rip := pc1, mem := [] }, { rip := pc2, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc2 + l2) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      Zmm32 s' rOut (fun j => shoupMul (fb j) (fz j) (fzb j)) ∧
      (∀ m, m ≠ rBZ → m ≠ rQN → m ≠ rOut → s'.zmm m = s.zmm m) := by
  obtain ⟨s1, ht0, hrip1, hm1, hr1, hk1, hz1, hz1_ne⟩ := exec_evex_op_rr hpc0 (by omega) hrip hf0 hd0 (by rfl)
  rw [h01] at hrip1
  have hBZ : Zmm32 s1 rBZ (fun j => fb j * fz j) := fun j hj => by
    rw [hz1]
    rcases hord0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact lane32_mull _ _ _ fb fz hB hZ j hj
    · rw [lane32_mull _ _ _ fz fb hZ hB j hj, BitVec.mul_comm]
  obtain ⟨s2, ht1, hrip2, hm2, hr2, hk2, hz2, hz2_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip1 hf1 hd1 (by rfl)
  rw [h12] at hrip2
  have hQN : Zmm32 s2 rQN (fun j => shoupQhat (fb j) (fzb j) * negQ32) := fun j hj => by
    rw [hz2]
    exact lane32_mull _ _ _ _ (fun _ => negQ32) (hQ.of_zmm_eq (hz1_ne _ hne_BZQ.symm))
      (hNegQ.of_zmm_eq (hz1_ne _ hne_BZN.symm)) j hj
  have hBZ2 : Zmm32 s2 rBZ (fun j => fb j * fz j) := hBZ.of_zmm_eq (hz2_ne _ hne_QNBZ.symm)
  obtain ⟨s3, ht2, hrip3, hm3, hr3, hk3, hz3, hz3_ne⟩ := exec_evex_op_rr (by omega) hlt2 hrip2 hf2 hd2 (by rfl)
  have hOut : Zmm32 s3 rOut (fun j => shoupMul (fb j) (fz j) (fzb j)) := fun j hj => by
    rw [hz3]
    rcases hord2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [lane32_add _ _ _ _ _ hBZ2 hQN j hj]; rfl
    · dsimp only; rw [lane32_add _ _ _ _ _ hQN hBZ2 j hj, shoupMul_eq_qhat_comm]
  refine ⟨s3, ?_, hrip3, by rw [hm3, hm2, hm1], by rw [hr3, hr2, hr1], by rw [hk3, hk2, hk1], hOut, ?_⟩
  · have h := ht0.trans ht1 |>.trans ht2
    simpa only [List.cons_append, List.nil_append] using h
  · intro m h1 h2 h3; rw [hz3_ne m h3, hz2_ne m h2, hz1_ne m h1]

/-- 3-instruction memory-operand Shoup tail (supports both 64B `bc = 0` and 4B `bc = 32` memory `z`). -/
theorem exec_shoup_tail3_mem {s : State} {w0 w1 w2 : List Nat}
    {pc0 pc1 pc2 l0 l1 l2 rBZ rQN rOut rB rQ rNegQ s1c s2c bc addrVal : Nat} {a : Addr}
    {fb fz fzb : Nat → BitVec 32}
    (hpc0 : 0 < pc0) (h01 : pc0 + l0 = pc1) (h12 : pc1 + l1 = pc2) (hlt2 : pc2 + l2 < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc0)
    (hf0 : program.fetch pc0 = some w0) (hd0 : decode w0 = some (.evex (.op (.pint (.mull 32)) 32 512 rBZ rB (.mem a) bc 0 false), l0))
    (hf1 : program.fetch pc1 = some w1) (hd1 : decode w1 = some (.evex (.op (.pint (.mull 32)) 32 512 rQN rQ (.xmm rNegQ) 0 0 false), l1))
    (hf2 : program.fetch pc2 = some w2) (hd2 : decode w2 = some (.evex (.op (.pint (.add 32)) 32 512 rOut s1c (.xmm s2c) 0 0 false), l2))
    (hea : eaNat s (BitVec.ofNat 64 (pc0 + l0)) a = addrVal)
    (hbc_ok : bc = 0 ∨ bc = 32)
    (hhi : addrVal + (if bc ≠ 0 then bc / 8 else 64) ≤ 2 ^ 47)
    (hr : s.mem.accessible addrVal (if bc ≠ 0 then bc / 8 else 64) false = true)
    (hMemZ : ∀ j < 16, elem (if bc ≠ 0 then ExecEVEX.repl bc 512 (s.mem.readLE addrVal (bc / 8))
                              else s.mem.readLE addrVal 64) 32 j = (fz j).toNat)
    (hord2 : (s1c = rBZ ∧ s2c = rQN) ∨ (s1c = rQN ∧ s2c = rBZ))
    (hne_BZQ : rBZ ≠ rQ) (hne_BZN : rBZ ≠ rNegQ) (hne_QNBZ : rQN ≠ rBZ)
    (hB : Zmm32 s rB fb)
    (hQ : Zmm32 s rQ (fun j => shoupQhat (fb j) (fzb j)))
    (hNegQ : Zmm32 s rNegQ (fun _ => negQ32)) :
    ∃ s', ExecTo 3 s s' [
      { rip := pc0, mem := [.read addrVal (if bc ≠ 0 then bc / 8 else 64)] },
      { rip := pc1, mem := [] }, { rip := pc2, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc2 + l2) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      Zmm32 s' rOut (fun j => shoupMul (fb j) (fz j) (fzb j)) ∧
      (∀ m, m ≠ rBZ → m ≠ rQN → m ≠ rOut → s'.zmm m = s.zmm m) := by
  obtain ⟨s1, ht0, hrip1, hm1, hr1, hk1, hz1, hz1_ne⟩ :=
    exec_evex_op_mem hpc0 (by omega) hrip hf0 hd0 (by rfl) hea hhi hr
  rw [h01] at hrip1
  have hBZ : Zmm32 s1 rBZ (fun j => fb j * fz j) := fun j hj => by
    rw [hz1]
    exact lane32_mull _ _ _ fb fz hB hMemZ j hj
  obtain ⟨s2, ht1, hrip2, hm2, hr2, hk2, hz2, hz2_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip1 hf1 hd1 (by rfl)
  rw [h12] at hrip2
  have hQN : Zmm32 s2 rQN (fun j => shoupQhat (fb j) (fzb j) * negQ32) := fun j hj => by
    rw [hz2]
    exact lane32_mull _ _ _ _ (fun _ => negQ32) (hQ.of_zmm_eq (hz1_ne _ hne_BZQ.symm))
      (hNegQ.of_zmm_eq (hz1_ne _ hne_BZN.symm)) j hj
  have hBZ2 : Zmm32 s2 rBZ (fun j => fb j * fz j) := hBZ.of_zmm_eq (hz2_ne _ hne_QNBZ.symm)
  obtain ⟨s3, ht2, hrip3, hm3, hr3, hk3, hz3, hz3_ne⟩ := exec_evex_op_rr (by omega) hlt2 hrip2 hf2 hd2 (by rfl)
  have hOut : Zmm32 s3 rOut (fun j => shoupMul (fb j) (fz j) (fzb j)) := fun j hj => by
    rw [hz3]
    rcases hord2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [lane32_add _ _ _ _ _ hBZ2 hQN j hj]; rfl
    · dsimp only; rw [lane32_add _ _ _ _ _ hQN hBZ2 j hj, shoupMul_eq_qhat_comm]
  refine ⟨s3, ?_, hrip3, by rw [hm3, hm2, hm1], by rw [hr3, hr2, hr1], by rw [hk3, hk2, hk1], hOut, ?_⟩
  · have h := ht0.trans ht1 |>.trans ht2
    simpa only [List.cons_append, List.nil_append] using h
  · intro m h1 h2 h3; rw [hz3_ne m h3, hz2_ne m h2, hz1_ne m h1]

/-- 4-instruction interleaved memory Shoup tail (when `vpmulld rBZ, rB, [mem]` precedes `vpternlogd 248`). -/
theorem exec_shoup_tail4_mem_interleaved {s : State} {w0 w1 w2 w3 : List Nat}
    {pc0 pc1 pc2 pc3 l0 l1 l2 l3 rBZ rE rO rQN rOut rB rHm rNegQ s1c s2c bc addrVal : Nat} {a : Addr}
    {fb fz fzb : Nat → BitVec 32}
    (hpc0 : 0 < pc0) (h01 : pc0 + l0 = pc1) (h12 : pc1 + l1 = pc2) (h23 : pc2 + l2 = pc3) (hlt3 : pc3 + l3 < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc0)
    (hf0 : program.fetch pc0 = some w0) (hd0 : decode w0 = some (.evex (.op (.pint (.mull 32)) 32 512 rBZ rB (.mem a) bc 0 false), l0))
    (hf1 : program.fetch pc1 = some w1) (hd1 : decode w1 = some (.evex (.op (.ternlog 248) 32 512 rE rO (.xmm rHm) 0 0 false), l1))
    (hf2 : program.fetch pc2 = some w2) (hd2 : decode w2 = some (.evex (.op (.pint (.mull 32)) 32 512 rQN rE (.xmm rNegQ) 0 0 false), l2))
    (hf3 : program.fetch pc3 = some w3) (hd3 : decode w3 = some (.evex (.op (.pint (.add 32)) 32 512 rOut s1c (.xmm s2c) 0 0 false), l3))
    (hea : eaNat s (BitVec.ofNat 64 (pc0 + l0)) a = addrVal)
    (hbc_ok : bc = 0 ∨ bc = 32)
    (hhi : addrVal + (if bc ≠ 0 then bc / 8 else 64) ≤ 2 ^ 47)
    (hr : s.mem.accessible addrVal (if bc ≠ 0 then bc / 8 else 64) false = true)
    (hMemZ : ∀ j < 16, elem (if bc ≠ 0 then ExecEVEX.repl bc 512 (s.mem.readLE addrVal (bc / 8))
                              else s.mem.readLE addrVal 64) 32 j = (fz j).toNat)
    (hord3 : (s1c = rBZ ∧ s2c = rQN) ∨ (s1c = rQN ∧ s2c = rBZ))
    (hne_BZE : rBZ ≠ rE) (hne_BZO : rBZ ≠ rO) (hne_BZH : rBZ ≠ rHm) (hne_BZN : rBZ ≠ rNegQ)
    (hne_EN : rE ≠ rNegQ) (hne_QNBZ : rQN ≠ rBZ)
    (hB : Zmm32 s rB fb)
    (hE : Zmm64 s rE (fun k => (BitVec.signExtend 64 (fb (2 * k)) * BitVec.signExtend 64 (fzb (2 * k))) >>> 32))
    (hO : Zmm64 s rO (fun k => BitVec.signExtend 64 (fb (2 * k + 1)) * BitVec.signExtend 64 (fzb (2 * k + 1))))
    (hHm : ZmmHi32Mask s rHm)
    (hNegQ : Zmm32 s rNegQ (fun _ => negQ32)) :
    ∃ s', ExecTo 4 s s' [
      { rip := pc0, mem := [.read addrVal (if bc ≠ 0 then bc / 8 else 64)] },
      { rip := pc1, mem := [] }, { rip := pc2, mem := [] }, { rip := pc3, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc3 + l3) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧ s'.kreg = s.kreg ∧
      Zmm32 s' rOut (fun j => shoupMul (fb j) (fz j) (fzb j)) ∧
      (∀ m, m ≠ rBZ → m ≠ rE → m ≠ rQN → m ≠ rOut → s'.zmm m = s.zmm m) := by
  obtain ⟨s1, ht0, hrip1, hm1, hr1, hk1, hz1, hz1_ne⟩ :=
    exec_evex_op_mem hpc0 (by omega) hrip hf0 hd0 (by rfl) hea hhi hr
  rw [h01] at hrip1
  have hBZ : Zmm32 s1 rBZ (fun j => fb j * fz j) := fun j hj => by
    rw [hz1]
    exact lane32_mull _ _ _ fb fz hB hMemZ j hj
  obtain ⟨s2, ht1, hrip2, hm2, hr2, hk2, hz2, hz2_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip1 hf1 hd1 (by rfl)
  rw [h12] at hrip2
  have hHm1 : s1.zmm rHm = ExecEVEX.repl 64 512 0xFFFFFFFF00000000 := by
    rw [hz1_ne _ hne_BZH.symm]; exact hHm
  have hQ : Zmm32 s2 rE (fun j => shoupQhat (fb j) (fzb j)) := fun j hj => by
    rw [hz2, hHm1]
    exact lane32_ternlog248_shoupQhat _ _ fb fzb (zmm_lt s1 rE) (zmm_lt s1 rO)
      (hE.of_zmm_eq (hz1_ne _ hne_BZE.symm)) (hO.of_zmm_eq (hz1_ne _ hne_BZO.symm)) j hj
  obtain ⟨s3, ht2, hrip3, hm3, hr3, hk3, hz3, hz3_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip2 hf2 hd2 (by rfl)
  rw [h23] at hrip3
  have hQN : Zmm32 s3 rQN (fun j => shoupQhat (fb j) (fzb j) * negQ32) := fun j hj => by
    rw [hz3]
    exact lane32_mull _ _ _ _ (fun _ => negQ32) hQ
      (hNegQ.of_zmm_eq (by rw [hz2_ne _ hne_EN.symm, hz1_ne _ hne_BZN.symm])) j hj
  have hBZ3 : Zmm32 s3 rBZ (fun j => fb j * fz j) :=
    hBZ.of_zmm_eq (by rw [hz3_ne _ hne_QNBZ.symm, hz2_ne _ hne_BZE])
  obtain ⟨s4, ht3, hrip4, hm4, hr4, hk4, hz4, hz4_ne⟩ := exec_evex_op_rr (by omega) hlt3 hrip3 hf3 hd3 (by rfl)
  have hOut : Zmm32 s4 rOut (fun j => shoupMul (fb j) (fz j) (fzb j)) := fun j hj => by
    rw [hz4]
    rcases hord3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [lane32_add _ _ _ _ _ hBZ3 hQN j hj]; rfl
    · dsimp only; rw [lane32_add _ _ _ _ _ hQN hBZ3 j hj, shoupMul_eq_qhat_comm]
  refine ⟨s4, ?_, hrip4, by rw [hm4, hm3, hm2, hm1], by rw [hr4, hr3, hr2, hr1], by rw [hk4, hk3, hk2, hk1], hOut, ?_⟩
  · have h := ht0.trans ht1 |>.trans ht2 |>.trans ht3
    simpa only [List.cons_append, List.nil_append] using h
  · intro m h1 h2 h3 h4; rw [hz4_ne m h4, hz3_ne m h3, hz2_ne m h2, hz1_ne m h1]

end MldsaAvx512X86
