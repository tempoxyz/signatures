/-
Binary-level functional correctness and coupled live `execTrace` constant-time non-interference
proofs for live-linked `mldsa_ntt_inverse_avx512` (full 8-layer 256-coefficient AVX-512F inverse
NTT ELF binary: 3,718 bytes at `0x203fb0`, 533 static instructions, 1,212 dynamic instructions).
-/
import MldsaAvx512X86.Code
import MldsaAvx512X86.DecodesInvNtt
import MldsaAvx512X86.Spec
import MldsaAvx512X86.Lanes
import MldsaAvx512X86.CtTrace
import MldsaAvx512X86.EvexStep
import MldsaAvx512X86.Rodata
import MldsaAvx512X86.Blocks
import Janus.Amd64.Run
import Janus.Arm64.MemoryLemmas

namespace MldsaAvx512X86
open Janus.Amd64
open Janus.Arm64 (elem ofElems)
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1024

/-! ## Stack-frame geometry and memory-preservation invariants -/

/-- 64-byte-aligned local stack frame base allocated by
    `push rbp; mov rbp, rsp; and rsp, -64; sub rsp, 1088`. -/
def invNttFrame (SP : Nat) : Nat := ((SP - 8) / 64) * 64 - 1088

private theorem invNttFrame_bounds (SP : Nat) (hSP_lo : 1160 ≤ SP) :
    SP - 1160 ≤ invNttFrame SP ∧ invNttFrame SP + 1024 ≤ SP - 8 ∧ invNttFrame SP % 64 = 0 := by
  unfold invNttFrame
  refine ⟨by omega, by omega, ?_⟩
  have h1 : 17 ≤ (SP - 8) / 64 := by omega
  have h2 : ((SP - 8) / 64) * 64 - 1088 = ((SP - 8) / 64 - 17) * 64 := by omega
  rw [h2]; exact Nat.mul_mod_left _ 64

private theorem mask64_eq_not63 :
    BitVec.ofNat 64 18446744073709551552 = ~~~(BitVec.ofNat 64 63) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_not, BitVec.toNat_ofNat]

private theorem not63_getLsbD : ∀ i < 64, (~~~(BitVec.ofNat 64 63)).getLsbD i = decide (6 ≤ i) := by
  decide

private theorem bv64_align64_sub1088 (SP : Nat) (hSP_lo : 1160 ≤ SP) (hSP_hi : SP ≤ 2 ^ 47) :
    (BitVec.ofNat 64 (SP - 8) &&& BitVec.ofNat 64 18446744073709551552) - BitVec.ofNat 64 1088 =
      BitVec.ofNat 64 (invNttFrame SP) := by
  unfold invNttFrame
  have hmask : BitVec.ofNat 64 (SP - 8) &&& BitVec.ofNat 64 18446744073709551552 =
      BitVec.ofNat 64 (((SP - 8) / 64) * 64) := by
    rw [mask64_eq_not63]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, not63_getLsbD i hi, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
    have hmul : ((SP - 8) / 64) * 64 = ((SP - 8) / 64) <<< 6 := by rw [Nat.shiftLeft_eq]
    rw [hmul, Nat.testBit_shiftLeft]
    by_cases h6 : 6 ≤ i
    · simp only [h6, decide_true, Bool.and_true, Bool.true_and]
      have hdiv : (SP - 8) / 64 = (SP - 8) >>> 6 := by rw [Nat.shiftRight_eq_div_pow]
      rw [hdiv, Nat.testBit_shiftRight, show 6 + (i - 6) = i by omega]
    · simp only [h6, decide_false, Bool.and_false, Bool.false_and]
  rw [hmask]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have h1 : 1088 ≤ ((SP - 8) / 64) * 64 := by omega
  have h2 : ((SP - 8) / 64) * 64 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (show 1088 < 2 ^ 64 by decide),
      Nat.mod_eq_of_lt (by omega : ((SP - 8) / 64) * 64 - 1088 < 2 ^ 64)]
  omega

/-- Memory `m` differs from `m0` only within the 1024-byte aligned stack buffer `[F, F + 1024)`,
    preserving accessibility everywhere. -/
def FrameOnlyMod (m0 m : Memory) (F : Nat) : Prop :=
  (∀ a n w, m.accessible a n w = m0.accessible a n w) ∧
  (∀ addr, (addr < F ∨ F + 1024 ≤ addr) → m.bytes addr = m0.bytes addr)

private theorem FrameOnlyMod.refl (m : Memory) (F : Nat) : FrameOnlyMod m m F :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

private theorem FrameOnlyMod.trans {m0 m1 m2 : Memory} {F : Nat}
    (h1 : FrameOnlyMod m0 m1 F) (h2 : FrameOnlyMod m1 m2 F) : FrameOnlyMod m0 m2 F :=
  ⟨fun a n w => (h2.1 a n w).trans (h1.1 a n w),
   fun addr hout => (h2.2 addr hout).trans (h1.2 addr hout)⟩

private theorem FrameOnlyMod.writeChunk {m0 m : Memory} {F c v : Nat}
    (h : FrameOnlyMod m0 m F) (hc : c < 16) :
    FrameOnlyMod m0 (m.writeLE (F + 64 * c) 64 v) F := by
  refine ⟨fun a n w => by rw [accessible_writeLE]; exact h.1 a n w, fun addr hout => ?_⟩
  rw [bytes_writeLE_outside _ (by omega)]
  exact h.2 addr hout

private theorem FrameOnlyMod.rodata {m0 m : Memory} {F : Nat}
    (h : FrameOnlyMod m0 m F) (hro : RodataLoaded m0)
    (hdisj : F + 1024 ≤ roBase ∨ roBase + roLen ≤ F) : RodataLoaded m := by
  refine ⟨by rw [h.1]; exact hro.1, fun i hi => ?_⟩
  rw [h.2 (roBase + i) (by omega)]
  exact hro.2 i hi

private theorem FrameOnlyMod.readLE_outside {m0 m : Memory} {F addr n : Nat}
    (h : FrameOnlyMod m0 m F) (hdisj : addr + n ≤ F ∨ F + 1024 ≤ addr) :
    m.readLE addr n = m0.readLE addr n := by
  induction n generalizing addr with
  | zero => simp [readLE_zero]
  | succ k ih =>
    rw [readLE_succ, readLE_succ, h.2 addr (by omega), ih (by omega)]

/-! ## Rodata lane-loading bridges -/

private theorem rodata_load64_zmm32 {m : Memory} (hro : RodataLoaded m) {off : Nat} {fz : Nat → BitVec 32}
    (hoff : off + 64 ≤ roLen) (hval : ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (off + 4 * j)) = fz j) :
    ∀ j < 16, elem (m.readLE (roBase + off) 64 % 2 ^ 512) 32 j = (fz j).toNat := by
  intro j hj
  rw [hro.readLE64_elem32 hoff hj, ← hval j hj, BitVec.toNat_ofNat]
  have hlt : roReadLE4 (off + 4 * j) < 2 ^ 32 := by
    rw [← hro.readLE4 (by omega), ← pow256_4']; exact readLE_lt _ _ _
  exact (Nat.mod_eq_of_lt hlt).symm

private theorem rodata_load64_zmm64 {m : Memory} (hro : RodataLoaded m) {off : Nat} {fz : Nat → BitVec 64}
    (hoff : off + 64 ≤ roLen) (hval : ∀ k < 8, BitVec.ofNat 64 (roReadLE8 (off + 8 * k)) = fz k) :
    ∀ k < 8, elem (m.readLE (roBase + off) 64 % 2 ^ 512) 64 k = (fz k).toNat := by
  intro k hk
  rw [hro.readLE64_elem64 hoff hk, ← hval k hk, BitVec.toNat_ofNat]
  have hlt : roReadLE8 (off + 8 * k) < 2 ^ 64 := by
    rw [← hro.readLE8 (by omega), ← pow256_8']; exact readLE_lt _ _ _
  exact (Nat.mod_eq_of_lt hlt).symm

private theorem rodata_memZ64 {m : Memory} (hro : RodataLoaded m) {off : Nat} {fz : Nat → BitVec 32}
    (hoff : off + 64 ≤ roLen) (hval : ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (off + 4 * j)) = fz j) :
    ∀ j < 16, elem (m.readLE (roBase + off) 64) 32 j = (fz j).toNat := by
  intro j hj
  rw [← elem32_mod512 _ hj]
  exact rodata_load64_zmm32 hro hoff hval j hj

private theorem rodata_bcast32_zmm32 {m : Memory} (hro : RodataLoaded m) {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ roLen) (hv : BitVec.ofNat 32 (roReadLE4 off) = v) :
    ∀ j < 16, elem (ExecEVEX.repl 32 512 (m.readLE (roBase + off) 4) % 2 ^ 512) 32 j = v.toNat := by
  have hlt : m.readLE (roBase + off) 4 < 2 ^ 32 := by rw [← pow256_4']; exact readLE_lt _ _ _
  simpa [Nat.mod_eq_of_lt hlt] using hro.bcast32_zmm32 hoff hv

private theorem rodata_memZ32 {m : Memory} (hro : RodataLoaded m) {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ roLen) (hv : BitVec.ofNat 32 (roReadLE4 off) = v) :
    ∀ j < 16, elem (ExecEVEX.repl 32 512 (m.readLE (roBase + off) 4)) 32 j = v.toNat := by
  intro j hj
  rw [← elem32_mod512 _ hj]
  exact rodata_bcast32_zmm32 hro hoff hv j hj

private theorem rodata_bcast64_zmmEven32 {m : Memory} (hro : RodataLoaded m) {off : Nat} {v : BitVec 32}
    (hoff : off + 8 ≤ roLen) (hv : BitVec.ofNat 32 (roReadLE4 off) = v) :
    ∀ k < 8, elem (ExecEVEX.repl 64 512 (m.readLE (roBase + off) 8) % 2 ^ 512) 32 (2 * k) = v.toNat := by
  have hlt : m.readLE (roBase + off) 8 < 2 ^ 64 := by rw [← pow256_8']; exact readLE_lt _ _ _
  simpa [Nat.mod_eq_of_lt hlt] using hro.bcast64_zmmEven32 hoff hv

private theorem rodata_bcast64_hi32mask {m : Memory} (hro : RodataLoaded m) :
    ExecEVEX.repl 64 512 (m.readLE (roBase + 880) 8) % 2 ^ 512 =
      ExecEVEX.repl 64 512 0xFFFFFFFF00000000 := by
  have hlt : m.readLE (roBase + 880) 8 < 2 ^ 64 := by rw [← pow256_8']; exact readLE_lt _ _ _
  simpa [Nat.mod_eq_of_lt hlt] using zmmHi32Mask_of_rodata hro

/-! ## Named scalar inverse-NTT layers and slice/chunk algebra -/

def invL7 (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarInvLayer 1 (fun b => mlDsaNegZetaStd (255 - b)) (fun b => mlDsaNegZetaBar (255 - b)) f
def invL6 (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarInvLayer 2 (fun b => mlDsaNegZetaStd (127 - b)) (fun b => mlDsaNegZetaBar (127 - b)) (invL7 f)
def invL5 (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarInvLayer 4 (fun b => mlDsaNegZetaStd (63 - b)) (fun b => mlDsaNegZetaBar (63 - b)) (invL6 f)
def invL4 (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarInvLayer 8 (fun b => mlDsaNegZetaStd (31 - b)) (fun b => mlDsaNegZetaBar (31 - b)) (invL5 f)
def invL3 (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarInvLayer 16 (fun b => mlDsaNegZetaStd (15 - b)) (fun b => mlDsaNegZetaBar (15 - b)) (invL4 f)
def invL2 (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarInvLayer 32 (fun b => mlDsaNegZetaStd (7 - b)) (fun b => mlDsaNegZetaBar (7 - b)) (invL3 f)
def invL1 (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarInvLayer 64 (fun b => mlDsaNegZetaStd (3 - b)) (fun b => mlDsaNegZetaBar (3 - b)) (invL2 f)
def invL0 (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarInvLayer 128 (fun _ => mlDsaScalingLast) (fun _ => mlDsaScalingLastBar) (invL1 f)

private theorem scalarInvLayer_shift32 {len S : Nat} (hS : 2 * len * S = 32)
    (z zb g : Nat → BitVec 32) (p i : Nat) (hi : i < 32) :
    scalarInvLayer len z zb g (32 * p + i) =
      scalarInvLayer len (fun b => z (S * p + b)) (fun b => zb (S * p + b))
        (fun k => g (32 * p + k)) i := by
  unfold scalarInvLayer
  have hpos : 0 < 2 * len := by
    cases h : 2 * len with
    | zero => rw [h, Nat.zero_mul] at hS; cases hS
    | succ _ => exact Nat.succ_pos _
  have hmul : 32 * p = (2 * len) * (S * p) := by rw [← hS, Nat.mul_assoc]
  have hdiv : (32 * p + i) / (2 * len) = S * p + i / (2 * len) := by
    rw [hmul, Nat.mul_add_div hpos]
  have hmod : (32 * p + i) % (2 * len) = i % (2 * len) := by
    rw [hmul, Nat.mul_add_mod]
  simp only [hdiv, hmod]
  split
  · rw [show 32 * p + i + len = 32 * p + (i + len) by omega]
  · rename_i hge
    have hle : len ≤ i := by
      have := Nat.mod_le i (2 * len); omega
    rw [show 32 * p + i - len = 32 * p + (i - len) by omega]

private theorem scalarInvLayer_congr_slice {len : Nat} (hlen : 0 < len) (h32 : 2 * len ∣ 32)
    (z zb g1 g2 : Nat → BitVec 32) (hg : ∀ k < 32, g1 k = g2 k) :
    ∀ i < 32, scalarInvLayer len z zb g1 i = scalarInvLayer len z zb g2 i := by
  intro i hi
  unfold scalarInvLayer
  dsimp only
  split
  · rename_i hlt
    have hi2 : i + len < 32 := by
      obtain ⟨S, hS⟩ := h32
      have hq : i / (2 * len) + 1 ≤ S := by
        have := Nat.div_lt_of_lt_mul (by rw [← hS]; exact hi : i < 2 * len * S)
        omega
      have hmul : (2 * len) * (i / (2 * len) + 1) ≤ (2 * len) * S := Nat.mul_le_mul_left _ hq
      rw [Nat.mul_add, Nat.mul_one, ← hS] at hmul
      have hdecomp := Nat.div_add_mod i (2 * len)
      omega
    rw [hg i hi, hg (i + len) hi2]
  · rename_i hge
    have hle : len ≤ i := by have := Nat.mod_le i (2 * len); omega
    rw [hg (i - len) (by omega), hg i hi]

private theorem invL4_slice32 (f : Nat → BitVec 32) (p : Nat) :
    let g := scalarInvLayer 8 (fun b => mlDsaNegZetaStd (31 - (2 * p + b))) (fun b => mlDsaNegZetaBar (31 - (2 * p + b)))
      (scalarInvLayer 4 (fun b => mlDsaNegZetaStd (63 - (4 * p + b))) (fun b => mlDsaNegZetaBar (63 - (4 * p + b)))
        (scalarInvLayer 2 (fun b => mlDsaNegZetaStd (127 - (8 * p + b))) (fun b => mlDsaNegZetaBar (127 - (8 * p + b)))
          (scalarInvLayer 1 (fun b => mlDsaNegZetaStd (255 - (16 * p + b))) (fun b => mlDsaNegZetaBar (255 - (16 * p + b)))
            (fun k => f (32 * p + k)))))
    ∀ i < 32, g i = invL4 f (32 * p + i) := by
  intro g i hi
  have h7 : ∀ k < 32, invL7 f (32 * p + k) =
      scalarInvLayer 1 (fun b => mlDsaNegZetaStd (255 - (16 * p + b)))
        (fun b => mlDsaNegZetaBar (255 - (16 * p + b))) (fun k => f (32 * p + k)) k :=
    fun k hk => scalarInvLayer_shift32 (S := 16) (by decide) _ _ f p k hk
  have h6 : ∀ k < 32, invL6 f (32 * p + k) =
      scalarInvLayer 2 (fun b => mlDsaNegZetaStd (127 - (8 * p + b)))
        (fun b => mlDsaNegZetaBar (127 - (8 * p + b)))
        (scalarInvLayer 1 (fun b => mlDsaNegZetaStd (255 - (16 * p + b)))
          (fun b => mlDsaNegZetaBar (255 - (16 * p + b))) (fun k => f (32 * p + k))) k := fun k hk => by
    rw [invL6, scalarInvLayer_shift32 (S := 8) (by decide) _ _ (invL7 f) p k hk]
    exact scalarInvLayer_congr_slice (by decide) (by decide) _ _ _ _ h7 k hk
  have h5 : ∀ k < 32, invL5 f (32 * p + k) =
      scalarInvLayer 4 (fun b => mlDsaNegZetaStd (63 - (4 * p + b)))
        (fun b => mlDsaNegZetaBar (63 - (4 * p + b)))
        (scalarInvLayer 2 (fun b => mlDsaNegZetaStd (127 - (8 * p + b)))
          (fun b => mlDsaNegZetaBar (127 - (8 * p + b)))
          (scalarInvLayer 1 (fun b => mlDsaNegZetaStd (255 - (16 * p + b)))
            (fun b => mlDsaNegZetaBar (255 - (16 * p + b))) (fun k => f (32 * p + k)))) k := fun k hk => by
    rw [invL5, scalarInvLayer_shift32 (S := 4) (by decide) _ _ (invL6 f) p k hk]
    exact scalarInvLayer_congr_slice (by decide) (by decide) _ _ _ _ h6 k hk
  have h4 : invL4 f (32 * p + i) = g i := by
    rw [invL4, scalarInvLayer_shift32 (S := 2) (by decide) _ _ (invL5 f) p i hi]
    exact scalarInvLayer_congr_slice (by decide) (by decide) _ _ _ _ h5 i hi
  exact h4.symm

/-! ## Section 1: Prologue, copy-in, and Loop 1 constant setup (44 steps) -/

def invNttPrologueTrace (Pin SP : Nat) : List StepObs :=
  let F := invNttFrame SP
  [
    { rip := baseInvNtt + 0,   mem := [.write (SP - 8) 8] },
    { rip := baseInvNtt + 1,   mem := [] },
    { rip := baseInvNtt + 4,   mem := [] },
    { rip := baseInvNtt + 8,   mem := [] },
    { rip := baseInvNtt + 15,  mem := [.read (Pin + 0) 64] },
    { rip := baseInvNtt + 21,  mem := [.read (Pin + 64) 64] },
    { rip := baseInvNtt + 28,  mem := [.read (Pin + 128) 64] },
    { rip := baseInvNtt + 35,  mem := [.read (Pin + 192) 64] },
    { rip := baseInvNtt + 42,  mem := [.read (Pin + 256) 64] },
    { rip := baseInvNtt + 49,  mem := [.read (Pin + 320) 64] },
    { rip := baseInvNtt + 56,  mem := [.read (Pin + 384) 64] },
    { rip := baseInvNtt + 63,  mem := [.read (Pin + 448) 64] },
    { rip := baseInvNtt + 70,  mem := [.read (Pin + 512) 64] },
    { rip := baseInvNtt + 77,  mem := [.read (Pin + 576) 64] },
    { rip := baseInvNtt + 84,  mem := [.read (Pin + 640) 64] },
    { rip := baseInvNtt + 91,  mem := [.read (Pin + 704) 64] },
    { rip := baseInvNtt + 98,  mem := [.read (Pin + 768) 64] },
    { rip := baseInvNtt + 105, mem := [.read (Pin + 832) 64] },
    { rip := baseInvNtt + 112, mem := [.read (Pin + 896) 64] },
    { rip := baseInvNtt + 119, mem := [.read (Pin + 960) 64] },
    { rip := baseInvNtt + 126, mem := [.write (F + 0) 64] },
    { rip := baseInvNtt + 133, mem := [.write (F + 64) 64] },
    { rip := baseInvNtt + 141, mem := [.write (F + 128) 64] },
    { rip := baseInvNtt + 149, mem := [.write (F + 192) 64] },
    { rip := baseInvNtt + 157, mem := [.write (F + 256) 64] },
    { rip := baseInvNtt + 165, mem := [.write (F + 320) 64] },
    { rip := baseInvNtt + 173, mem := [.write (F + 384) 64] },
    { rip := baseInvNtt + 181, mem := [.write (F + 448) 64] },
    { rip := baseInvNtt + 189, mem := [.write (F + 512) 64] },
    { rip := baseInvNtt + 197, mem := [.write (F + 576) 64] },
    { rip := baseInvNtt + 205, mem := [.write (F + 640) 64] },
    { rip := baseInvNtt + 213, mem := [.write (F + 704) 64] },
    { rip := baseInvNtt + 221, mem := [.write (F + 768) 64] },
    { rip := baseInvNtt + 229, mem := [.write (F + 832) 64] },
    { rip := baseInvNtt + 237, mem := [.write (F + 896) 64] },
    { rip := baseInvNtt + 245, mem := [.write (F + 960) 64] },
    { rip := baseInvNtt + 253, mem := [] },
    { rip := baseInvNtt + 255, mem := [.read (roBase + 880) 8] },
    { rip := baseInvNtt + 265, mem := [.read (roBase + 60) 4] },
    { rip := baseInvNtt + 275, mem := [.read (roBase + 192) 64] },
    { rip := baseInvNtt + 285, mem := [.read (roBase + 256) 64] },
    { rip := baseInvNtt + 295, mem := [.read (roBase + 320) 64] },
    { rip := baseInvNtt + 305, mem := [.read (roBase + 384) 64] },
    { rip := baseInvNtt + 315, mem := [] }
  ]

private theorem invNtt_prologue
    (s0 : State) (Pin Pout SP : Nat) (f : Nat → BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 baseInvNtt)
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPin_hi : Pin + 1024 ≤ 2 ^ 47)
    (hSP_lo : 1160 ≤ SP)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPin_r : s0.mem.accessible Pin 1024 false = true)
    (hStk_r : s0.mem.accessible (SP - 1160) 1168 false = true)
    (hStk_w : s0.mem.accessible (SP - 1160) 1160 true = true)
    (hro : RodataLoaded s0.mem)
    (hStk_ro : SP ≤ roBase ∨ roBase + roLen ≤ SP - 1160)
    (hStk_Pin : SP ≤ Pin ∨ Pin + 1024 ≤ SP - 8)
    (hf : MemArray32 s0.mem Pin f) :
    let F := invNttFrame SP
    let m1 := s0.mem.writeLE (SP - 8) 8 (s0.regs 5).toNat
    ∃ sP, ExecTo 44 s0 sP (invNttPrologueTrace Pin SP) ∧
      sP.rip = BitVec.ofNat 64 (baseInvNtt + 320) ∧
      sP.regs 4 = BitVec.ofNat 64 F ∧
      sP.regs 5 = BitVec.ofNat 64 (SP - 8) ∧
      sP.regs 6 = BitVec.ofNat 64 Pout ∧
      sP.regs 0 = BitVec.ofNat 64 0 ∧
      (∀ r ∈ ([3, 12, 13, 14, 15] : List Nat), sP.regs r = s0.regs r) ∧
      FrameOnlyMod m1 sP.mem F ∧
      MemArray32 sP.mem F f ∧
      ZmmHi32Mask sP 0 ∧
      Zmm32 sP 1 (fun _ => negQ32) ∧
      Zmm32 sP 2 invPermt2dLo ∧
      Zmm32 sP 3 invPermt2dHi ∧
      Zmm64 sP 4 invPermt2qLo ∧
      Zmm64 sP 5 invPermt2qHi := by
  intro F m1
  obtain ⟨hF_lo, hF_hi, hF_al⟩ := invNttFrame_bounds SP hSP_lo
  -- 0..3: push rbp; mov rbp, rsp; and rsp, -64; sub rsp, 1088
  obtain ⟨s1, ht0, hrip1, hm1, _, hr1_4, hr1_ne, _⟩ := exec_push_reg (by decide) (by decide)
    (show s0.rip = BitVec.ofNat 64 (baseInvNtt + 0) from hrip) (fetch_windowInvNtt 0) decodeInvNtt_0
    hrsp (by omega) (by omega)
    (accessible_sub s0.mem hStk_r (by omega) (by omega))
    (accessible_sub s0.mem hStk_w (by omega) (by omega))
  obtain ⟨s2, ht1, hrip2, hm2, _, hr2_5, hr2_ne, _⟩ := exec_mov64_rr (by decide) (by decide)
    (rip_norm hrip1) (fetch_windowInvNtt 1) decodeInvNtt_1
  obtain ⟨s3, ht2, hrip3, hm3, _, hr3_4, hr3_ne, _⟩ := exec_and64_imm (by decide) (by decide)
    (rip_norm hrip2) (fetch_windowInvNtt 4) decodeInvNtt_2
  obtain ⟨s4, ht3, hrip4, hm4, _, hr4_4, hr4_ne, _⟩ := exec_sub64_imm (by decide) (by decide)
    (rip_norm hrip3) (fetch_windowInvNtt 8) decodeInvNtt_3
  have hs4_mem : s4.mem = m1 := by rw [hm4, hm3, hm2, hm1]
  have hs4_4 : s4.regs 4 = BitVec.ofNat 64 F := by
    rw [hr4_4, hr3_4, hr2_ne 4 (by decide), hr1_4]
    exact bv64_align64_sub1088 SP hSP_lo (by omega)
  have hs4_5 : s4.regs 5 = BitVec.ofNat 64 (SP - 8) := by
    rw [hr4_ne 5 (by decide), hr3_ne 5 (by decide), hr2_5, hr1_4]
  have hs4_6 : s4.regs 6 = BitVec.ofNat 64 Pout := by
    rw [hr4_ne 6 (by decide), hr3_ne 6 (by decide), hr2_ne 6 (by decide), hr1_ne 6 (by decide), hrsi]
  have hs4_7 : s4.regs 7 = BitVec.ofNat 64 Pin := by
    rw [hr4_ne 7 (by decide), hr3_ne 7 (by decide), hr2_ne 7 (by decide), hr1_ne 7 (by decide), hrdi]
  have hs4_cs : ∀ r ∈ ([3, 12, 13, 14, 15] : List Nat), s4.regs r = s0.regs r := by
    intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;>
      rw [hr4_ne _ (by decide), hr3_ne _ (by decide), hr2_ne _ (by decide), hr1_ne _ (by decide)]
  have hPin_acc : ∀ c < 16, m1.accessible (Pin + 64 * c) 64 false = true := fun c hc => by
    rw [accessible_writeLE]; exact accessible_sub s0.mem hPin_r (by omega) (by omega)
  have hf1 : MemArray32 m1 Pin f := hf.of_write_disjoint (by omega)
  have hro1 : RodataLoaded m1 := hro.of_write_disjoint (by omega)
  have hF_acc_r : ∀ c < 16, m1.accessible (F + 64 * c) 64 false = true := fun c hc => by
    rw [accessible_writeLE]; exact accessible_sub s0.mem hStk_r (by omega) (by omega)
  have hF_acc_w : ∀ c < 16, m1.accessible (F + 64 * c) 64 true = true := fun c hc => by
    rw [accessible_writeLE]; exact accessible_sub s0.mem hStk_w (by omega) (by omega)
  -- 4..19: load 16 chunks from Pin into zmm0..zmm15
  obtain ⟨s5,  ht4,  hrip5,  hm5,  hr5,  _, hz5,  hz5_ne⟩  := exec_evex_load64 (by decide) (by decide) (rip_norm hrip4)  (fetch_windowInvNtt 15)  decodeInvNtt_4  (eaNat_reg_disp' s4  _ 7 Pin 0   hs4_7 (by omega)) (by intro h; cases h) (by omega) (by rw [hs4_mem]; exact hPin_acc 0  (by decide))
  obtain ⟨s6,  ht5,  hrip6,  hm6,  hr6,  _, hz6,  hz6_ne⟩  := exec_evex_load64 (by decide) (by decide) (rip_norm hrip5)  (fetch_windowInvNtt 21)  decodeInvNtt_5  (eaNat_reg_disp' s5  _ 7 Pin 64  (by rw [hr5, hs4_7]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm5, hs4_mem]; exact hPin_acc 1  (by decide))
  obtain ⟨s7,  ht6,  hrip7,  hm7,  hr7,  _, hz7,  hz7_ne⟩  := exec_evex_load64 (by decide) (by decide) (rip_norm hrip6)  (fetch_windowInvNtt 28)  decodeInvNtt_6  (eaNat_reg_disp' s6  _ 7 Pin 128 (by rw [hr6, hr5, hs4_7]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm6, hm5, hs4_mem]; exact hPin_acc 2  (by decide))
  obtain ⟨s8,  ht7,  hrip8,  hm8,  hr8,  _, hz8,  hz8_ne⟩  := exec_evex_load64 (by decide) (by decide) (rip_norm hrip7)  (fetch_windowInvNtt 35)  decodeInvNtt_7  (eaNat_reg_disp' s7  _ 7 Pin 192 (by rw [hr7, hr6, hr5, hs4_7]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm7, hm6, hm5, hs4_mem]; exact hPin_acc 3  (by decide))
  obtain ⟨s9,  ht8,  hrip9,  hm9,  hr9,  _, hz9,  hz9_ne⟩  := exec_evex_load64 (by decide) (by decide) (rip_norm hrip8)  (fetch_windowInvNtt 42)  decodeInvNtt_8  (eaNat_reg_disp' s8  _ 7 Pin 256 (by rw [hr8, hr7, hr6, hr5, hs4_7]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm8, hm7, hm6, hm5, hs4_mem]; exact hPin_acc 4  (by decide))
  obtain ⟨s10, ht9,  hrip10, hm10, hr10, _, hz10, hz10_ne⟩ := exec_evex_load64 (by decide) (by decide) (rip_norm hrip9)  (fetch_windowInvNtt 49)  decodeInvNtt_9  (eaNat_reg_disp' s9  _ 7 Pin 320 (by rw [hr9, hr8, hr7, hr6, hr5, hs4_7]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm9, hm8, hm7, hm6, hm5, hs4_mem]; exact hPin_acc 5  (by decide))
  obtain ⟨s11, ht10, hrip11, hm11, hr11, _, hz11, hz11_ne⟩ := exec_evex_load64 (by decide) (by decide) (rip_norm hrip10) (fetch_windowInvNtt 56)  decodeInvNtt_10 (eaNat_reg_disp' s10 _ 7 Pin 384 (by rw [hr10, hr9, hr8, hr7, hr6, hr5, hs4_7]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm10, hm9, hm8, hm7, hm6, hm5, hs4_mem]; exact hPin_acc 6  (by decide))
  obtain ⟨s12, ht11, hrip12, hm12, hr12, _, hz12, hz12_ne⟩ := exec_evex_load64 (by decide) (by decide) (rip_norm hrip11) (fetch_windowInvNtt 63)  decodeInvNtt_11 (eaNat_reg_disp' s11 _ 7 Pin 448 (by rw [hr11, hr10, hr9, hr8, hr7, hr6, hr5, hs4_7]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm11, hm10, hm9, hm8, hm7, hm6, hm5, hs4_mem]; exact hPin_acc 7  (by decide))
  have hs12_mem : s12.mem = m1 := by rw [hm12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hs4_mem]
  have hs12_regs : s12.regs = s4.regs := by rw [hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5]
  obtain ⟨s13, ht12, hrip13, hm13, hr13, _, hz13, hz13_ne⟩ := exec_evex_load64 (by decide) (by decide) (rip_norm hrip12) (fetch_windowInvNtt 70)  decodeInvNtt_12 (eaNat_reg_disp' s12 _ 7 Pin 512 (by rw [hs12_regs, hs4_7]) (by omega)) (by intro h; cases h) (by omega) (by rw [hs12_mem]; exact hPin_acc 8  (by decide))
  obtain ⟨s14, ht13, hrip14, hm14, hr14, _, hz14, hz14_ne⟩ := exec_evex_load64 (by decide) (by decide) (rip_norm hrip13) (fetch_windowInvNtt 77)  decodeInvNtt_13 (eaNat_reg_disp' s13 _ 7 Pin 576 (by rw [hr13, hs12_regs, hs4_7]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm13, hs12_mem]; exact hPin_acc 9  (by decide))
  obtain ⟨s15, ht14, hrip15, hm15, hr15, _, hz15, hz15_ne⟩ := exec_evex_load64 (by decide) (by decide) (rip_norm hrip14) (fetch_windowInvNtt 84)  decodeInvNtt_14 (eaNat_reg_disp' s14 _ 7 Pin 640 (by rw [hr14, hr13, hs12_regs, hs4_7]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm14, hm13, hs12_mem]; exact hPin_acc 10 (by decide))
  obtain ⟨s16, ht15, hrip16, hm16, hr16, _, hz16, hz16_ne⟩ := exec_evex_load64 (by decide) (by decide) (rip_norm hrip15) (fetch_windowInvNtt 91)  decodeInvNtt_15 (eaNat_reg_disp' s15 _ 7 Pin 704 (by rw [hr15, hr14, hr13, hs12_regs, hs4_7]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm15, hm14, hm13, hs12_mem]; exact hPin_acc 11 (by decide))
  obtain ⟨s17, ht16, hrip17, hm17, hr17, _, hz17, hz17_ne⟩ := exec_evex_load64 (by decide) (by decide) (rip_norm hrip16) (fetch_windowInvNtt 98)  decodeInvNtt_16 (eaNat_reg_disp' s16 _ 7 Pin 768 (by rw [hr16, hr15, hr14, hr13, hs12_regs, hs4_7]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm16, hm15, hm14, hm13, hs12_mem]; exact hPin_acc 12 (by decide))
  obtain ⟨s18, ht17, hrip18, hm18, hr18, _, hz18, hz18_ne⟩ := exec_evex_load64 (by decide) (by decide) (rip_norm hrip17) (fetch_windowInvNtt 105) decodeInvNtt_17 (eaNat_reg_disp' s17 _ 7 Pin 832 (by rw [hr17, hr16, hr15, hr14, hr13, hs12_regs, hs4_7]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm17, hm16, hm15, hm14, hm13, hs12_mem]; exact hPin_acc 13 (by decide))
  obtain ⟨s19, ht18, hrip19, hm19, hr19, _, hz19, hz19_ne⟩ := exec_evex_load64 (by decide) (by decide) (rip_norm hrip18) (fetch_windowInvNtt 112) decodeInvNtt_18 (eaNat_reg_disp' s18 _ 7 Pin 896 (by rw [hr18, hr17, hr16, hr15, hr14, hr13, hs12_regs, hs4_7]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm18, hm17, hm16, hm15, hm14, hm13, hs12_mem]; exact hPin_acc 14 (by decide))
  obtain ⟨s20, ht19, hrip20, hm20, hr20, _, hz20, hz20_ne⟩ := exec_evex_load64 (by decide) (by decide) (rip_norm hrip19) (fetch_windowInvNtt 119) decodeInvNtt_19 (eaNat_reg_disp' s19 _ 7 Pin 960 (by rw [hr19, hr18, hr17, hr16, hr15, hr14, hr13, hs12_regs, hs4_7]) (by omega)) (by intro h; cases h) (by omega) (by rw [hm19, hm18, hm17, hm16, hm15, hm14, hm13, hs12_mem]; exact hPin_acc 15 (by decide))
  have hs20_mem : s20.mem = m1 := by rw [hm20, hm19, hm18, hm17, hm16, hm15, hm14, hm13, hs12_mem]
  have hs20_regs : s20.regs = s4.regs := by rw [hr20, hr19, hr18, hr17, hr16, hr15, hr14, hr13, hs12_regs]
  have hz20_all : ∀ c < 16, Zmm32 s20 c (fun j => f (16 * c + j)) := by
    have hlow : ∀ c < 8, s12.zmm c = m1.readLE (Pin + 64 * c) 64 % 2 ^ 512 := by
      intro c hc
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hz12_ne 0 (by decide), hz11_ne 0 (by decide), hz10_ne 0 (by decide), hz9_ne 0 (by decide), hz8_ne 0 (by decide), hz7_ne 0 (by decide), hz6_ne 0 (by decide), hz5, hs4_mem]
      · rw [hz12_ne 1 (by decide), hz11_ne 1 (by decide), hz10_ne 1 (by decide), hz9_ne 1 (by decide), hz8_ne 1 (by decide), hz7_ne 1 (by decide), hz6, hm5, hs4_mem]
      · rw [hz12_ne 2 (by decide), hz11_ne 2 (by decide), hz10_ne 2 (by decide), hz9_ne 2 (by decide), hz8_ne 2 (by decide), hz7, hm6, hm5, hs4_mem]
      · rw [hz12_ne 3 (by decide), hz11_ne 3 (by decide), hz10_ne 3 (by decide), hz9_ne 3 (by decide), hz8, hm7, hm6, hm5, hs4_mem]
      · rw [hz12_ne 4 (by decide), hz11_ne 4 (by decide), hz10_ne 4 (by decide), hz9, hm8, hm7, hm6, hm5, hs4_mem]
      · rw [hz12_ne 5 (by decide), hz11_ne 5 (by decide), hz10, hm9, hm8, hm7, hm6, hm5, hs4_mem]
      · rw [hz12_ne 6 (by decide), hz11, hm10, hm9, hm8, hm7, hm6, hm5, hs4_mem]
      · rw [hz12, hm11, hm10, hm9, hm8, hm7, hm6, hm5, hs4_mem]
    intro c hc
    have hval : s20.zmm c = m1.readLE (Pin + 64 * c) 64 % 2 ^ 512 := by
      by_cases hlt8 : c < 8
      · rw [hz20_ne c (by omega), hz19_ne c (by omega), hz18_ne c (by omega), hz17_ne c (by omega),
            hz16_ne c (by omega), hz15_ne c (by omega), hz14_ne c (by omega), hz13_ne c (by omega)]
        exact hlow c hlt8
      · rcases (show c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hz20_ne 8 (by decide), hz19_ne 8 (by decide), hz18_ne 8 (by decide), hz17_ne 8 (by decide), hz16_ne 8 (by decide), hz15_ne 8 (by decide), hz14_ne 8 (by decide), hz13, hs12_mem]
        · rw [hz20_ne 9 (by decide), hz19_ne 9 (by decide), hz18_ne 9 (by decide), hz17_ne 9 (by decide), hz16_ne 9 (by decide), hz15_ne 9 (by decide), hz14, hm13, hs12_mem]
        · rw [hz20_ne 10 (by decide), hz19_ne 10 (by decide), hz18_ne 10 (by decide), hz17_ne 10 (by decide), hz16_ne 10 (by decide), hz15, hm14, hm13, hs12_mem]
        · rw [hz20_ne 11 (by decide), hz19_ne 11 (by decide), hz18_ne 11 (by decide), hz17_ne 11 (by decide), hz16, hm15, hm14, hm13, hs12_mem]
        · rw [hz20_ne 12 (by decide), hz19_ne 12 (by decide), hz18_ne 12 (by decide), hz17, hm16, hm15, hm14, hm13, hs12_mem]
        · rw [hz20_ne 13 (by decide), hz19_ne 13 (by decide), hz18, hm17, hm16, hm15, hm14, hm13, hs12_mem]
        · rw [hz20_ne 14 (by decide), hz19, hm18, hm17, hm16, hm15, hm14, hm13, hs12_mem]
        · rw [hz20, hm19, hm18, hm17, hm16, hm15, hm14, hm13, hs12_mem]
    intro j hj; rw [hval]; exact zmm32_of_load64 (hf1 c hc) j hj
  -- 20..35: store zmm0..zmm15 to [F + 64*c]
  have hfom20 : FrameOnlyMod m1 s20.mem F := by rw [hs20_mem]; exact FrameOnlyMod.refl _ _
  obtain ⟨s21, ht20, hrip21, hm21, hr21, _, hz21⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip20) (fetch_windowInvNtt 126) decodeInvNtt_20 (eaNat_reg_disp' s20 _ 4 F 0   (by rw [hs20_regs, hs4_4]) (by omega)) (by intro _; omega) (by omega) (by rw [hfom20.1]; exact hF_acc_r 0  (by decide)) (by rw [hfom20.1]; exact hF_acc_w 0  (by decide))
  have hfom21 : FrameOnlyMod m1 s21.mem F := by rw [hm21]; exact hfom20.writeChunk (c := 0) (by decide)
  obtain ⟨s22, ht21, hrip22, hm22, hr22, _, hz22⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip21) (fetch_windowInvNtt 133) decodeInvNtt_21 (eaNat_reg_disp' s21 _ 4 F 64  (by rw [hr21, hs20_regs, hs4_4]) (by omega)) (by intro _; omega) (by omega) (by rw [hfom21.1]; exact hF_acc_r 1  (by decide)) (by rw [hfom21.1]; exact hF_acc_w 1  (by decide))
  have hfom22 : FrameOnlyMod m1 s22.mem F := by rw [hm22]; exact hfom21.writeChunk (c := 1) (by decide)
  obtain ⟨s23, ht22, hrip23, hm23, hr23, _, hz23⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip22) (fetch_windowInvNtt 141) decodeInvNtt_22 (eaNat_reg_disp' s22 _ 4 F 128 (by rw [hr22, hr21, hs20_regs, hs4_4]) (by omega)) (by intro _; omega) (by omega) (by rw [hfom22.1]; exact hF_acc_r 2  (by decide)) (by rw [hfom22.1]; exact hF_acc_w 2  (by decide))
  have hfom23 : FrameOnlyMod m1 s23.mem F := by rw [hm23]; exact hfom22.writeChunk (c := 2) (by decide)
  obtain ⟨s24, ht23, hrip24, hm24, hr24, _, hz24⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip23) (fetch_windowInvNtt 149) decodeInvNtt_23 (eaNat_reg_disp' s23 _ 4 F 192 (by rw [hr23, hr22, hr21, hs20_regs, hs4_4]) (by omega)) (by intro _; omega) (by omega) (by rw [hfom23.1]; exact hF_acc_r 3  (by decide)) (by rw [hfom23.1]; exact hF_acc_w 3  (by decide))
  have hfom24 : FrameOnlyMod m1 s24.mem F := by rw [hm24]; exact hfom23.writeChunk (c := 3) (by decide)
  obtain ⟨s25, ht24, hrip25, hm25, hr25, _, hz25⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip24) (fetch_windowInvNtt 157) decodeInvNtt_24 (eaNat_reg_disp' s24 _ 4 F 256 (by rw [hr24, hr23, hr22, hr21, hs20_regs, hs4_4]) (by omega)) (by intro _; omega) (by omega) (by rw [hfom24.1]; exact hF_acc_r 4  (by decide)) (by rw [hfom24.1]; exact hF_acc_w 4  (by decide))
  have hfom25 : FrameOnlyMod m1 s25.mem F := by rw [hm25]; exact hfom24.writeChunk (c := 4) (by decide)
  obtain ⟨s26, ht25, hrip26, hm26, hr26, _, hz26⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip25) (fetch_windowInvNtt 165) decodeInvNtt_25 (eaNat_reg_disp' s25 _ 4 F 320 (by rw [hr25, hr24, hr23, hr22, hr21, hs20_regs, hs4_4]) (by omega)) (by intro _; omega) (by omega) (by rw [hfom25.1]; exact hF_acc_r 5  (by decide)) (by rw [hfom25.1]; exact hF_acc_w 5  (by decide))
  have hfom26 : FrameOnlyMod m1 s26.mem F := by rw [hm26]; exact hfom25.writeChunk (c := 5) (by decide)
  obtain ⟨s27, ht26, hrip27, hm27, hr27, _, hz27⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip26) (fetch_windowInvNtt 173) decodeInvNtt_26 (eaNat_reg_disp' s26 _ 4 F 384 (by rw [hr26, hr25, hr24, hr23, hr22, hr21, hs20_regs, hs4_4]) (by omega)) (by intro _; omega) (by omega) (by rw [hfom26.1]; exact hF_acc_r 6  (by decide)) (by rw [hfom26.1]; exact hF_acc_w 6  (by decide))
  have hfom27 : FrameOnlyMod m1 s27.mem F := by rw [hm27]; exact hfom26.writeChunk (c := 6) (by decide)
  obtain ⟨s28, ht27, hrip28, hm28, hr28, _, hz28⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip27) (fetch_windowInvNtt 181) decodeInvNtt_27 (eaNat_reg_disp' s27 _ 4 F 448 (by rw [hr27, hr26, hr25, hr24, hr23, hr22, hr21, hs20_regs, hs4_4]) (by omega)) (by intro _; omega) (by omega) (by rw [hfom27.1]; exact hF_acc_r 7  (by decide)) (by rw [hfom27.1]; exact hF_acc_w 7  (by decide))
  have hfom28 : FrameOnlyMod m1 s28.mem F := by rw [hm28]; exact hfom27.writeChunk (c := 7) (by decide)
  have hs28_regs : s28.regs = s4.regs := by rw [hr28, hr27, hr26, hr25, hr24, hr23, hr22, hr21, hs20_regs]
  have hs28_zmm : ∀ m, s28.zmm m = s20.zmm m := fun m => by rw [hz28, hz27, hz26, hz25, hz24, hz23, hz22, hz21]
  obtain ⟨s29, ht28, hrip29, hm29, hr29, _, hz29⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip28) (fetch_windowInvNtt 189) decodeInvNtt_28 (eaNat_reg_disp' s28 _ 4 F 512 (by rw [hs28_regs, hs4_4]) (by omega)) (by intro _; omega) (by omega) (by rw [hfom28.1]; exact hF_acc_r 8  (by decide)) (by rw [hfom28.1]; exact hF_acc_w 8  (by decide))
  have hfom29 : FrameOnlyMod m1 s29.mem F := by rw [hm29]; exact hfom28.writeChunk (c := 8) (by decide)
  obtain ⟨s30, ht29, hrip30, hm30, hr30, _, hz30⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip29) (fetch_windowInvNtt 197) decodeInvNtt_29 (eaNat_reg_disp' s29 _ 4 F 576 (by rw [hr29, hs28_regs, hs4_4]) (by omega)) (by intro _; omega) (by omega) (by rw [hfom29.1]; exact hF_acc_r 9  (by decide)) (by rw [hfom29.1]; exact hF_acc_w 9  (by decide))
  have hfom30 : FrameOnlyMod m1 s30.mem F := by rw [hm30]; exact hfom29.writeChunk (c := 9) (by decide)
  obtain ⟨s31, ht30, hrip31, hm31, hr31, _, hz31⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip30) (fetch_windowInvNtt 205) decodeInvNtt_30 (eaNat_reg_disp' s30 _ 4 F 640 (by rw [hr30, hr29, hs28_regs, hs4_4]) (by omega)) (by intro _; omega) (by omega) (by rw [hfom30.1]; exact hF_acc_r 10 (by decide)) (by rw [hfom30.1]; exact hF_acc_w 10 (by decide))
  have hfom31 : FrameOnlyMod m1 s31.mem F := by rw [hm31]; exact hfom30.writeChunk (c := 10) (by decide)
  obtain ⟨s32, ht31, hrip32, hm32, hr32, _, hz32⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip31) (fetch_windowInvNtt 213) decodeInvNtt_31 (eaNat_reg_disp' s31 _ 4 F 704 (by rw [hr31, hr30, hr29, hs28_regs, hs4_4]) (by omega)) (by intro _; omega) (by omega) (by rw [hfom31.1]; exact hF_acc_r 11 (by decide)) (by rw [hfom31.1]; exact hF_acc_w 11 (by decide))
  have hfom32 : FrameOnlyMod m1 s32.mem F := by rw [hm32]; exact hfom31.writeChunk (c := 11) (by decide)
  obtain ⟨s33, ht32, hrip33, hm33, hr33, _, hz33⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip32) (fetch_windowInvNtt 221) decodeInvNtt_32 (eaNat_reg_disp' s32 _ 4 F 768 (by rw [hr32, hr31, hr30, hr29, hs28_regs, hs4_4]) (by omega)) (by intro _; omega) (by omega) (by rw [hfom32.1]; exact hF_acc_r 12 (by decide)) (by rw [hfom32.1]; exact hF_acc_w 12 (by decide))
  have hfom33 : FrameOnlyMod m1 s33.mem F := by rw [hm33]; exact hfom32.writeChunk (c := 12) (by decide)
  obtain ⟨s34, ht33, hrip34, hm34, hr34, _, hz34⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip33) (fetch_windowInvNtt 229) decodeInvNtt_33 (eaNat_reg_disp' s33 _ 4 F 832 (by rw [hr33, hr32, hr31, hr30, hr29, hs28_regs, hs4_4]) (by omega)) (by intro _; omega) (by omega) (by rw [hfom33.1]; exact hF_acc_r 13 (by decide)) (by rw [hfom33.1]; exact hF_acc_w 13 (by decide))
  have hfom34 : FrameOnlyMod m1 s34.mem F := by rw [hm34]; exact hfom33.writeChunk (c := 13) (by decide)
  obtain ⟨s35, ht34, hrip35, hm35, hr35, _, hz35⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip34) (fetch_windowInvNtt 237) decodeInvNtt_34 (eaNat_reg_disp' s34 _ 4 F 896 (by rw [hr34, hr33, hr32, hr31, hr30, hr29, hs28_regs, hs4_4]) (by omega)) (by intro _; omega) (by omega) (by rw [hfom34.1]; exact hF_acc_r 14 (by decide)) (by rw [hfom34.1]; exact hF_acc_w 14 (by decide))
  have hfom35 : FrameOnlyMod m1 s35.mem F := by rw [hm35]; exact hfom34.writeChunk (c := 14) (by decide)
  obtain ⟨s36, ht35, hrip36, hm36, hr36, _, hz36⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip35) (fetch_windowInvNtt 245) decodeInvNtt_35 (eaNat_reg_disp' s35 _ 4 F 960 (by rw [hr35, hr34, hr33, hr32, hr31, hr30, hr29, hs28_regs, hs4_4]) (by omega)) (by intro _; omega) (by omega) (by rw [hfom35.1]; exact hF_acc_r 15 (by decide)) (by rw [hfom35.1]; exact hF_acc_w 15 (by decide))
  have hfom36 : FrameOnlyMod m1 s36.mem F := by rw [hm36]; exact hfom35.writeChunk (c := 15) (by decide)
  have hs36_regs : s36.regs = s4.regs := by rw [hr36, hr35, hr34, hr33, hr32, hr31, hr30, hr29, hs28_regs]
  -- MemArray32 s36.mem F f
  have hArr36 : MemArray32 s36.mem F f := by
    have hlow : ∀ c < 8, MemChunk32 s28.mem F c (fun j => f (16 * c + j)) := by
      have step : ∀ {m : Memory} {c k v : Nat} {g : Nat → BitVec 32},
          c ≠ k → MemChunk32 m F c g → MemChunk32 (m.writeLE (F + 64 * k) 64 v) F c g :=
        fun hne hm => memChunk32_of_write_disjoint (by omega) hm
      have hc0 : MemChunk32 s21.mem F 0 (fun j => f (16 * 0 + j)) := by
        rw [hm21, show F + 0 = F + 64 * 0 by omega]; exact memChunk32_of_write64 (zmm_lt s20 0) (hz20_all 0 (by decide))
      have hc1 : MemChunk32 s22.mem F 1 (fun j => f (16 * 1 + j)) := by
        rw [hm22, hz21, show F + 64 = F + 64 * 1 by omega]; exact memChunk32_of_write64 (zmm_lt s20 1) (hz20_all 1 (by decide))
      have hc2 : MemChunk32 s23.mem F 2 (fun j => f (16 * 2 + j)) := by
        rw [hm23, hz22, hz21, show F + 128 = F + 64 * 2 by omega]; exact memChunk32_of_write64 (zmm_lt s20 2) (hz20_all 2 (by decide))
      have hc3 : MemChunk32 s24.mem F 3 (fun j => f (16 * 3 + j)) := by
        rw [hm24, hz23, hz22, hz21, show F + 192 = F + 64 * 3 by omega]; exact memChunk32_of_write64 (zmm_lt s20 3) (hz20_all 3 (by decide))
      have hc4 : MemChunk32 s25.mem F 4 (fun j => f (16 * 4 + j)) := by
        rw [hm25, hz24, hz23, hz22, hz21, show F + 256 = F + 64 * 4 by omega]; exact memChunk32_of_write64 (zmm_lt s20 4) (hz20_all 4 (by decide))
      have hc5 : MemChunk32 s26.mem F 5 (fun j => f (16 * 5 + j)) := by
        rw [hm26, hz25, hz24, hz23, hz22, hz21, show F + 320 = F + 64 * 5 by omega]; exact memChunk32_of_write64 (zmm_lt s20 5) (hz20_all 5 (by decide))
      have hc6 : MemChunk32 s27.mem F 6 (fun j => f (16 * 6 + j)) := by
        rw [hm27, hz26, hz25, hz24, hz23, hz22, hz21, show F + 384 = F + 64 * 6 by omega]; exact memChunk32_of_write64 (zmm_lt s20 6) (hz20_all 6 (by decide))
      have hc7 : MemChunk32 s28.mem F 7 (fun j => f (16 * 7 + j)) := by
        rw [hm28, hz27, hz26, hz25, hz24, hz23, hz22, hz21, show F + 448 = F + 64 * 7 by omega]; exact memChunk32_of_write64 (zmm_lt s20 7) (hz20_all 7 (by decide))
      intro c hc
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hm28, hm27, hm26, hm25, hm24, hm23, hm22]
        exact memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) hc0
      · rw [hm28, hm27, hm26, hm25, hm24, hm23]
        exact memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) hc1
      · rw [hm28, hm27, hm26, hm25, hm24]
        exact memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) hc2
      · rw [hm28, hm27, hm26, hm25]
        exact memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) hc3
      · rw [hm28, hm27, hm26]
        exact memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) hc4
      · rw [hm28, hm27]
        exact memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) hc5
      · rw [hm28]; exact memChunk32_of_write_disjoint (by omega) hc6
      · exact hc7
    have hc8 : MemChunk32 s29.mem F 8 (fun j => f (16 * 8 + j)) := by
      rw [hm29, hs28_zmm, show F + 512 = F + 64 * 8 by omega]; exact memChunk32_of_write64 (zmm_lt s20 8) (hz20_all 8 (by decide))
    have hc9 : MemChunk32 s30.mem F 9 (fun j => f (16 * 9 + j)) := by
      rw [hm30, hz29, hs28_zmm, show F + 576 = F + 64 * 9 by omega]; exact memChunk32_of_write64 (zmm_lt s20 9) (hz20_all 9 (by decide))
    have hc10 : MemChunk32 s31.mem F 10 (fun j => f (16 * 10 + j)) := by
      rw [hm31, hz30, hz29, hs28_zmm, show F + 640 = F + 64 * 10 by omega]; exact memChunk32_of_write64 (zmm_lt s20 10) (hz20_all 10 (by decide))
    have hc11 : MemChunk32 s32.mem F 11 (fun j => f (16 * 11 + j)) := by
      rw [hm32, hz31, hz30, hz29, hs28_zmm, show F + 704 = F + 64 * 11 by omega]; exact memChunk32_of_write64 (zmm_lt s20 11) (hz20_all 11 (by decide))
    have hc12 : MemChunk32 s33.mem F 12 (fun j => f (16 * 12 + j)) := by
      rw [hm33, hz32, hz31, hz30, hz29, hs28_zmm, show F + 768 = F + 64 * 12 by omega]; exact memChunk32_of_write64 (zmm_lt s20 12) (hz20_all 12 (by decide))
    have hc13 : MemChunk32 s34.mem F 13 (fun j => f (16 * 13 + j)) := by
      rw [hm34, hz33, hz32, hz31, hz30, hz29, hs28_zmm, show F + 832 = F + 64 * 13 by omega]; exact memChunk32_of_write64 (zmm_lt s20 13) (hz20_all 13 (by decide))
    have hc14 : MemChunk32 s35.mem F 14 (fun j => f (16 * 14 + j)) := by
      rw [hm35, hz34, hz33, hz32, hz31, hz30, hz29, hs28_zmm, show F + 896 = F + 64 * 14 by omega]; exact memChunk32_of_write64 (zmm_lt s20 14) (hz20_all 14 (by decide))
    have hc15 : MemChunk32 s36.mem F 15 (fun j => f (16 * 15 + j)) := by
      rw [hm36, hz35, hz34, hz33, hz32, hz31, hz30, hz29, hs28_zmm, show F + 960 = F + 64 * 15 by omega]; exact memChunk32_of_write64 (zmm_lt s20 15) (hz20_all 15 (by decide))
    intro c hc
    by_cases hlt8 : c < 8
    · rw [hm36, hm35, hm34, hm33, hm32, hm31, hm30, hm29]
      exact memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
        memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
        memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
        memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) (hlow c hlt8)
    · rcases (show c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hm36, hm35, hm34, hm33, hm32, hm31, hm30]
        exact memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) hc8
      · rw [hm36, hm35, hm34, hm33, hm32, hm31]
        exact memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) hc9
      · rw [hm36, hm35, hm34, hm33, hm32]
        exact memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) hc10
      · rw [hm36, hm35, hm34, hm33]
        exact memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) hc11
      · rw [hm36, hm35, hm34]
        exact memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) <|
          memChunk32_of_write_disjoint (by omega) hc12
      · rw [hm36, hm35]
        exact memChunk32_of_write_disjoint (by omega) <| memChunk32_of_write_disjoint (by omega) hc13
      · rw [hm36]; exact memChunk32_of_write_disjoint (by omega) hc14
      · exact hc15
  -- 36..43: xor eax,eax; load zmm0..zmm5 constants; nop
  have hro36 : RodataLoaded s36.mem := hfom36.rodata hro1 (by omega)
  obtain ⟨s37, ht36, hrip37, hm37, _, hr37_0, hr37_ne, _⟩ := exec_xor32_self (by decide) (by decide)
    (rip_norm hrip36) (fetch_windowInvNtt 253) decodeInvNtt_36
  obtain ⟨s38, ht37, hrip38, hm38, hr38, _, hz38, hz38_ne⟩ := exec_evex_bcast_mem (by decide) (by decide)
    (rip_norm hrip37) (fetch_windowInvNtt 255) decodeInvNtt_37
    (eaNat_rip s37 _ _ (roBase + 880) (by decide)) (by decide) (by rw [hm37]; exact hro36.accessible (by decide))
  obtain ⟨s39, ht38, hrip39, hm39, hr39, _, hz39, hz39_ne⟩ := exec_evex_bcast_mem (by decide) (by decide)
    (rip_norm hrip38) (fetch_windowInvNtt 265) decodeInvNtt_38
    (eaNat_rip s38 _ _ (roBase + 60) (by decide)) (by decide) (by rw [hm38, hm37]; exact hro36.accessible (by decide))
  obtain ⟨s40, ht39, hrip40, hm40, hr40, _, hz40, hz40_ne⟩ := exec_evex_load64 (by decide) (by decide)
    (rip_norm hrip39) (fetch_windowInvNtt 275) decodeInvNtt_39
    (eaNat_rip s39 _ _ (roBase + 192) (by decide)) (by decide) (by decide) (by rw [hm39, hm38, hm37]; exact hro36.accessible (by decide))
  obtain ⟨s41, ht40, hrip41, hm41, hr41, _, hz41, hz41_ne⟩ := exec_evex_load64 (by decide) (by decide)
    (rip_norm hrip40) (fetch_windowInvNtt 285) decodeInvNtt_40
    (eaNat_rip s40 _ _ (roBase + 256) (by decide)) (by decide) (by decide) (by rw [hm40, hm39, hm38, hm37]; exact hro36.accessible (by decide))
  obtain ⟨s42, ht41, hrip42, hm42, hr42, _, hz42, hz42_ne⟩ := exec_evex_load64 (by decide) (by decide)
    (rip_norm hrip41) (fetch_windowInvNtt 295) decodeInvNtt_41
    (eaNat_rip s41 _ _ (roBase + 320) (by decide)) (by decide) (by decide) (by rw [hm41, hm40, hm39, hm38, hm37]; exact hro36.accessible (by decide))
  obtain ⟨s43, ht42, hrip43, hm43, hr43, _, hz43, hz43_ne⟩ := exec_evex_load64 (by decide) (by decide)
    (rip_norm hrip42) (fetch_windowInvNtt 305) decodeInvNtt_42
    (eaNat_rip s42 _ _ (roBase + 384) (by decide)) (by decide) (by decide) (by rw [hm42, hm41, hm40, hm39, hm38, hm37]; exact hro36.accessible (by decide))
  obtain ⟨s44, ht43, hrip44, hm44, hr44, _, hz44⟩ := exec_nop (by decide) (by decide)
    (rip_norm hrip43) (fetch_windowInvNtt 315) decodeInvNtt_43
  have hs44_mem : s44.mem = s36.mem := by rw [hm44, hm43, hm42, hm41, hm40, hm39, hm38, hm37]
  have hs44_regs : s44.regs = s37.regs := by rw [hr44, hr43, hr42, hr41, hr40, hr39, hr38]
  refine ⟨s44, ?_, rip_norm hrip44, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hA := ht0.trans ht1 |>.trans ht2 |>.trans ht3 |>.trans ht4 |>.trans ht5 |>.trans ht6 |>.trans ht7
      |>.trans ht8 |>.trans ht9 |>.trans ht10 |>.trans ht11 |>.trans ht12 |>.trans ht13 |>.trans ht14 |>.trans ht15
    have hB := ht16.trans ht17 |>.trans ht18 |>.trans ht19 |>.trans ht20 |>.trans ht21 |>.trans ht22 |>.trans ht23
      |>.trans ht24 |>.trans ht25 |>.trans ht26 |>.trans ht27 |>.trans ht28 |>.trans ht29 |>.trans ht30 |>.trans ht31
    have hC := ht32.trans ht33 |>.trans ht34 |>.trans ht35 |>.trans ht36 |>.trans ht37 |>.trans ht38 |>.trans ht39
      |>.trans ht40 |>.trans ht41 |>.trans ht42 |>.trans ht43
    have hAll := hA.trans hB |>.trans hC
    simpa only [invNttPrologueTrace, F, List.cons_append, List.nil_append] using hAll
  · rw [hs44_regs, hr37_ne 4 (by decide), hs36_regs, hs4_4]
  · rw [hs44_regs, hr37_ne 5 (by decide), hs36_regs, hs4_5]
  · rw [hs44_regs, hr37_ne 6 (by decide), hs36_regs, hs4_6]
  · rw [hs44_regs, hr37_0]
  · intro r hr; rw [hs44_regs, hr37_ne r (by simp at hr; omega), hs36_regs]; exact hs4_cs r hr
  · rw [hs44_mem]; exact hfom36
  · rw [hs44_mem]; exact hArr36
  · show s44.zmm 0 = ExecEVEX.repl 64 512 0xFFFFFFFF00000000
    rw [hz44, hz43_ne 0 (by decide), hz42_ne 0 (by decide), hz41_ne 0 (by decide),
        hz40_ne 0 (by decide), hz39_ne 0 (by decide), hz38, hm37]
    exact rodata_bcast64_hi32mask hro36
  · intro j hj
    rw [hz44, hz43_ne 1 (by decide), hz42_ne 1 (by decide), hz41_ne 1 (by decide),
        hz40_ne 1 (by decide), hz39, hm38, hm37]
    exact rodata_bcast32_zmm32 hro36 (by decide) ro_negQ32 j hj
  · intro j hj
    rw [hz44, hz43_ne 2 (by decide), hz42_ne 2 (by decide), hz41_ne 2 (by decide), hz40, hm39, hm38, hm37]
    exact rodata_load64_zmm32 hro36 (by decide) ro_invPermt2dLo j hj
  · intro j hj
    rw [hz44, hz43_ne 3 (by decide), hz42_ne 3 (by decide), hz41, hm40, hm39, hm38, hm37]
    exact rodata_load64_zmm32 hro36 (by decide) ro_invPermt2dHi j hj
  · intro k hk
    rw [hz44, hz43_ne 4 (by decide), hz42, hm41, hm40, hm39, hm38, hm37]
    exact rodata_load64_zmm64 hro36 (by decide) ro_invPermt2qLo k hk
  · intro k hk
    rw [hz44, hz43, hm42, hm41, hm40, hm39, hm38, hm37]
    exact rodata_load64_zmm64 hro36 (by decide) ro_invPermt2qHi k hk

/-! ## Section 2: Loop 1 — Short inverse layers 7, 6, 5, 4 (8 × 64 = 512 steps) -/

def invNttLoop1L7Trace (F p : Nat) : List StepObs := [
  { rip := baseInvNtt + 320, mem := [.read (F + 128 * p) 64] },
  { rip := baseInvNtt + 327, mem := [.read (F + 128 * p + 64) 64] },
  { rip := baseInvNtt + 335, mem := [.read (roBase + 7680 + 64 * p) 64] },
  { rip := baseInvNtt + 345, mem := [.read (roBase + 8704 + 64 * p) 64] },
  { rip := baseInvNtt + 355, mem := [.read (roBase + 9728 + 64 * p) 64] },
  { rip := baseInvNtt + 365, mem := [.read (roBase + 10752 + 64 * p) 64] },
  { rip := baseInvNtt + 375, mem := [] },
  { rip := baseInvNtt + 382, mem := [] },
  { rip := baseInvNtt + 389, mem := [] },
  { rip := baseInvNtt + 395, mem := [] },
  { rip := baseInvNtt + 401, mem := [] },
  { rip := baseInvNtt + 407, mem := [] },
  { rip := baseInvNtt + 414, mem := [] },
  { rip := baseInvNtt + 421, mem := [] },
  { rip := baseInvNtt + 427, mem := [] },
  { rip := baseInvNtt + 434, mem := [] },
  { rip := baseInvNtt + 441, mem := [.read (roBase + 10240 + 64 * p) 64] },
  { rip := baseInvNtt + 451, mem := [] },
  { rip := baseInvNtt + 457, mem := [] }
]

def invNttLoop1L6Trace (p : Nat) : List StepObs := [
  { rip := baseInvNtt + 463, mem := [] },
  { rip := baseInvNtt + 469, mem := [] },
  { rip := baseInvNtt + 475, mem := [] },
  { rip := baseInvNtt + 481, mem := [] },
  { rip := baseInvNtt + 487, mem := [] },
  { rip := baseInvNtt + 493, mem := [] },
  { rip := baseInvNtt + 499, mem := [] },
  { rip := baseInvNtt + 506, mem := [] },
  { rip := baseInvNtt + 512, mem := [] },
  { rip := baseInvNtt + 519, mem := [.read (roBase + 9216 + 64 * p) 64] },
  { rip := baseInvNtt + 529, mem := [] },
  { rip := baseInvNtt + 536, mem := [] },
  { rip := baseInvNtt + 542, mem := [] }
]

def invNttLoop1PartATrace (F p : Nat) : List StepObs :=
  invNttLoop1L7Trace F p ++ invNttLoop1L6Trace p

def invNttLoop1PartBTrace (F p : Nat) : List StepObs := [
  { rip := baseInvNtt + 548, mem := [] },
  { rip := baseInvNtt + 554, mem := [] },
  { rip := baseInvNtt + 560, mem := [] },
  { rip := baseInvNtt + 566, mem := [] },
  { rip := baseInvNtt + 572, mem := [] },
  { rip := baseInvNtt + 578, mem := [] },
  { rip := baseInvNtt + 584, mem := [] },
  { rip := baseInvNtt + 591, mem := [] },
  { rip := baseInvNtt + 597, mem := [] },
  { rip := baseInvNtt + 604, mem := [] },
  { rip := baseInvNtt + 611, mem := [.read (roBase + 8192 + 64 * p) 64] },
  { rip := baseInvNtt + 621, mem := [] },
  { rip := baseInvNtt + 627, mem := [] },
  { rip := baseInvNtt + 633, mem := [] },
  { rip := baseInvNtt + 640, mem := [] },
  { rip := baseInvNtt + 647, mem := [] },
  { rip := baseInvNtt + 653, mem := [] },
  { rip := baseInvNtt + 659, mem := [] },
  { rip := baseInvNtt + 665, mem := [] },
  { rip := baseInvNtt + 672, mem := [] },
  { rip := baseInvNtt + 678, mem := [] },
  { rip := baseInvNtt + 685, mem := [] },
  { rip := baseInvNtt + 692, mem := [.read (roBase + 7168 + 64 * p) 64] },
  { rip := baseInvNtt + 702, mem := [] },
  { rip := baseInvNtt + 708, mem := [] },
  { rip := baseInvNtt + 714, mem := [] },
  { rip := baseInvNtt + 721, mem := [] },
  { rip := baseInvNtt + 728, mem := [.write (F + 128 * p) 64] },
  { rip := baseInvNtt + 735, mem := [.write (F + 128 * p + 64) 64] },
  { rip := baseInvNtt + 743, mem := [] },
  { rip := baseInvNtt + 747, mem := [] },
  { rip := baseInvNtt + 753, mem := [] }
]

def invNttLoop1IterTrace (F p : Nat) : List StepObs :=
  invNttLoop1PartATrace F p ++ invNttLoop1PartBTrace F p

def invNttLoop1Trace (F : Nat) : List StepObs :=
  (List.range 8).flatMap (invNttLoop1IterTrace F)

private theorem invNtt_loop1_l7
    (s : State) (m0 : Memory) (F p : Nat) (f : Nat → BitVec 32)
    (hp : p < 8)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true)
    (hro0 : RodataLoaded m0)
    (hF_ro : F + 1024 ≤ roBase ∨ roBase + roLen ≤ F)
    (hrip : s.rip = BitVec.ofNat 64 (baseInvNtt + 320))
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hr0 : s.regs 0 = BitVec.ofNat 64 (64 * p))
    (hfom : FrameOnlyMod m0 s.mem F)
    (hArr : ∀ c < 16, MemChunk32 s.mem F c (fun j => (if c < 2 * p then invL4 f else f) (16 * c + j)))
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    let fSlice : Nat → BitVec 32 := fun k => f (32 * p + k)
    let a7 := shufps_32F 136 (fun j => fSlice j) (fun j => fSlice (16 + j))
    let b7 := shufps_32F 221 (fun j => fSlice j) (fun j => fSlice (16 + j))
    let lo7 : Nat → BitVec 32 := fun j => a7 j + b7 j
    let hi7 : Nat → BitVec 32 := fun j => shoupMul (a7 j - b7 j)
      (mlDsaNegZetaStd (255 - (16 * p + invZ7Blk j))) (mlDsaNegZetaBar (255 - (16 * p + invZ7Blk j)))
    ∃ s', ExecTo 19 s s' (invNttLoop1L7Trace F p) ∧
      s'.rip = BitVec.ofNat 64 (baseInvNtt + 463) ∧
      s'.mem = s.mem ∧ s'.regs = s.regs ∧
      Zmm32 s' 7 lo7 ∧ Zmm32 s' 6 hi7 ∧
      Zmm32 s' 8 (fun j => mlDsaNegZetaBar (31 - (2 * p + invZ4Blk j))) ∧
      Zmm32 s' 9 (fun j => mlDsaNegZetaBar (63 - (4 * p + invZ5Blk j))) ∧
      Zmm32 s' 10 (fun j => mlDsaNegZetaBar (127 - (8 * p + invZ6Blk j))) ∧
      (∀ m < 6, s'.zmm m = s.zmm m) := by
  intro fSlice a7 b7 lo7 hi7
  let z4b : Nat → BitVec 32 := fun b => mlDsaNegZetaBar (31 - (2 * p + b))
  let z5b : Nat → BitVec 32 := fun b => mlDsaNegZetaBar (63 - (4 * p + b))
  let z6b : Nat → BitVec 32 := fun b => mlDsaNegZetaBar (127 - (8 * p + b))
  let z7 : Nat → BitVec 32 := fun b => mlDsaNegZetaStd (255 - (16 * p + b))
  let z7b : Nat → BitVec 32 := fun b => mlDsaNegZetaBar (255 - (16 * p + b))
  have hro : RodataLoaded s.mem := hfom.rodata hro0 hF_ro
  -- 44..49: load chunk 2p, 2p+1 and z4q, z5q, z6q, z7q
  have hea_lo : eaNat s (BitVec.ofNat 64 (baseInvNtt + 320 + 7))
      { base := some 4, index := some 0, scale := 1, disp := 0, rip := false, fs := false } = F + 128 * p := by
    rw [eaNat_reg_idx_scale_disp s _ 4 0 F (64 * p) 1 0 hr4 hr0 (by decide) (by omega)]; omega
  obtain ⟨s1, ht44, hrip1, hm1, hr1, _, hz1_6, hz1_ne⟩ := exec_evex_load64 (by decide) (by decide)
    hrip (fetch_windowInvNtt 320) decodeInvNtt_44 hea_lo (by intro _; omega) (by omega)
    (by rw [hfom.1]; exact accessible_sub m0 hF_r (by omega) (by omega))
  have hea_hi : eaNat s1 (BitVec.ofNat 64 (baseInvNtt + 327 + 8))
      { base := some 4, index := some 0, scale := 1, disp := 64, rip := false, fs := false } = F + 128 * p + 64 := by
    rw [eaNat_reg_idx_scale_disp s1 _ 4 0 F (64 * p) 1 64 (by rw [hr1, hr4]) (by rw [hr1, hr0]) (by decide) (by omega)]; omega
  obtain ⟨s2, ht45, hrip2, hm2, hr2, _, hz2_7, hz2_ne⟩ := exec_evex_load64 (by decide) (by decide)
    (rip_norm hrip1) (fetch_windowInvNtt 327) decodeInvNtt_45 hea_hi (by intro _; omega) (by omega)
    (by rw [hm1, hfom.1]; exact accessible_sub m0 hF_r (by omega) (by omega))
  have hea_z4q : eaNat s2 (BitVec.ofNat 64 (baseInvNtt + 335 + 10))
      { base := some 0, index := none, scale := 0, disp := 2105216, rip := false, fs := false } = roBase + 7680 + 64 * p := by
    rw [eaNat_reg_disp' s2 _ 0 (64 * p) 2105216 (by rw [hr2, hr1, hr0]) (by omega)]; unfold roBase; omega
  obtain ⟨s3, ht46, hrip3, hm3, hr3, _, hz3_8, hz3_ne⟩ := exec_evex_load64 (by decide) (by decide)
    (rip_norm hrip2) (fetch_windowInvNtt 335) decodeInvNtt_46 hea_z4q (by intro _; unfold roBase; omega) (by unfold roBase; omega)
    (by rw [hm2, hm1, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
  have hea_z5q : eaNat s3 (BitVec.ofNat 64 (baseInvNtt + 345 + 10))
      { base := some 0, index := none, scale := 0, disp := 2106240, rip := false, fs := false } = roBase + 8704 + 64 * p := by
    rw [eaNat_reg_disp' s3 _ 0 (64 * p) 2106240 (by rw [hr3, hr2, hr1, hr0]) (by omega)]; unfold roBase; omega
  obtain ⟨s4, ht47, hrip4, hm4, hr4', _, hz4_9, hz4_ne⟩ := exec_evex_load64 (by decide) (by decide)
    (rip_norm hrip3) (fetch_windowInvNtt 345) decodeInvNtt_47 hea_z5q (by intro _; unfold roBase; omega) (by unfold roBase; omega)
    (by rw [hm3, hm2, hm1, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
  have hea_z6q : eaNat s4 (BitVec.ofNat 64 (baseInvNtt + 355 + 10))
      { base := some 0, index := none, scale := 0, disp := 2107264, rip := false, fs := false } = roBase + 9728 + 64 * p := by
    rw [eaNat_reg_disp' s4 _ 0 (64 * p) 2107264 (by rw [hr4', hr3, hr2, hr1, hr0]) (by omega)]; unfold roBase; omega
  obtain ⟨s5, ht48, hrip5, hm5, hr5, _, hz5_10, hz5_ne⟩ := exec_evex_load64 (by decide) (by decide)
    (rip_norm hrip4) (fetch_windowInvNtt 355) decodeInvNtt_48 hea_z6q (by intro _; unfold roBase; omega) (by unfold roBase; omega)
    (by rw [hm4, hm3, hm2, hm1, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
  have hea_z7q : eaNat s5 (BitVec.ofNat 64 (baseInvNtt + 365 + 10))
      { base := some 0, index := none, scale := 0, disp := 2108288, rip := false, fs := false } = roBase + 10752 + 64 * p := by
    rw [eaNat_reg_disp' s5 _ 0 (64 * p) 2108288 (by rw [hr5, hr4', hr3, hr2, hr1, hr0]) (by omega)]; unfold roBase; omega
  obtain ⟨s6, ht49, hrip6, hm6, hr6, _, hz6_11, hz6_ne⟩ := exec_evex_load64 (by decide) (by decide)
    (rip_norm hrip5) (fetch_windowInvNtt 365) decodeInvNtt_49 hea_z7q (by intro _; unfold roBase; omega) (by unfold roBase; omega)
    (by rw [hm5, hm4, hm3, hm2, hm1, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
  have hs6_mem : s6.mem = s.mem := by rw [hm6, hm5, hm4, hm3, hm2, hm1]
  have hs6_regs : s6.regs = s.regs := by rw [hr6, hr5, hr4', hr3, hr2, hr1]
  have hs6_z05 : ∀ m < 6, s6.zmm m = s.zmm m := fun m hm => by
    rw [hz6_ne m (by omega), hz5_ne m (by omega), hz4_ne m (by omega), hz3_ne m (by omega), hz2_ne m (by omega), hz1_ne m (by omega)]
  have hLo : Zmm32 s6 6 (fun j => fSlice j) := fun j hj => by
    rw [hz6_ne 6 (by decide), hz5_ne 6 (by decide), hz4_ne 6 (by decide), hz3_ne 6 (by decide), hz2_ne 6 (by decide), hz1_6,
        show F + 128 * p = F + 64 * (2 * p) by omega]
    have hc := hArr (2 * p) (by omega)
    simp only [Nat.lt_irrefl, ↓reduceIte] at hc
    simpa [fSlice, show 16 * (2 * p) + j = 32 * p + j by omega] using zmm32_of_load64 hc j hj
  have hHi : Zmm32 s6 7 (fun j => fSlice (16 + j)) := fun j hj => by
    rw [hz6_ne 7 (by decide), hz5_ne 7 (by decide), hz4_ne 7 (by decide), hz3_ne 7 (by decide), hz2_7, hm1,
        show F + 128 * p + 64 = F + 64 * (2 * p + 1) by omega]
    have hc := hArr (2 * p + 1) (by omega)
    simp only [show ¬(2 * p + 1 < 2 * p) by omega, ↓reduceIte] at hc
    simpa [fSlice, show 16 * (2 * p + 1) + j = 32 * p + (16 + j) by omega] using zmm32_of_load64 hc j hj
  have hZ4q : Zmm32 s6 8 (fun j => z4b (invZ4Blk j)) := fun j hj => by
    rw [hz6_ne 8 (by decide), hz5_ne 8 (by decide), hz4_ne 8 (by decide), hz3_8, hm2, hm1, Nat.add_assoc]
    exact rodata_load64_zmm32 hro (off := 7680 + 64 * p) (by unfold roLen; omega) (fun i hi => ro_inv_z4q p hp i hi) j hj
  have hZ5q : Zmm32 s6 9 (fun j => z5b (invZ5Blk j)) := fun j hj => by
    rw [hz6_ne 9 (by decide), hz5_ne 9 (by decide), hz4_9, hm3, hm2, hm1, Nat.add_assoc]
    exact rodata_load64_zmm32 hro (off := 8704 + 64 * p) (by unfold roLen; omega) (fun i hi => ro_inv_z5q p hp i hi) j hj
  have hZ6q : Zmm32 s6 10 (fun j => z6b (invZ6Blk j)) := fun j hj => by
    rw [hz6_ne 10 (by decide), hz5_10, hm4, hm3, hm2, hm1, Nat.add_assoc]
    exact rodata_load64_zmm32 hro (off := 9728 + 64 * p) (by unfold roLen; omega) (fun i hi => ro_inv_z6q p hp i hi) j hj
  have hZ7q : Zmm32 s6 11 (fun j => z7b (invZ7Blk j)) := fun j hj => by
    rw [hz6_11, hm5, hm4, hm3, hm2, hm1, Nat.add_assoc]
    exact rodata_load64_zmm32 hro (off := 10752 + 64 * p) (by unfold roLen; omega) (fun i hi => ro_inv_z7q p hp i hi) j hj
  -- Layer 7 (50..62)
  obtain ⟨s7, ht50, hrip7, hm7, hr7, _, hz7_12, hz7_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip6) (fetch_windowInvNtt 375) decodeInvNtt_50 rfl
  obtain ⟨s8, ht51, hrip8, hm8, hr8, _, hz8_6,  hz8_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip7) (fetch_windowInvNtt 382) decodeInvNtt_51 rfl
  obtain ⟨s9, ht52, hrip9, hm9, hr9, _, hz9_7,  hz9_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip8) (fetch_windowInvNtt 389) decodeInvNtt_52 rfl
  obtain ⟨s10, ht53, hrip10, hm10, hr10, _, hz10_6, hz10_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip9) (fetch_windowInvNtt 395) decodeInvNtt_53 rfl
  have hA7 : Zmm32 s8 12 a7 := fun j hj => by rw [hz8_ne 12 (by decide), hz7_12]; exact lane32_shufps 136 _ _ _ _ _ hLo hHi j hj
  have hB7 : Zmm32 s8 6 b7 := fun j hj => by
    rw [hz8_6]; exact lane32_shufps 221 _ _ _ _ _ (hLo.of_zmm_eq (hz7_ne 6 (by decide))) (hHi.of_zmm_eq (hz7_ne 7 (by decide))) j hj
  have hLo7_10 : Zmm32 s10 7 lo7 := fun j hj => by
    rw [hz10_ne 7 (by decide), hz9_7, lane32_add _ _ _ b7 a7 hB7 hA7 j hj, BitVec.add_comm]
  have hDiff7 : Zmm32 s10 6 (fun j => a7 j - b7 j) := fun j hj => by
    rw [hz10_6]; exact lane32_sub _ _ _ a7 b7 (hA7.of_zmm_eq (hz9_ne 12 (by decide))) (hB7.of_zmm_eq (hz9_ne 6 (by decide))) j hj
  have hs10_z : ∀ m, m ≠ 6 → m ≠ 7 → m ≠ 12 → s10.zmm m = s6.zmm m := fun m h6 h7 h12 => by
    rw [hz10_ne m h6, hz9_ne m h7, hz8_ne m h6, hz7_ne m h12]
  obtain ⟨s15, ht54_58, hrip15, hm15, hr15, _, hE7, hO7, hz15_ne⟩ := exec_shoup_qhat5_vec (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip10)
    (fetch_windowInvNtt 401) decodeInvNtt_54 (fetch_windowInvNtt 407) decodeInvNtt_55
    (fetch_windowInvNtt 414) decodeInvNtt_56 (fetch_windowInvNtt 421) decodeInvNtt_57
    (fetch_windowInvNtt 427) decodeInvNtt_58
    (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hDiff7 (hZ7q.of_zmm_eq (hs10_z 11 (by decide) (by decide) (by decide)))
  obtain ⟨s16, ht59, hrip16, hm16, hr16, _, hz16_12, hz16_ne⟩ := exec_evex_op_rr (by decide) (by decide)
    (rip_norm hrip15) (fetch_windowInvNtt 434) decodeInvNtt_59 rfl
  have hQ7 : Zmm32 s16 12 (fun j => shoupQhat (a7 j - b7 j) (z7b (invZ7Blk j))) := fun j hj => by
    have hHm : s15.zmm 0 = ExecEVEX.repl 64 512 0xFFFFFFFF00000000 := by
      rw [hz15_ne 0 (by decide) (by decide) (by decide) (by decide), hs10_z 0 (by decide) (by decide) (by decide), hs6_z05 0 (by decide)]; exact hz0
    rw [hz16_12, hHm]
    exact lane32_ternlog248_shoupQhat _ _ (fun j => a7 j - b7 j) (fun j => z7b (invZ7Blk j)) (zmm_lt s15 12) (zmm_lt s15 11) hE7 hO7 j hj
  have hs16_mem : s16.mem = s.mem := by rw [hm16, hm15, hm10, hm9, hm8, hm7, hs6_mem]
  have hs16_regs : s16.regs = s.regs := by rw [hr16, hr15, hr10, hr9, hr8, hr7, hs6_regs]
  have hea_z7 : eaNat s16 (BitVec.ofNat 64 (baseInvNtt + 441 + 10))
      { base := some 0, index := none, scale := 0, disp := 2107776, rip := false, fs := false } = roBase + 10240 + 64 * p := by
    rw [eaNat_reg_disp' s16 _ 0 (64 * p) 2107776 (by rw [hs16_regs, hr0]) (by omega)]; unfold roBase; omega
  obtain ⟨s19, ht60_62, hrip19, hm19, hr19, _, hHi7, hz19_ne⟩ := exec_shoup_tail3_mem (by decide)
    (by decide) (by decide) (by decide) (rip_norm hrip16)
    (fetch_windowInvNtt 441) decodeInvNtt_60 (fetch_windowInvNtt 451) decodeInvNtt_61
    (fetch_windowInvNtt 457) decodeInvNtt_62
    hea_z7 (Or.inl rfl) (by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; unfold roBase; omega)
    (by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; rw [hs16_mem, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
    (by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; rw [hs16_mem, Nat.add_assoc]; exact rodata_memZ64 hro (off := 10240 + 64 * p) (by unfold roLen; omega) (fun i hi => ro_inv_z7 p hp i hi))
    (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
    (hDiff7.of_zmm_eq (by rw [hz16_ne 6 (by decide), hz15_ne 6 (by decide) (by decide) (by decide) (by decide)]))
    hQ7
    (hz1.of_zmm_eq (by rw [hz16_ne 1 (by decide), hz15_ne 1 (by decide) (by decide) (by decide) (by decide), hs10_z 1 (by decide) (by decide) (by decide), hs6_z05 1 (by decide)]))
  have hs19_mem : s19.mem = s.mem := by rw [hm19, hs16_mem]
  have hs19_regs : s19.regs = s.regs := by rw [hr19, hs16_regs]
  have hLo7 : Zmm32 s19 7 lo7 := hLo7_10.of_zmm_eq (by
    rw [hz19_ne 7 (by decide) (by decide) (by decide), hz16_ne 7 (by decide), hz15_ne 7 (by decide) (by decide) (by decide) (by decide)])
  have hs19_keep : ∀ m, m < 6 ∨ m = 8 ∨ m = 9 ∨ m = 10 → s19.zmm m = s6.zmm m := fun m hm => by
    rw [hz19_ne m (by omega) (by omega) (by omega), hz16_ne m (by omega),
        hz15_ne m (by omega) (by omega) (by omega) (by omega), hs10_z m (by omega) (by omega) (by omega)]
  refine ⟨s19, ?_, rip_norm hrip19, hs19_mem, hs19_regs, hLo7, hHi7,
    hZ4q.of_zmm_eq (hs19_keep 8 (by omega)), hZ5q.of_zmm_eq (hs19_keep 9 (by omega)),
    hZ6q.of_zmm_eq (hs19_keep 10 (by omega)), fun m hm => by rw [hs19_keep m (by omega), hs6_z05 m hm]⟩
  have hA := ht44.trans ht45 |>.trans ht46 |>.trans ht47 |>.trans ht48 |>.trans ht49
    |>.trans ht50 |>.trans ht51 |>.trans ht52 |>.trans ht53 |>.trans ht54_58 |>.trans ht59 |>.trans ht60_62
  simpa only [invNttLoop1L7Trace, List.cons_append, List.nil_append, ne_eq, not_true_eq_false, ↓reduceIte] using hA

private theorem invNtt_loop1_l6
    (s19 : State) (p : Nat) (lo7 hi7 : Nat → BitVec 32)
    (hp : p < 8)
    (hro : RodataLoaded s19.mem)
    (hrip19 : s19.rip = BitVec.ofNat 64 (baseInvNtt + 463))
    (hr0 : s19.regs 0 = BitVec.ofNat 64 (64 * p))
    (hz0 : ZmmHi32Mask s19 0) (hz1 : Zmm32 s19 1 (fun _ => negQ32))
    (hz2 : Zmm32 s19 2 invPermt2dLo) (hz3 : Zmm32 s19 3 invPermt2dHi)
    (hLo7 : Zmm32 s19 7 lo7) (hHi7 : Zmm32 s19 6 hi7)
    (hZ6q : Zmm32 s19 10 (fun j => mlDsaNegZetaBar (127 - (8 * p + invZ6Blk j)))) :
    let z6 : Nat → BitVec 32 := fun b => mlDsaNegZetaStd (127 - (8 * p + b))
    let z6b : Nat → BitVec 32 := fun b => mlDsaNegZetaBar (127 - (8 * p + b))
    let a6 := permt2d_32F invPermt2dLo lo7 hi7
    let b6 := permt2d_32F invPermt2dHi lo7 hi7
    let lo6 : Nat → BitVec 32 := fun j => a6 j + b6 j
    let hi6 : Nat → BitVec 32 := fun j => shoupMul (a6 j - b6 j) (z6 (invZ6Blk j)) (z6b (invZ6Blk j))
    ∃ s', ExecTo 13 s19 s' (invNttLoop1L6Trace p) ∧
      s'.rip = BitVec.ofNat 64 (baseInvNtt + 548) ∧
      s'.mem = s19.mem ∧ s'.regs = s19.regs ∧
      Zmm32 s' 6 lo6 ∧ Zmm32 s' 7 hi6 ∧
      (∀ m, m < 6 ∨ m = 8 ∨ m = 9 → s'.zmm m = s19.zmm m) := by
  intro z6 z6b a6 b6 lo6 hi6
  have hs19_mem : s19.mem = s19.mem := rfl
  have hs19_regs : s19.regs = s19.regs := rfl
  have hs19_keep : ∀ m, m < 6 ∨ m = 8 ∨ m = 9 ∨ m = 10 → s19.zmm m = s19.zmm m := fun _ _ => rfl
  have hs6_z05 : ∀ m < 6, s19.zmm m = s19.zmm m := fun _ _ => rfl
  obtain ⟨s20, ht63, hrip20, hm20, hr20, _, hz20_11, hz20_ne⟩ := exec_evex_mov_rr (by decide) (by decide) hrip19 (fetch_windowInvNtt 463) decodeInvNtt_63
  obtain ⟨s21, ht64, hrip21, hm21, hr21, _, hz21_11, hz21_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip20) (fetch_windowInvNtt 469) decodeInvNtt_64 rfl
  obtain ⟨s22, ht65, hrip22, hm22, hr22, _, hz22_7,  hz22_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip21) (fetch_windowInvNtt 475) decodeInvNtt_65 rfl
  obtain ⟨s23, ht66, hrip23, hm23, hr23, _, hz23_6,  hz23_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip22) (fetch_windowInvNtt 481) decodeInvNtt_66 rfl
  obtain ⟨s24, ht67, hrip24, hm24, hr24, _, hz24_7,  hz24_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip23) (fetch_windowInvNtt 487) decodeInvNtt_67 rfl
  have hA6 : Zmm32 s22 11 a6 := fun j hj => by
    rw [hz22_ne 11 (by decide), hz21_11]
    exact lane32_permt2d _ _ _ lo7 invPermt2dLo hi7
      (fun i hi => by rw [hz20_11]; exact hLo7 i hi)
      (hz2.of_zmm_eq (by rw [hz20_ne 2 (by decide), hs19_keep 2 (by omega), hs6_z05 2 (by decide)]))
      (hHi7.of_zmm_eq (hz20_ne 6 (by decide))) j hj
  have hB6 : Zmm32 s22 7 b6 := fun j hj => by
    rw [hz22_7]
    exact lane32_permt2d _ _ _ lo7 invPermt2dHi hi7
      (hLo7.of_zmm_eq (by rw [hz21_ne 7 (by decide), hz20_ne 7 (by decide)]))
      (hz3.of_zmm_eq (by rw [hz21_ne 3 (by decide), hz20_ne 3 (by decide), hs19_keep 3 (by omega), hs6_z05 3 (by decide)]))
      (hHi7.of_zmm_eq (by rw [hz21_ne 6 (by decide), hz20_ne 6 (by decide)])) j hj
  have hLo6_24 : Zmm32 s24 6 lo6 := fun j hj => by
    rw [hz24_ne 6 (by decide), hz23_6, lane32_add _ _ _ b6 a6 hB6 hA6 j hj, BitVec.add_comm]
  have hDiff6 : Zmm32 s24 7 (fun j => a6 j - b6 j) := fun j hj => by
    rw [hz24_7]; exact lane32_sub _ _ _ a6 b6 (hA6.of_zmm_eq (hz23_ne 11 (by decide))) (hB6.of_zmm_eq (hz23_ne 7 (by decide))) j hj
  have hs24_keep : ∀ m, m < 6 ∨ m = 8 ∨ m = 9 ∨ m = 10 → s24.zmm m = s19.zmm m := fun m hm => by
    rw [hz24_ne m (by omega), hz23_ne m (by omega), hz22_ne m (by omega), hz21_ne m (by omega), hz20_ne m (by omega), hs19_keep m hm]
  obtain ⟨s28, ht68_71, hrip28, hm28, hr28, _, hE6, hO6, hz28_ne⟩ :=
    exec_shoup_qhat4 (fzb := fun j => z6b (invZ6Blk j)) (by decide)
    (by decide) (by decide) (by decide) (by decide) (rip_norm hrip24)
    (fetch_windowInvNtt 493) decodeInvNtt_68 (fetch_windowInvNtt 499) decodeInvNtt_69
    (fetch_windowInvNtt 506) decodeInvNtt_70 (fetch_windowInvNtt 512) decodeInvNtt_71
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hDiff6 (hZ6q.of_zmm_eq (hs24_keep 10 (by omega))).toEven
    (fun k hk => congrArg z6b (by dsimp only [invZ6Blk]; rw [show (2 * k + 1) / 2 = (2 * k) / 2 by omega]))
  have hs28_mem : s28.mem = s19.mem := by rw [hm28, hm24, hm23, hm22, hm21, hm20]
  have hs28_regs : s28.regs = s19.regs := by rw [hr28, hr24, hr23, hr22, hr21, hr20]
  have hea_z6 : eaNat s28 (BitVec.ofNat 64 (baseInvNtt + 519 + 10))
      { base := some 0, index := none, scale := 0, disp := 2106752, rip := false, fs := false } = roBase + 9216 + 64 * p := by
    rw [eaNat_reg_disp' s28 _ 0 (64 * p) 2106752 (by rw [hs28_regs, hr0]) (by omega)]; unfold roBase; omega
  obtain ⟨s32, ht72_75, hrip32, hm32, hr32, _, hHi6, hz32_ne⟩ :=
    exec_shoup_tail4_mem_interleaved (fz := fun j => z6 (invZ6Blk j)) (fzb := fun j => z6b (invZ6Blk j)) (by decide)
    (by decide) (by decide) (by decide) (by decide) (rip_norm hrip28)
    (fetch_windowInvNtt 519) decodeInvNtt_72 (fetch_windowInvNtt 529) decodeInvNtt_73
    (fetch_windowInvNtt 536) decodeInvNtt_74 (fetch_windowInvNtt 542) decodeInvNtt_75
    hea_z6 (Or.inl rfl) (by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; unfold roBase; omega)
    (by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; rw [hs28_mem, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
    (by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; rw [hs28_mem, Nat.add_assoc]; exact rodata_memZ64 hro (off := 9216 + 64 * p) (by unfold roLen; omega) (fun i hi => ro_inv_z6 p hp i hi))
    (Or.inl ⟨rfl, rfl⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hDiff6.of_zmm_eq (hz28_ne 7 (by decide) (by decide) (by decide))) hE6 hO6
    (by show s28.zmm 0 = _; rw [hz28_ne 0 (by decide) (by decide) (by decide), hs24_keep 0 (by omega), hs6_z05 0 (by decide)]; exact hz0)
    (hz1.of_zmm_eq (by rw [hz28_ne 1 (by decide) (by decide) (by decide), hs24_keep 1 (by omega), hs6_z05 1 (by decide)]))
  have hs32_mem : s32.mem = s19.mem := by rw [hm32, hs28_mem]
  have hs32_regs : s32.regs = s19.regs := by rw [hr32, hs28_regs]
  have hLo6 : Zmm32 s32 6 lo6 := hLo6_24.of_zmm_eq (by
    rw [hz32_ne 6 (by decide) (by decide) (by decide) (by decide), hz28_ne 6 (by decide) (by decide) (by decide)])
  have hs32_keep : ∀ m, m < 6 ∨ m = 8 ∨ m = 9 → s32.zmm m = s19.zmm m := fun m hm => by
    rw [hz32_ne m (by omega) (by omega) (by omega) (by omega), hz28_ne m (by omega) (by omega) (by omega), hs24_keep m (by omega)]
  refine ⟨s32, ?_, rip_norm hrip32, hs32_mem, hs32_regs, hLo6, hHi6, hs32_keep⟩
  have hB := ht63.trans ht64 |>.trans ht65 |>.trans ht66 |>.trans ht67 |>.trans ht68_71 |>.trans ht72_75
  simpa only [invNttLoop1L6Trace, List.cons_append, List.nil_append, ne_eq, not_true_eq_false, ↓reduceIte] using hB

private theorem invNtt_loop1_partB
    (s32 : State) (m0 : Memory) (F p : Nat) (f lo6 hi6 : Nat → BitVec 32)
    (hp : p < 8)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true)
    (hF_w : m0.accessible F 1024 true = true)
    (hro0 : RodataLoaded m0)
    (hF_ro : F + 1024 ≤ roBase ∨ roBase + roLen ≤ F)
    (hrip32 : s32.rip = BitVec.ofNat 64 (baseInvNtt + 548))
    (hr4 : s32.regs 4 = BitVec.ofNat 64 F)
    (hr0 : s32.regs 0 = BitVec.ofNat 64 (64 * p))
    (hfom : FrameOnlyMod m0 s32.mem F)
    (hArr : ∀ c < 16, MemChunk32 s32.mem F c (fun j => (if c < 2 * p then invL4 f else f) (16 * c + j)))
    (hz0 : ZmmHi32Mask s32 0) (hz1 : Zmm32 s32 1 (fun _ => negQ32))
    (hz4 : Zmm64 s32 4 invPermt2qLo) (hz5 : Zmm64 s32 5 invPermt2qHi)
    (hLo6 : Zmm32 s32 6 lo6) (hHi6 : Zmm32 s32 7 hi6)
    (hZ4q : Zmm32 s32 8 (fun j => mlDsaNegZetaBar (31 - (2 * p + invZ4Blk j))))
    (hZ5q : Zmm32 s32 9 (fun j => mlDsaNegZetaBar (63 - (4 * p + invZ5Blk j))))
    (hEqLo : ∀ j < 16,
      let z4 : Nat → BitVec 32 := fun b => mlDsaNegZetaStd (31 - (2 * p + b))
      let z4b : Nat → BitVec 32 := fun b => mlDsaNegZetaBar (31 - (2 * p + b))
      let z5 : Nat → BitVec 32 := fun b => mlDsaNegZetaStd (63 - (4 * p + b))
      let z5b : Nat → BitVec 32 := fun b => mlDsaNegZetaBar (63 - (4 * p + b))
      let a5 := permt2q_32F invPermt2qLo lo6 hi6
      let b5 := permt2q_32F invPermt2qHi lo6 hi6
      let lo5 : Nat → BitVec 32 := fun j => a5 j + b5 j
      let hi5 : Nat → BitVec 32 := fun j => shoupMul (a5 j - b5 j) (z5 (invZ5Blk j)) (z5b (invZ5Blk j))
      let a4 := shuf128_32F 136 lo5 hi5
      let b4 := shuf128_32F 221 lo5 hi5
      let lo4 : Nat → BitVec 32 := fun j => a4 j + b4 j
      let hi4 : Nat → BitVec 32 := fun j => shoupMul (a4 j - b4 j) (z4 (invZ4Blk j)) (z4b (invZ4Blk j))
      shuf128_32F 136 lo4 hi4 j = invL4 f (16 * (2 * p) + j))
    (hEqHi : ∀ j < 16,
      let z4 : Nat → BitVec 32 := fun b => mlDsaNegZetaStd (31 - (2 * p + b))
      let z4b : Nat → BitVec 32 := fun b => mlDsaNegZetaBar (31 - (2 * p + b))
      let z5 : Nat → BitVec 32 := fun b => mlDsaNegZetaStd (63 - (4 * p + b))
      let z5b : Nat → BitVec 32 := fun b => mlDsaNegZetaBar (63 - (4 * p + b))
      let a5 := permt2q_32F invPermt2qLo lo6 hi6
      let b5 := permt2q_32F invPermt2qHi lo6 hi6
      let lo5 : Nat → BitVec 32 := fun j => a5 j + b5 j
      let hi5 : Nat → BitVec 32 := fun j => shoupMul (a5 j - b5 j) (z5 (invZ5Blk j)) (z5b (invZ5Blk j))
      let a4 := shuf128_32F 136 lo5 hi5
      let b4 := shuf128_32F 221 lo5 hi5
      let lo4 : Nat → BitVec 32 := fun j => a4 j + b4 j
      let hi4 : Nat → BitVec 32 := fun j => shoupMul (a4 j - b4 j) (z4 (invZ4Blk j)) (z4b (invZ4Blk j))
      shuf128_32F 221 lo4 hi4 j = invL4 f (16 * (2 * p + 1) + j)) :
    ∃ s', ExecTo 32 s32 s' (invNttLoop1PartBTrace F p) ∧
      s'.rip = BitVec.ofNat 64 (if p + 1 < 8 then baseInvNtt + 320 else baseInvNtt + 759) ∧
      s'.regs 0 = BitVec.ofNat 64 (64 * (p + 1)) ∧
      (∀ r, r ≠ 0 → s'.regs r = s32.regs r) ∧
      FrameOnlyMod m0 s'.mem F ∧
      (∀ c < 16, MemChunk32 s'.mem F c (fun j => (if c < 2 * (p + 1) then invL4 f else f) (16 * c + j))) ∧
      (∀ m < 6, s'.zmm m = s32.zmm m) := by
  have hro : RodataLoaded s32.mem := hfom.rodata hro0 hF_ro
  let z4 : Nat → BitVec 32 := fun b => mlDsaNegZetaStd (31 - (2 * p + b))
  let z4b : Nat → BitVec 32 := fun b => mlDsaNegZetaBar (31 - (2 * p + b))
  let z5 : Nat → BitVec 32 := fun b => mlDsaNegZetaStd (63 - (4 * p + b))
  let z5b : Nat → BitVec 32 := fun b => mlDsaNegZetaBar (63 - (4 * p + b))
  let a5 := permt2q_32F invPermt2qLo lo6 hi6
  let b5 := permt2q_32F invPermt2qHi lo6 hi6
  let lo5 : Nat → BitVec 32 := fun j => a5 j + b5 j
  let hi5 : Nat → BitVec 32 := fun j => shoupMul (a5 j - b5 j) (z5 (invZ5Blk j)) (z5b (invZ5Blk j))
  have hs32_mem : s32.mem = s32.mem := rfl
  have hs32_regs : s32.regs = s32.regs := rfl
  have hs32_keep : ∀ m, m < 6 ∨ m = 8 ∨ m = 9 → s32.zmm m = s32.zmm m := fun _ _ => rfl
  have hs6_z05 : ∀ m < 6, s32.zmm m = s32.zmm m := fun _ _ => rfl
  obtain ⟨s33, ht76, hrip33, hm33, hr33, _, hz33_10, hz33_ne⟩ := exec_evex_mov_rr (by decide) (by decide) hrip32 (fetch_windowInvNtt 548) decodeInvNtt_76
  obtain ⟨s34, ht77, hrip34, hm34, hr34, _, hz34_10, hz34_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip33) (fetch_windowInvNtt 554) decodeInvNtt_77 rfl
  obtain ⟨s35, ht78, hrip35, hm35, hr35, _, hz35_6,  hz35_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip34) (fetch_windowInvNtt 560) decodeInvNtt_78 rfl
  obtain ⟨s36, ht79, hrip36, hm36, hr36, _, hz36_7,  hz36_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip35) (fetch_windowInvNtt 566) decodeInvNtt_79 rfl
  obtain ⟨s37, ht80, hrip37, hm37, hr37, _, hz37_6,  hz37_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip36) (fetch_windowInvNtt 572) decodeInvNtt_80 rfl
  have hA5 : Zmm32 s35 10 a5 := fun j hj => by
    rw [hz35_ne 10 (by decide), hz34_10]
    exact lane32_permt2q _ _ _ lo6 hi6 invPermt2qLo
      (fun i hi => by rw [hz33_10]; exact hLo6 i hi)
      (hz4.of_zmm_eq (by rw [hz33_ne 4 (by decide), hs32_keep 4 (by omega), hs6_z05 4 (by decide)]))
      (hHi6.of_zmm_eq (hz33_ne 7 (by decide))) j hj
  have hB5 : Zmm32 s35 6 b5 := fun j hj => by
    rw [hz35_6]
    exact lane32_permt2q _ _ _ lo6 hi6 invPermt2qHi
      (hLo6.of_zmm_eq (by rw [hz34_ne 6 (by decide), hz33_ne 6 (by decide)]))
      (hz5.of_zmm_eq (by rw [hz34_ne 5 (by decide), hz33_ne 5 (by decide), hs32_keep 5 (by omega), hs6_z05 5 (by decide)]))
      (hHi6.of_zmm_eq (by rw [hz34_ne 7 (by decide), hz33_ne 7 (by decide)])) j hj
  have hLo5_37 : Zmm32 s37 7 lo5 := fun j hj => by
    rw [hz37_ne 7 (by decide), hz36_7, lane32_add _ _ _ b5 a5 hB5 hA5 j hj, BitVec.add_comm]
  have hDiff5 : Zmm32 s37 6 (fun j => a5 j - b5 j) := fun j hj => by
    rw [hz37_6]; exact lane32_sub _ _ _ a5 b5 (hA5.of_zmm_eq (hz36_ne 10 (by decide))) (hB5.of_zmm_eq (hz36_ne 6 (by decide))) j hj
  have hs37_keep : ∀ m, m < 6 ∨ m = 8 ∨ m = 9 → s37.zmm m = s32.zmm m := fun m hm => by
    rw [hz37_ne m (by omega), hz36_ne m (by omega), hz35_ne m (by omega), hz34_ne m (by omega), hz33_ne m (by omega), hs32_keep m hm]
  obtain ⟨s42, ht81_85, hrip42, hm42, hr42, _, hQ5, hz42_ne⟩ := exec_shoup_qhat5 (fzb := fun j => z5b (invZ5Blk j)) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip37)
    (fetch_windowInvNtt 578) decodeInvNtt_81 (fetch_windowInvNtt 584) decodeInvNtt_82
    (fetch_windowInvNtt 591) decodeInvNtt_83 (fetch_windowInvNtt 597) decodeInvNtt_84
    (fetch_windowInvNtt 604) decodeInvNtt_85
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hDiff5 (hZ5q.of_zmm_eq (hs37_keep 9 (by omega))).toEven
    (fun k hk => congrArg z5b (by dsimp only [invZ5Blk]; rw [show (2 * k + 1) / 4 = (2 * k) / 4 by omega]))
    (by show s37.zmm 0 = _; rw [hs37_keep 0 (by omega), hs6_z05 0 (by decide)]; exact hz0)
  have hs42_mem : s42.mem = s32.mem := by rw [hm42, hm37, hm36, hm35, hm34, hm33]
  have hs42_regs : s42.regs = s32.regs := by rw [hr42, hr37, hr36, hr35, hr34, hr33]
  have hea_z5 : eaNat s42 (BitVec.ofNat 64 (baseInvNtt + 611 + 10))
      { base := some 0, index := none, scale := 0, disp := 2105728, rip := false, fs := false } = roBase + 8192 + 64 * p := by
    rw [eaNat_reg_disp' s42 _ 0 (64 * p) 2105728 (by rw [hs42_regs, hr0]) (by omega)]; unfold roBase; omega
  obtain ⟨s45, ht86_88, hrip45, hm45, hr45, _, hHi5, hz45_ne⟩ := exec_shoup_tail3_mem (by decide)
    (by decide) (by decide) (by decide) (rip_norm hrip42)
    (fetch_windowInvNtt 611) decodeInvNtt_86 (fetch_windowInvNtt 621) decodeInvNtt_87
    (fetch_windowInvNtt 627) decodeInvNtt_88
    hea_z5 (Or.inl rfl) (by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; unfold roBase; omega)
    (by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; rw [hs42_mem, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
    (by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; rw [hs42_mem, Nat.add_assoc]; exact rodata_memZ64 hro (off := 8192 + 64 * p) (by unfold roLen; omega) (fun i hi => ro_inv_z5 p hp i hi))
    (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
    (hDiff5.of_zmm_eq (hz42_ne 6 (by decide) (by decide) (by decide))) hQ5
    (hz1.of_zmm_eq (by rw [hz42_ne 1 (by decide) (by decide) (by decide), hs37_keep 1 (by omega), hs6_z05 1 (by decide)]))
  have hs45_mem : s45.mem = s32.mem := by rw [hm45, hs42_mem]
  have hs45_regs : s45.regs = s32.regs := by rw [hr45, hs42_regs]
  have hLo5 : Zmm32 s45 7 lo5 := hLo5_37.of_zmm_eq (by
    rw [hz45_ne 7 (by decide) (by decide) (by decide), hz42_ne 7 (by decide) (by decide) (by decide)])
  have hs45_keep : ∀ m, m < 6 ∨ m = 8 → s45.zmm m = s32.zmm m := fun m hm => by
    rw [hz45_ne m (by omega) (by omega) (by omega), hz42_ne m (by omega) (by omega) (by omega), hs37_keep m (by omega)]
  -- Layer 4 (89..100)
  let a4 := shuf128_32F 136 lo5 hi5
  let b4 := shuf128_32F 221 lo5 hi5
  let lo4 : Nat → BitVec 32 := fun j => a4 j + b4 j
  let hi4 : Nat → BitVec 32 := fun j => shoupMul (a4 j - b4 j) (z4 (invZ4Blk j)) (z4b (invZ4Blk j))
  obtain ⟨s46, ht89, hrip46, hm46, hr46, _, hz46_9, hz46_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip45) (fetch_windowInvNtt 633) decodeInvNtt_89 rfl
  obtain ⟨s47, ht90, hrip47, hm47, hr47, _, hz47_6, hz47_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip46) (fetch_windowInvNtt 640) decodeInvNtt_90 rfl
  obtain ⟨s48, ht91, hrip48, hm48, hr48, _, hz48_7, hz48_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip47) (fetch_windowInvNtt 647) decodeInvNtt_91 rfl
  obtain ⟨s49, ht92, hrip49, hm49, hr49, _, hz49_6, hz49_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip48) (fetch_windowInvNtt 653) decodeInvNtt_92 rfl
  have hA4 : Zmm32 s47 9 a4 := fun j hj => by
    rw [hz47_ne 9 (by decide), hz46_9]; exact lane32_shuf128 136 64 _ _ _ lo5 hi5 hLo5 hHi5 j hj
  have hB4 : Zmm32 s47 6 b4 := fun j hj => by
    rw [hz47_6]; exact lane32_shuf128 221 64 _ _ _ lo5 hi5 (hLo5.of_zmm_eq (hz46_ne 7 (by decide))) (hHi5.of_zmm_eq (hz46_ne 6 (by decide))) j hj
  have hLo4_49 : Zmm32 s49 7 lo4 := fun j hj => by
    rw [hz49_ne 7 (by decide), hz48_7, lane32_add _ _ _ b4 a4 hB4 hA4 j hj, BitVec.add_comm]
  have hDiff4 : Zmm32 s49 6 (fun j => a4 j - b4 j) := fun j hj => by
    rw [hz49_6]; exact lane32_sub _ _ _ a4 b4 (hA4.of_zmm_eq (hz48_ne 9 (by decide))) (hB4.of_zmm_eq (hz48_ne 6 (by decide))) j hj
  have hs49_keep : ∀ m, m < 6 ∨ m = 8 → s49.zmm m = s32.zmm m := fun m hm => by
    rw [hz49_ne m (by omega), hz48_ne m (by omega), hz47_ne m (by omega), hz46_ne m (by omega), hs45_keep m hm]
  obtain ⟨s54, ht93_97, hrip54, hm54, hr54, _, hQ4, hz54_ne⟩ := exec_shoup_qhat5 (fzb := fun j => z4b (invZ4Blk j)) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip49)
    (fetch_windowInvNtt 659) decodeInvNtt_93 (fetch_windowInvNtt 665) decodeInvNtt_94
    (fetch_windowInvNtt 672) decodeInvNtt_95 (fetch_windowInvNtt 678) decodeInvNtt_96
    (fetch_windowInvNtt 685) decodeInvNtt_97
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hDiff4 (hZ4q.of_zmm_eq (hs49_keep 8 (by omega))).toEven
    (fun k hk => congrArg z4b (by dsimp only [invZ4Blk]; rw [show (2 * k + 1) / 4 = (2 * k) / 4 by omega]))
    (by show s49.zmm 0 = _; rw [hs49_keep 0 (by omega), hs6_z05 0 (by decide)]; exact hz0)
  have hs54_mem : s54.mem = s32.mem := by rw [hm54, hm49, hm48, hm47, hm46, hs45_mem]
  have hs54_regs : s54.regs = s32.regs := by rw [hr54, hr49, hr48, hr47, hr46, hs45_regs]
  have hea_z4 : eaNat s54 (BitVec.ofNat 64 (baseInvNtt + 692 + 10))
      { base := some 0, index := none, scale := 0, disp := 2104704, rip := false, fs := false } = roBase + 7168 + 64 * p := by
    rw [eaNat_reg_disp' s54 _ 0 (64 * p) 2104704 (by rw [hs54_regs, hr0]) (by omega)]; unfold roBase; omega
  obtain ⟨s57, ht98_100, hrip57, hm57, hr57, _, hHi4, hz57_ne⟩ := exec_shoup_tail3_mem (by decide)
    (by decide) (by decide) (by decide) (rip_norm hrip54)
    (fetch_windowInvNtt 692) decodeInvNtt_98 (fetch_windowInvNtt 702) decodeInvNtt_99
    (fetch_windowInvNtt 708) decodeInvNtt_100
    hea_z4 (Or.inl rfl) (by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; unfold roBase; omega)
    (by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; rw [hs54_mem, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
    (by simp only [ne_eq, not_true_eq_false, ↓reduceIte]; rw [hs54_mem, Nat.add_assoc]; exact rodata_memZ64 hro (off := 7168 + 64 * p) (by unfold roLen; omega) (fun i hi => ro_inv_z4 p hp i hi))
    (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
    (hDiff4.of_zmm_eq (hz54_ne 6 (by decide) (by decide) (by decide))) hQ4
    (hz1.of_zmm_eq (by rw [hz54_ne 1 (by decide) (by decide) (by decide), hs49_keep 1 (by omega), hs6_z05 1 (by decide)]))
  have hs57_mem : s57.mem = s32.mem := by rw [hm57, hs54_mem]
  have hs57_regs : s57.regs = s32.regs := by rw [hr57, hs54_regs]
  have hLo4 : Zmm32 s57 7 lo4 := hLo4_49.of_zmm_eq (by
    rw [hz57_ne 7 (by decide) (by decide) (by decide), hz54_ne 7 (by decide) (by decide) (by decide)])
  -- Unshuffle + Store + Loop latch (101..107)
  obtain ⟨s58, ht101, hrip58, hm58, hr58, _, hz58_8, hz58_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip57) (fetch_windowInvNtt 714) decodeInvNtt_101 rfl
  obtain ⟨s59, ht102, hrip59, hm59, hr59, _, hz59_6, hz59_ne⟩ := exec_evex_op_rr (by decide) (by decide) (rip_norm hrip58) (fetch_windowInvNtt 721) decodeInvNtt_102 rfl
  have hs59_mem : s59.mem = s32.mem := by rw [hm59, hm58, hs57_mem]
  have hs59_regs : s59.regs = s32.regs := by rw [hr59, hr58, hs57_regs]
  have hOutLo : Zmm32 s59 8 (fun j => invL4 f (16 * (2 * p) + j)) := fun j hj => by
    rw [hz59_ne 8 (by decide), hz58_8, lane32_shuf128 136 64 _ _ _ lo4 hi4 hLo4 hHi4 j hj, hEqLo j hj]
  have hOutHi : Zmm32 s59 6 (fun j => invL4 f (16 * (2 * p + 1) + j)) := fun j hj => by
    rw [hz59_6, lane32_shuf128 221 64 _ _ _ lo4 hi4 (hLo4.of_zmm_eq (hz58_ne 7 (by decide))) (hHi4.of_zmm_eq (hz58_ne 6 (by decide))) j hj, hEqHi j hj]
  have hea_stLo : eaNat s59 (BitVec.ofNat 64 (baseInvNtt + 728 + 7))
      { base := some 4, index := some 0, scale := 1, disp := 0, rip := false, fs := false } = F + 128 * p := by
    rw [eaNat_reg_idx_scale_disp s59 _ 4 0 F (64 * p) 1 0 (by rw [hs59_regs, hr4]) (by rw [hs59_regs, hr0]) (by decide) (by omega)]; omega
  obtain ⟨s60, ht103, hrip60, hm60, hr60, _, hz60⟩ := exec_evex_store64 (by decide) (by decide)
    (rip_norm hrip59) (fetch_windowInvNtt 728) decodeInvNtt_103 hea_stLo (by intro _; omega) (by omega)
    (by rw [hs59_mem, hfom.1]; exact accessible_sub m0 hF_r (by omega) (by omega))
    (by rw [hs59_mem, hfom.1]; exact accessible_sub m0 hF_w (by omega) (by omega))
  have hfom60 : FrameOnlyMod m0 s60.mem F := by
    rw [hm60, hs59_mem, show F + 128 * p = F + 64 * (2 * p) by omega]; exact hfom.writeChunk (by omega)
  have hea_stHi : eaNat s60 (BitVec.ofNat 64 (baseInvNtt + 735 + 8))
      { base := some 4, index := some 0, scale := 1, disp := 64, rip := false, fs := false } = F + 128 * p + 64 := by
    rw [eaNat_reg_idx_scale_disp s60 _ 4 0 F (64 * p) 1 64 (by rw [hr60, hs59_regs, hr4]) (by rw [hr60, hs59_regs, hr0]) (by decide) (by omega)]; omega
  obtain ⟨s61, ht104, hrip61, hm61, hr61, _, hz61⟩ := exec_evex_store64 (by decide) (by decide)
    (rip_norm hrip60) (fetch_windowInvNtt 735) decodeInvNtt_104 hea_stHi (by intro _; omega) (by omega)
    (by rw [hfom60.1]; exact accessible_sub m0 hF_r (by omega) (by omega))
    (by rw [hfom60.1]; exact accessible_sub m0 hF_w (by omega) (by omega))
  have hfom61 : FrameOnlyMod m0 s61.mem F := by
    rw [hm61, show F + 128 * p + 64 = F + 64 * (2 * p + 1) by omega]; exact hfom60.writeChunk (by omega)
  obtain ⟨s62, ht105, hrip62, hm62, _, hr62_0, hr62_ne, hz62⟩ := exec_add64_imm (by decide) (by decide)
    (rip_norm hrip61) (fetch_windowInvNtt 743) decodeInvNtt_105
  have hr62_0' : s62.regs 0 = BitVec.ofNat 64 (64 * (p + 1)) := by
    rw [hr62_0, hr61, hr60, hs59_regs, hr0]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨s64, ht106_107, hrip64, hm64, hr64, _, hz64⟩ := exec_cmp64_jne (by decide) (by decide) (by decide)
    (rip_norm hrip62) (fetch_windowInvNtt 747) decodeInvNtt_106 (fetch_windowInvNtt 753) decodeInvNtt_107
    (target := baseInvNtt + 320) (by decide)
  have hrip64' : s64.rip = BitVec.ofNat 64 (if p + 1 < 8 then baseInvNtt + 320 else baseInvNtt + 759) := by
    rw [hrip64, hr62_0']
    by_cases hlt : p + 1 < 8
    · have hne : (BitVec.ofNat 64 (64 * (p + 1)) != BitVec.ofNat 64 512) = true := by
        simp only [bne_iff_ne, ne_eq]; intro heq
        have := congrArg BitVec.toNat heq; simp [BitVec.toNat_ofNat] at this; omega
      simp [hlt, hne]
    · have heq : 64 * (p + 1) = 512 := by omega
      simp [hlt, heq]
  have hs64_z05 : ∀ m < 6, s64.zmm m = s32.zmm m := fun m hm => by
    rw [hz64, hz62, hz61, hz60, hz59_ne m (by omega), hz58_ne m (by omega),
        hz57_ne m (by omega) (by omega) (by omega), hz54_ne m (by omega) (by omega) (by omega),
        hs49_keep m (by omega)]
  have hArr' : ∀ c < 16, MemChunk32 s64.mem F c (fun j => (if c < 2 * (p + 1) then invL4 f else f) (16 * c + j)) := by
    intro c hc
    rw [hm64, hm62, hm61, hm60, hs59_mem,
        show F + 128 * p = F + 64 * (2 * p) by omega,
        show F + 64 * (2 * p) + 64 = F + 64 * (2 * p + 1) by omega]
    by_cases hc1 : c = 2 * p + 1
    · subst hc1
      simp only [show 2 * p + 1 < 2 * (p + 1) by omega, ↓reduceIte]
      rw [hz60]
      exact memChunk32_of_write64 (zmm_lt s59 6) hOutHi
    · by_cases hc0 : c = 2 * p
      · subst hc0
        simp only [show 2 * p < 2 * (p + 1) by omega, ↓reduceIte]
        exact memChunk32_of_write_disjoint (by omega) (memChunk32_of_write64 (zmm_lt s59 8) hOutLo)
      · have hiff : (c < 2 * (p + 1)) ↔ (c < 2 * p) := by omega
        have horig := hArr c hc
        have hrew : (fun j => (if c < 2 * (p + 1) then invL4 f else f) (16 * c + j)) =
            (fun j => (if c < 2 * p then invL4 f else f) (16 * c + j)) := by
          funext j
          by_cases h : c < 2 * p
          · simp [h, show c < 2 * (p + 1) by omega]
          · simp [h, show ¬(c < 2 * (p + 1)) by omega]
        rw [hrew]
        exact memChunk32_of_write_disjoint (by omega) (memChunk32_of_write_disjoint (by omega) horig)
  refine ⟨s64, ?_, hrip64', by rw [hr64, hr62_0'], fun r hr => by rw [hr64, hr62_ne r hr, hr61, hr60, hs59_regs],
    by rw [hm64, hm62]; exact hfom61, hArr', hs64_z05⟩
  · have hB := ht76.trans ht77 |>.trans ht78 |>.trans ht79 |>.trans ht80 |>.trans ht81_85 |>.trans ht86_88
    have hC := ht89.trans ht90 |>.trans ht91 |>.trans ht92 |>.trans ht93_97 |>.trans ht98_100
      |>.trans ht101 |>.trans ht102 |>.trans ht103 |>.trans ht104 |>.trans ht105 |>.trans ht106_107
    have hAll := hB.trans hC
    simpa only [invNttLoop1PartBTrace, List.cons_append, List.nil_append, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_assoc] using hAll

private theorem invNtt_loop1_iter
    (s : State) (m0 : Memory) (F p : Nat) (f : Nat → BitVec 32)
    (hp : p < 8)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true)
    (hF_w : m0.accessible F 1024 true = true)
    (hro0 : RodataLoaded m0)
    (hF_ro : F + 1024 ≤ roBase ∨ roBase + roLen ≤ F)
    (hrip : s.rip = BitVec.ofNat 64 (baseInvNtt + 320))
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hr0 : s.regs 0 = BitVec.ofNat 64 (64 * p))
    (hfom : FrameOnlyMod m0 s.mem F)
    (hArr : ∀ c < 16, MemChunk32 s.mem F c (fun j => (if c < 2 * p then invL4 f else f) (16 * c + j)))
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32))
    (hz2 : Zmm32 s 2 invPermt2dLo) (hz3 : Zmm32 s 3 invPermt2dHi)
    (hz4 : Zmm64 s 4 invPermt2qLo) (hz5 : Zmm64 s 5 invPermt2qHi) :
    ∃ s', ExecTo 64 s s' (invNttLoop1IterTrace F p) ∧
      s'.rip = BitVec.ofNat 64 (if p + 1 < 8 then baseInvNtt + 320 else baseInvNtt + 759) ∧
      s'.regs 0 = BitVec.ofNat 64 (64 * (p + 1)) ∧
      (∀ r, r ≠ 0 → s'.regs r = s.regs r) ∧
      FrameOnlyMod m0 s'.mem F ∧
      (∀ c < 16, MemChunk32 s'.mem F c (fun j => (if c < 2 * (p + 1) then invL4 f else f) (16 * c + j))) ∧
      ZmmHi32Mask s' 0 ∧ Zmm32 s' 1 (fun _ => negQ32) ∧
      Zmm32 s' 2 invPermt2dLo ∧ Zmm32 s' 3 invPermt2dHi ∧
      Zmm64 s' 4 invPermt2qLo ∧ Zmm64 s' 5 invPermt2qHi := by
  obtain ⟨s7, ht7, hrip7, hm7, hr7, hLo7, hHi7, hZ4q7, hZ5q7, hZ6q7, hz7⟩ :=
    invNtt_loop1_l7 s m0 F p f hp hF_hi hF_al hF_r hro0 hF_ro hrip hr4 hr0 hfom hArr hz0 hz1
  obtain ⟨sM, ht6, hripM, hm6, hr6, hLo6, hHi6, hz6⟩ :=
    invNtt_loop1_l6 s7 p _ _ hp (by rw [hm7]; exact hfom.rodata hro0 hF_ro) hrip7 (by rw [hr7, hr0])
      (by show s7.zmm 0 = _; rw [hz7 0 (by decide)]; exact hz0)
      (hz1.of_zmm_eq (hz7 1 (by decide))) (hz2.of_zmm_eq (hz7 2 (by decide))) (hz3.of_zmm_eq (hz7 3 (by decide)))
      hLo7 hHi7 hZ6q7
  have htA : ExecTo 32 s sM (invNttLoop1PartATrace F p) := ht7.trans ht6
  have hmM : sM.mem = s.mem := hm6.trans hm7
  have hrM : sM.regs = s.regs := hr6.trans hr7
  have hzM : ∀ m < 6, sM.zmm m = s.zmm m := fun m hm => by rw [hz6 m (by omega), hz7 m hm]
  have hZ4q : Zmm32 sM 8 (fun j => mlDsaNegZetaBar (31 - (2 * p + invZ4Blk j))) := hZ4q7.of_zmm_eq (hz6 8 (by omega))
  have hZ5q : Zmm32 sM 9 (fun j => mlDsaNegZetaBar (63 - (4 * p + invZ5Blk j))) := hZ5q7.of_zmm_eq (hz6 9 (by omega))
  obtain ⟨hAlgLo, hAlgHi⟩ := invShortPair_eq_scalar
    (fun b => mlDsaNegZetaStd (31 - (2 * p + b))) (fun b => mlDsaNegZetaBar (31 - (2 * p + b)))
    (fun b => mlDsaNegZetaStd (63 - (4 * p + b))) (fun b => mlDsaNegZetaBar (63 - (4 * p + b)))
    (fun b => mlDsaNegZetaStd (127 - (8 * p + b))) (fun b => mlDsaNegZetaBar (127 - (8 * p + b)))
    (fun b => mlDsaNegZetaStd (255 - (16 * p + b))) (fun b => mlDsaNegZetaBar (255 - (16 * p + b)))
    (fun k => f (32 * p + k))
  have hSlice := invL4_slice32 f p
  obtain ⟨s', htB, hrip', hr0', hrne', hfom', hArr', hz'⟩ :=
    invNtt_loop1_partB sM m0 F p f _ _ hp hF_hi hF_al hF_r hF_w hro0 hF_ro
      hripM (by rw [hrM, hr4]) (by rw [hrM, hr0]) (by rw [hmM]; exact hfom)
      (by rw [hmM]; exact hArr)
      (by show sM.zmm 0 = _; rw [hzM 0 (by decide)]; exact hz0)
      (hz1.of_zmm_eq (hzM 1 (by decide)))
      (hz4.of_zmm_eq (hzM 4 (by decide)))
      (hz5.of_zmm_eq (hzM 5 (by decide)))
      hLo6 hHi6 hZ4q hZ5q
      (fun j hj => by dsimp only; exact (hAlgLo j hj).trans (by rw [hSlice j (by omega), show 32 * p + j = 16 * (2 * p) + j by omega]))
      (fun j hj => by dsimp only; exact (hAlgHi j hj).trans (by rw [hSlice (16 + j) (by omega), show 32 * p + (16 + j) = 16 * (2 * p + 1) + j by omega]))
  refine ⟨s', htA.trans htB, hrip', hr0', fun r hr => by rw [hrne' r hr, hrM], hfom', hArr',
    by show s'.zmm 0 = _; rw [hz' 0 (by decide), hzM 0 (by decide)]; exact hz0,
    hz1.of_zmm_eq (by rw [hz' 1 (by decide), hzM 1 (by decide)]),
    hz2.of_zmm_eq (by rw [hz' 2 (by decide), hzM 2 (by decide)]),
    hz3.of_zmm_eq (by rw [hz' 3 (by decide), hzM 3 (by decide)]),
    hz4.of_zmm_eq (by rw [hz' 4 (by decide), hzM 4 (by decide)]),
    hz5.of_zmm_eq (by rw [hz' 5 (by decide), hzM 5 (by decide)])⟩

private theorem invNtt_loop1_go
    (k : Nat) (hk : k ≤ 8)
    (s : State) (m0 : Memory) (F : Nat) (f : Nat → BitVec 32)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true)
    (hF_w : m0.accessible F 1024 true = true)
    (hro0 : RodataLoaded m0)
    (hF_ro : F + 1024 ≤ roBase ∨ roBase + roLen ≤ F)
    (hrip : s.rip = BitVec.ofNat 64 (if k < 8 then baseInvNtt + 320 else baseInvNtt + 759))
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hr0 : s.regs 0 = BitVec.ofNat 64 (64 * k))
    (hfom : FrameOnlyMod m0 s.mem F)
    (hArr : ∀ c < 16, MemChunk32 s.mem F c (fun j => (if c < 2 * k then invL4 f else f) (16 * c + j)))
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32))
    (hz2 : Zmm32 s 2 invPermt2dLo) (hz3 : Zmm32 s 3 invPermt2dHi)
    (hz4 : Zmm64 s 4 invPermt2qLo) (hz5 : Zmm64 s 5 invPermt2qHi) :
    ∃ s', ExecTo (64 * (8 - k)) s s' ((List.range (8 - k)).flatMap (fun i => invNttLoop1IterTrace F (k + i))) ∧
      s'.rip = BitVec.ofNat 64 (baseInvNtt + 759) ∧
      (∀ r, r ≠ 0 → s'.regs r = s.regs r) ∧
      FrameOnlyMod m0 s'.mem F ∧
      MemArray32 s'.mem F (invL4 f) ∧
      ZmmHi32Mask s' 0 ∧ Zmm32 s' 1 (fun _ => negQ32) := by
  induction hn : 8 - k generalizing k s with
  | zero =>
    have hk8 : k = 8 := by omega
    subst hk8
    simp only [Nat.lt_irrefl, ↓reduceIte] at hrip
    refine ⟨s, ExecTo.refl s, hrip, fun _ _ => rfl, hfom, ?_, hz0, hz1⟩
    intro c hc; have h := hArr c hc; simp only [show c < 2 * 8 by omega, ↓reduceIte] at h; exact h
  | succ m ih =>
    have hk_lt : k < 8 := by omega
    simp only [hk_lt, ↓reduceIte] at hrip
    obtain ⟨s1, ht1, hrip1, hr1_0, hr1_ne, hfom1, hArr1, hz1_0, hz1_1, hz1_2, hz1_3, hz1_4, hz1_5⟩ :=
      invNtt_loop1_iter s m0 F k f hk_lt hF_hi hF_al hF_r hF_w hro0 hF_ro hrip hr4 hr0 hfom hArr
        hz0 hz1 hz2 hz3 hz4 hz5
    obtain ⟨s2, ht2, hrip2, hr2_ne, hfom2, hArr2, hz2_0, hz2_1⟩ :=
      ih (k + 1) (by omega) s1 hrip1 (by rw [hr1_ne 4 (by decide), hr4]) hr1_0 hfom1 hArr1
        hz1_0 hz1_1 hz1_2 hz1_3 hz1_4 hz1_5 (by omega)
    refine ⟨s2, ?_, hrip2, fun r hr => by rw [hr2_ne r hr, hr1_ne r hr], hfom2, hArr2, hz2_0, hz2_1⟩
    have htr : (List.range (m + 1)).flatMap (fun i => invNttLoop1IterTrace F (k + i)) =
        invNttLoop1IterTrace F k ++ (List.range m).flatMap (fun i => invNttLoop1IterTrace F (k + 1 + i)) := by
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp [Nat.add_assoc, Nat.add_comm 1]
    rw [show 64 * (m + 1) = 64 + 64 * m by omega, htr]
    exact ht1.trans ht2

private theorem invNtt_loop1
    (s : State) (m0 : Memory) (F : Nat) (f : Nat → BitVec 32)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true)
    (hF_w : m0.accessible F 1024 true = true)
    (hro0 : RodataLoaded m0)
    (hF_ro : F + 1024 ≤ roBase ∨ roBase + roLen ≤ F)
    (hrip : s.rip = BitVec.ofNat 64 (baseInvNtt + 320))
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hr0 : s.regs 0 = BitVec.ofNat 64 0)
    (hfom : FrameOnlyMod m0 s.mem F)
    (hArr : MemArray32 s.mem F f)
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32))
    (hz2 : Zmm32 s 2 invPermt2dLo) (hz3 : Zmm32 s 3 invPermt2dHi)
    (hz4 : Zmm64 s 4 invPermt2qLo) (hz5 : Zmm64 s 5 invPermt2qHi) :
    ∃ s', ExecTo 512 s s' (invNttLoop1Trace F) ∧
      s'.rip = BitVec.ofNat 64 (baseInvNtt + 759) ∧
      (∀ r, r ≠ 0 → s'.regs r = s.regs r) ∧
      FrameOnlyMod m0 s'.mem F ∧
      MemArray32 s'.mem F (invL4 f) ∧
      ZmmHi32Mask s' 0 ∧ Zmm32 s' 1 (fun _ => negQ32) := by
  have h := invNtt_loop1_go 0 (by decide) s m0 F f hF_hi hF_al hF_r hF_w hro0 hF_ro
    (by simpa using hrip) hr4 hr0 hfom (fun c hc => by simpa using hArr c hc) hz0 hz1 hz2 hz3 hz4 hz5
  simpa [invNttLoop1Trace] using h
/-! ## Reusable stack-frame load/store and inverse-butterfly block lemmas -/

private theorem exec_frame_load {s : State} {m0 : Memory} {w : List Nat}
    {pc len e d F c : Nat} {g : Nat → BitVec 32}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.evex (.mov e 512 true (.xmm d)
      (.mem { base := some 4, index := none, scale := 0, disp := 64 * c, rip := false, fs := false }) 0 false), len))
    (hc : c < 16) (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true)
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hfom : FrameOnlyMod m0 s.mem F)
    (hChunk : MemChunk32 s.mem F c g) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [.read (F + 64 * c) 64] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧
      Zmm32 s' d g ∧ (∀ m, m ≠ d → s'.zmm m = s.zmm m) := by
  obtain ⟨s', ht, hrip', hm', hr', _, hz', hne'⟩ := exec_evex_load64 hpc_pos hpc_lt hrip hfetch hdec
    (eaNat_reg_disp' s _ 4 F (64 * c) hr4 (by omega)) (by intro _; omega) (by omega)
    (by rw [hfom.1]; exact accessible_sub m0 hF_r (by omega) (by omega))
  exact ⟨s', ht, hrip', hm', hr', fun j hj => by rw [hz']; exact zmm32_of_load64 hChunk j hj, hne'⟩

private theorem exec_frame_store {s : State} {m0 : Memory} {w : List Nat}
    {pc len e src F c : Nat} {g : Nat → BitVec 32}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.evex (.mov e 512 true
      (.mem { base := some 4, index := none, scale := 0, disp := 64 * c, rip := false, fs := false }) (.xmm src) 0 false), len))
    (hc : c < 16) (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true) (hF_w : m0.accessible F 1024 true = true)
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hfom : FrameOnlyMod m0 s.mem F)
    (hSrc : Zmm32 s src g) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [.write (F + 64 * c) 64] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.regs = s.regs ∧
      FrameOnlyMod m0 s'.mem F ∧ MemChunk32 s'.mem F c g ∧
      (∀ c', c' ≠ c → ∀ g', MemChunk32 s.mem F c' g' → MemChunk32 s'.mem F c' g') ∧
      (∀ m, s'.zmm m = s.zmm m) := by
  obtain ⟨s', ht, hrip', hm', hr', _, hz'⟩ := exec_evex_store64 hpc_pos hpc_lt hrip hfetch hdec
    (eaNat_reg_disp' s _ 4 F (64 * c) hr4 (by omega)) (by intro _; omega) (by omega)
    (by rw [hfom.1]; exact accessible_sub m0 hF_r (by omega) (by omega))
    (by rw [hfom.1]; exact accessible_sub m0 hF_w (by omega) (by omega))
  refine ⟨s', ht, hrip', hr', by rw [hm']; exact hfom.writeChunk hc,
    by rw [hm']; exact memChunk32_of_write64 (zmm_lt s src) hSrc,
    fun c' hc' g' hM => by rw [hm']; exact memChunk32_of_write_disjoint (by omega) hM, hz'⟩

/-- Pattern 1 (11 steps): `add, sub, bcast64 zbar, qhat5, tail3_mem(bc=32)` (Layer 3 pairs 0,1,2,5,6). -/
private theorem exec_inv_bfly_mem_std {s : State}
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : List Nat}
    {pc0 pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 pc9 pc10 : Nat}
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 : Nat}
    {rA rB rSum rDiff rZB rE rT rO rQN dispZB dispZ offZB offZ : Nat}
    {fa fb : Nat → BitVec 32} {z zb : BitVec 32}
    (hpc0 : 0 < pc0)
    (h01 : pc0 + l0 = pc1) (h12 : pc1 + l1 = pc2) (h23 : pc2 + l2 = pc3)
    (h34 : pc3 + l3 = pc4) (h45 : pc4 + l4 = pc5) (h56 : pc5 + l5 = pc6)
    (h67 : pc6 + l6 = pc7) (h78 : pc7 + l7 = pc8) (h89 : pc8 + l8 = pc9)
    (h9a : pc9 + l9 = pc10) (hlta : pc10 + l10 < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc0)
    (hf0 : program.fetch pc0 = some w0) (hd0 : decode w0 = some (.evex (.op (.pint (.add 32)) 32 512 rSum rB (.xmm rA) 0 0 false), l0))
    (hf1 : program.fetch pc1 = some w1) (hd1 : decode w1 = some (.evex (.op (.pint (.sub 32)) 32 512 rDiff rA (.xmm rB) 0 0 false), l1))
    (hf2 : program.fetch pc2 = some w2) (hd2 : decode w2 = some (.evex (.bcast 64 64 512 rZB (.mem { base := none, index := none, scale := 0, disp := dispZB, rip := true, fs := false }) 0 false), l2))
    (hf3 : program.fetch pc3 = some w3) (hd3 : decode w3 = some (.evex (.op (.pint (.muldq true)) 64 512 rE rDiff (.xmm rZB) 0 0 false), l3))
    (hf4 : program.fetch pc4 = some w4) (hd4 : decode w4 = some (.evex (.uop (.shift .srl) 64 512 rT (.xmm rDiff) 0 32 0 false), l4))
    (hf5 : program.fetch pc5 = some w5) (hd5 : decode w5 = some (.evex (.op (.pint (.muldq true)) 64 512 rO rT (.xmm rZB) 0 0 false), l5))
    (hf6 : program.fetch pc6 = some w6) (hd6 : decode w6 = some (.evex (.uop (.shift .srl) 64 512 rE (.xmm rE) 0 32 0 false), l6))
    (hf7 : program.fetch pc7 = some w7) (hd7 : decode w7 = some (.evex (.op (.ternlog 248) 32 512 rE rO (.xmm 0) 0 0 false), l7))
    (hf8 : program.fetch pc8 = some w8) (hd8 : decode w8 = some (.evex (.op (.pint (.mull 32)) 32 512 rDiff rDiff (.mem { base := none, index := none, scale := 0, disp := dispZ, rip := true, fs := false }) 32 0 false), l8))
    (hf9 : program.fetch pc9 = some w9) (hd9 : decode w9 = some (.evex (.op (.pint (.mull 32)) 32 512 rQN rE (.xmm 1) 0 0 false), l9))
    (hf10 : program.fetch pc10 = some w10) (hd10 : decode w10 = some (.evex (.op (.pint (.add 32)) 32 512 rDiff rQN (.xmm rDiff) 0 0 false), l10))
    (heaZB : ((pc2 + l2) % 2 ^ 64 + dispZB % 2 ^ 64) % 2 ^ 64 = roBase + offZB)
    (heaZ : ((pc8 + l8) % 2 ^ 64 + dispZ % 2 ^ 64) % 2 ^ 64 = roBase + offZ)
    (hoffZB : offZB + 8 ≤ roLen) (hoffZ : offZ + 4 ≤ roLen)
    (hroZB : BitVec.ofNat 32 (roReadLE4 offZB) = zb)
    (hroZ : BitVec.ofNat 32 (roReadLE4 offZ) = z)
    (hro : RodataLoaded s.mem)
    (hne : rSum ≠ rA ∧ rSum ≠ rB ∧ rSum ≠ rDiff ∧ rSum ≠ rZB ∧ rSum ≠ rE ∧ rSum ≠ rT ∧ rSum ≠ rO ∧ rSum ≠ rQN ∧
           rDiff ≠ rZB ∧ rDiff ≠ rT ∧ rDiff ≠ rO ∧ rE ≠ rDiff ∧ rE ≠ rZB ∧ rT ≠ rZB ∧ rT ≠ rE ∧ rO ≠ rE ∧
           rE ≠ 0 ∧ rT ≠ 0 ∧ rO ≠ 0 ∧ rDiff ≠ 0 ∧ rZB ≠ 0 ∧ rSum ≠ 0 ∧
           rE ≠ 1 ∧ rT ≠ 1 ∧ rO ≠ 1 ∧ rDiff ≠ 1 ∧ rZB ≠ 1 ∧ rSum ≠ 1 ∧ rQN ≠ rDiff)
    (hA : Zmm32 s rA fa) (hB : Zmm32 s rB fb)
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    ∃ s', ExecTo 11 s s' [
      { rip := pc0, mem := [] }, { rip := pc1, mem := [] },
      { rip := pc2, mem := [.read (roBase + offZB) 8] },
      { rip := pc3, mem := [] }, { rip := pc4, mem := [] }, { rip := pc5, mem := [] },
      { rip := pc6, mem := [] }, { rip := pc7, mem := [] },
      { rip := pc8, mem := [.read (roBase + offZ) 4] },
      { rip := pc9, mem := [] }, { rip := pc10, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc10 + l10) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧
      Zmm32 s' rSum (fun j => fa j + fb j) ∧
      Zmm32 s' rDiff (fun j => shoupMul (fa j - fb j) z zb) ∧
      (∀ m, m ≠ rSum → m ≠ rDiff → m ≠ rZB → m ≠ rE → m ≠ rT → m ≠ rO → m ≠ rQN → s'.zmm m = s.zmm m) := by
  obtain ⟨hSA, hSB, hSD, hSZB, hSE, hST, hSO, hSQN, hDZB, hDT, hDO, hED, hEZB, hTZB, hTE, hOE,
          hE0, hT0, hO0, hD0, hZB0, hS0, hE1, hT1, hO1, hD1, hZB1, hS1, hQND⟩ := hne
  obtain ⟨s1, ht0, hrip1, hm1, hr1, _, hz1_S, hz1_ne⟩ := exec_evex_op_rr hpc0 (by omega) hrip hf0 hd0 rfl
  rw [h01] at hrip1
  have hSum1 : Zmm32 s1 rSum (fun j => fa j + fb j) := fun j hj => by
    rw [hz1_S, lane32_add _ _ _ fb fa hB hA j hj, BitVec.add_comm]
  obtain ⟨s2, ht1, hrip2, hm2, hr2, _, hz2_D, hz2_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip1 hf1 hd1 rfl
  rw [h12] at hrip2
  have hDiff2 : Zmm32 s2 rDiff (fun j => fa j - fb j) := fun j hj => by
    rw [hz2_D]; exact lane32_sub _ _ _ fa fb (hA.of_zmm_eq (hz1_ne _ hSA.symm)) (hB.of_zmm_eq (hz1_ne _ hSB.symm)) j hj
  obtain ⟨s3, ht2, hrip3, hm3, hr3, _, hz3_ZB, hz3_ne⟩ := exec_evex_bcast_mem (by omega) (by omega) hrip2 hf2 hd2
    (eaNat_rip s2 _ dispZB (roBase + offZB) heaZB) (by unfold roBase roLen at *; omega)
    (by rw [hm2, hm1]; exact hro.accessible hoffZB)
  rw [h23] at hrip3
  have hZB3 : ZmmEven32 s3 rZB (fun _ => zb) := fun k hk => by
    rw [hz3_ZB, hm2, hm1]; exact rodata_bcast64_zmmEven32 hro hoffZB hroZB k hk
  obtain ⟨s8, ht37, hrip8, hm8, hr8, _, hQ8, hz8_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => zb) (by omega) h34 h45 h56 h67 (by omega) hrip3
    hf3 hd3 hf4 hd4 hf5 hd5 hf6 hd6 hf7 hd7
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hED hEZB hTZB hTE hOE hE0 hT0 hO0
    (hDiff2.of_zmm_eq (hz3_ne _ hDZB)) hZB3 (fun _ _ => rfl)
    (by show s3.zmm 0 = _; rw [hz3_ne 0 hZB0.symm, hz2_ne 0 hD0.symm, hz1_ne 0 hS0.symm]; exact hz0)
  rw [h78] at hrip8
  have hm8_eq : s8.mem = s.mem := by rw [hm8, hm3, hm2, hm1]
  obtain ⟨s11, ht8a, hrip11, hm11, hr11, _, hOut11, hz11_ne⟩ :=
    exec_shoup_tail3_mem (fz := fun _ => z) (fzb := fun _ => zb) (by omega) h89 h9a hlta hrip8
    hf8 hd8 hf9 hd9 hf10 hd10
    (eaNat_rip s8 _ dispZ (roBase + offZ) heaZ) (Or.inr rfl)
    (by simp only [ne_eq, show (32 : Nat) ≠ 0 by decide, not_false_eq_true, ↓reduceIte]; unfold roBase roLen at *; omega)
    (by simp only [ne_eq, show (32 : Nat) ≠ 0 by decide, not_false_eq_true, ↓reduceIte]; rw [hm8_eq]; exact hro.accessible hoffZ)
    (by simp only [ne_eq, show (32 : Nat) ≠ 0 by decide, not_false_eq_true, ↓reduceIte]; rw [hm8_eq]; exact rodata_memZ32 hro hoffZ hroZ)
    (Or.inr ⟨rfl, rfl⟩) hED.symm hD1 hQND
    (hDiff2.of_zmm_eq (by rw [hz8_ne _ hED.symm (by omega) (by omega), hz3_ne _ hDZB]))
    hQ8
    (hz1.of_zmm_eq (by rw [hz8_ne 1 hE1.symm hT1.symm hO1.symm, hz3_ne 1 hZB1.symm, hz2_ne 1 hD1.symm, hz1_ne 1 hS1.symm]))
  refine ⟨s11, ?_, hrip11, by rw [hm11, hm8_eq], by rw [hr11, hr8, hr3, hr2, hr1],
    hSum1.of_zmm_eq (by rw [hz11_ne _ hSD hSQN hSD, hz8_ne _ hSE hST hSO, hz3_ne _ hSZB, hz2_ne _ hSD]),
    hOut11, fun m h1 h2 h3 h4 h5 h6 h7 => by rw [hz11_ne m h2 h7 h2, hz8_ne m h4 h5 h6, hz3_ne m h3, hz2_ne m h2, hz1_ne m h1]⟩
  have h := ht0.trans ht1 |>.trans ht2 |>.trans ht37 |>.trans ht8a
  simpa only [List.cons_append, List.nil_append, ne_eq, show (32 : Nat) ≠ 0 by decide, not_false_eq_true, ↓reduceIte] using h

/-- Pattern 2 (11 steps): `add, bcast64 zbar, sub, qhat5, tail3_mem(bc=32)` (Layer 3 pairs 3, 7). -/
private theorem exec_inv_bfly_mem_bmid {s : State}
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : List Nat}
    {pc0 pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 pc9 pc10 : Nat}
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 : Nat}
    {rA rB rSum rDiff rZB rE rT rO rQN dispZB dispZ offZB offZ : Nat}
    {fa fb : Nat → BitVec 32} {z zb : BitVec 32}
    (hpc0 : 0 < pc0)
    (h01 : pc0 + l0 = pc1) (h12 : pc1 + l1 = pc2) (h23 : pc2 + l2 = pc3)
    (h34 : pc3 + l3 = pc4) (h45 : pc4 + l4 = pc5) (h56 : pc5 + l5 = pc6)
    (h67 : pc6 + l6 = pc7) (h78 : pc7 + l7 = pc8) (h89 : pc8 + l8 = pc9)
    (h9a : pc9 + l9 = pc10) (hlta : pc10 + l10 < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc0)
    (hf0 : program.fetch pc0 = some w0) (hd0 : decode w0 = some (.evex (.op (.pint (.add 32)) 32 512 rSum rB (.xmm rA) 0 0 false), l0))
    (hf1 : program.fetch pc1 = some w1) (hd1 : decode w1 = some (.evex (.bcast 64 64 512 rZB (.mem { base := none, index := none, scale := 0, disp := dispZB, rip := true, fs := false }) 0 false), l1))
    (hf2 : program.fetch pc2 = some w2) (hd2 : decode w2 = some (.evex (.op (.pint (.sub 32)) 32 512 rDiff rA (.xmm rB) 0 0 false), l2))
    (hf3 : program.fetch pc3 = some w3) (hd3 : decode w3 = some (.evex (.op (.pint (.muldq true)) 64 512 rE rDiff (.xmm rZB) 0 0 false), l3))
    (hf4 : program.fetch pc4 = some w4) (hd4 : decode w4 = some (.evex (.uop (.shift .srl) 64 512 rT (.xmm rDiff) 0 32 0 false), l4))
    (hf5 : program.fetch pc5 = some w5) (hd5 : decode w5 = some (.evex (.op (.pint (.muldq true)) 64 512 rO rT (.xmm rZB) 0 0 false), l5))
    (hf6 : program.fetch pc6 = some w6) (hd6 : decode w6 = some (.evex (.uop (.shift .srl) 64 512 rE (.xmm rE) 0 32 0 false), l6))
    (hf7 : program.fetch pc7 = some w7) (hd7 : decode w7 = some (.evex (.op (.ternlog 248) 32 512 rE rO (.xmm 0) 0 0 false), l7))
    (hf8 : program.fetch pc8 = some w8) (hd8 : decode w8 = some (.evex (.op (.pint (.mull 32)) 32 512 rDiff rDiff (.mem { base := none, index := none, scale := 0, disp := dispZ, rip := true, fs := false }) 32 0 false), l8))
    (hf9 : program.fetch pc9 = some w9) (hd9 : decode w9 = some (.evex (.op (.pint (.mull 32)) 32 512 rQN rE (.xmm 1) 0 0 false), l9))
    (hf10 : program.fetch pc10 = some w10) (hd10 : decode w10 = some (.evex (.op (.pint (.add 32)) 32 512 rDiff rQN (.xmm rDiff) 0 0 false), l10))
    (heaZB : ((pc1 + l1) % 2 ^ 64 + dispZB % 2 ^ 64) % 2 ^ 64 = roBase + offZB)
    (heaZ : ((pc8 + l8) % 2 ^ 64 + dispZ % 2 ^ 64) % 2 ^ 64 = roBase + offZ)
    (hoffZB : offZB + 8 ≤ roLen) (hoffZ : offZ + 4 ≤ roLen)
    (hroZB : BitVec.ofNat 32 (roReadLE4 offZB) = zb)
    (hroZ : BitVec.ofNat 32 (roReadLE4 offZ) = z)
    (hro : RodataLoaded s.mem)
    (hne : rSum ≠ rA ∧ rSum ≠ rB ∧ rSum ≠ rDiff ∧ rSum ≠ rZB ∧ rSum ≠ rE ∧ rSum ≠ rT ∧ rSum ≠ rO ∧ rSum ≠ rQN ∧
           rZB ≠ rA ∧ rZB ≠ rB ∧ rDiff ≠ rZB ∧ rDiff ≠ rT ∧ rDiff ≠ rO ∧ rE ≠ rDiff ∧ rE ≠ rZB ∧ rT ≠ rZB ∧ rT ≠ rE ∧ rO ≠ rE ∧
           rE ≠ 0 ∧ rT ≠ 0 ∧ rO ≠ 0 ∧ rDiff ≠ 0 ∧ rZB ≠ 0 ∧ rSum ≠ 0 ∧
           rE ≠ 1 ∧ rT ≠ 1 ∧ rO ≠ 1 ∧ rDiff ≠ 1 ∧ rZB ≠ 1 ∧ rSum ≠ 1 ∧ rQN ≠ rDiff)
    (hA : Zmm32 s rA fa) (hB : Zmm32 s rB fb)
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    ∃ s', ExecTo 11 s s' [
      { rip := pc0, mem := [] },
      { rip := pc1, mem := [.read (roBase + offZB) 8] },
      { rip := pc2, mem := [] },
      { rip := pc3, mem := [] }, { rip := pc4, mem := [] }, { rip := pc5, mem := [] },
      { rip := pc6, mem := [] }, { rip := pc7, mem := [] },
      { rip := pc8, mem := [.read (roBase + offZ) 4] },
      { rip := pc9, mem := [] }, { rip := pc10, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc10 + l10) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧
      Zmm32 s' rSum (fun j => fa j + fb j) ∧
      Zmm32 s' rDiff (fun j => shoupMul (fa j - fb j) z zb) ∧
      (∀ m, m ≠ rSum → m ≠ rDiff → m ≠ rZB → m ≠ rE → m ≠ rT → m ≠ rO → m ≠ rQN → s'.zmm m = s.zmm m) := by
  obtain ⟨hSA, hSB, hSD, hSZB, hSE, hST, hSO, hSQN, hZBA, hZBB, hDZB, hDT, hDO, hED, hEZB, hTZB, hTE, hOE,
          hE0, hT0, hO0, hD0, hZB0, hS0, hE1, hT1, hO1, hD1, hZB1, hS1, hQND⟩ := hne
  obtain ⟨s1, ht0, hrip1, hm1, hr1, _, hz1_S, hz1_ne⟩ := exec_evex_op_rr hpc0 (by omega) hrip hf0 hd0 rfl
  rw [h01] at hrip1
  have hSum1 : Zmm32 s1 rSum (fun j => fa j + fb j) := fun j hj => by
    rw [hz1_S, lane32_add _ _ _ fb fa hB hA j hj, BitVec.add_comm]
  obtain ⟨s2, ht1, hrip2, hm2, hr2, _, hz2_ZB, hz2_ne⟩ := exec_evex_bcast_mem (by omega) (by omega) hrip1 hf1 hd1
    (eaNat_rip s1 _ dispZB (roBase + offZB) heaZB) (by unfold roBase roLen at *; omega)
    (by rw [hm1]; exact hro.accessible hoffZB)
  rw [h12] at hrip2
  have hZB2 : ZmmEven32 s2 rZB (fun _ => zb) := fun k hk => by
    rw [hz2_ZB, hm1]; exact rodata_bcast64_zmmEven32 hro hoffZB hroZB k hk
  obtain ⟨s3, ht2, hrip3, hm3, hr3, _, hz3_D, hz3_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip2 hf2 hd2 rfl
  rw [h23] at hrip3
  have hDiff3 : Zmm32 s3 rDiff (fun j => fa j - fb j) := fun j hj => by
    rw [hz3_D]
    exact lane32_sub _ _ _ fa fb (hA.of_zmm_eq (by rw [hz2_ne _ hZBA.symm, hz1_ne _ hSA.symm]))
      (hB.of_zmm_eq (by rw [hz2_ne _ hZBB.symm, hz1_ne _ hSB.symm])) j hj
  obtain ⟨s8, ht37, hrip8, hm8, hr8, _, hQ8, hz8_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => zb) (by omega) h34 h45 h56 h67 (by omega) hrip3
    hf3 hd3 hf4 hd4 hf5 hd5 hf6 hd6 hf7 hd7
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hED hEZB hTZB hTE hOE hE0 hT0 hO0
    hDiff3 (hZB2.of_zmm_eq (hz3_ne _ hDZB.symm)) (fun _ _ => rfl)
    (by show s3.zmm 0 = _; rw [hz3_ne 0 hD0.symm, hz2_ne 0 hZB0.symm, hz1_ne 0 hS0.symm]; exact hz0)
  rw [h78] at hrip8
  have hm8_eq : s8.mem = s.mem := by rw [hm8, hm3, hm2, hm1]
  obtain ⟨s11, ht8a, hrip11, hm11, hr11, _, hOut11, hz11_ne⟩ :=
    exec_shoup_tail3_mem (fz := fun _ => z) (fzb := fun _ => zb) (by omega) h89 h9a hlta hrip8
    hf8 hd8 hf9 hd9 hf10 hd10
    (eaNat_rip s8 _ dispZ (roBase + offZ) heaZ) (Or.inr rfl)
    (by simp only [ne_eq, show (32 : Nat) ≠ 0 by decide, not_false_eq_true, ↓reduceIte]; unfold roBase roLen at *; omega)
    (by simp only [ne_eq, show (32 : Nat) ≠ 0 by decide, not_false_eq_true, ↓reduceIte]; rw [hm8_eq]; exact hro.accessible hoffZ)
    (by simp only [ne_eq, show (32 : Nat) ≠ 0 by decide, not_false_eq_true, ↓reduceIte]; rw [hm8_eq]; exact rodata_memZ32 hro hoffZ hroZ)
    (Or.inr ⟨rfl, rfl⟩) hED.symm hD1 hQND
    (hDiff3.of_zmm_eq (hz8_ne _ hED.symm (by omega) (by omega)))
    hQ8
    (hz1.of_zmm_eq (by rw [hz8_ne 1 hE1.symm hT1.symm hO1.symm, hz3_ne 1 hD1.symm, hz2_ne 1 hZB1.symm, hz1_ne 1 hS1.symm]))
  refine ⟨s11, ?_, hrip11, by rw [hm11, hm8_eq], by rw [hr11, hr8, hr3, hr2, hr1],
    hSum1.of_zmm_eq (by rw [hz11_ne _ hSD hSQN hSD, hz8_ne _ hSE hST hSO, hz3_ne _ hSD, hz2_ne _ hSZB]),
    hOut11, fun m h1 h2 h3 h4 h5 h6 h7 => by rw [hz11_ne m h2 h7 h2, hz8_ne m h4 h5 h6, hz3_ne m h2, hz2_ne m h3, hz1_ne m h1]⟩
  have h := ht0.trans ht1 |>.trans ht2 |>.trans ht37 |>.trans ht8a
  simpa only [List.cons_append, List.nil_append, ne_eq, show (32 : Nat) ≠ 0 by decide, not_false_eq_true, ↓reduceIte] using h

/-- Pattern 3 (11 steps): `add, sub, bcast64 zbar, qhat4, tail4_mem_interleaved(bc=32)` (Layer 3 pair 4). -/
private theorem exec_inv_bfly_mem_inter {s : State}
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 : List Nat}
    {pc0 pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 pc9 pc10 : Nat}
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 : Nat}
    {rA rB rSum rDiff rZB rE rT rO rQN dispZB dispZ offZB offZ : Nat}
    {fa fb : Nat → BitVec 32} {z zb : BitVec 32}
    (hpc0 : 0 < pc0)
    (h01 : pc0 + l0 = pc1) (h12 : pc1 + l1 = pc2) (h23 : pc2 + l2 = pc3)
    (h34 : pc3 + l3 = pc4) (h45 : pc4 + l4 = pc5) (h56 : pc5 + l5 = pc6)
    (h67 : pc6 + l6 = pc7) (h78 : pc7 + l7 = pc8) (h89 : pc8 + l8 = pc9)
    (h9a : pc9 + l9 = pc10) (hlta : pc10 + l10 < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc0)
    (hf0 : program.fetch pc0 = some w0) (hd0 : decode w0 = some (.evex (.op (.pint (.add 32)) 32 512 rSum rB (.xmm rA) 0 0 false), l0))
    (hf1 : program.fetch pc1 = some w1) (hd1 : decode w1 = some (.evex (.op (.pint (.sub 32)) 32 512 rDiff rA (.xmm rB) 0 0 false), l1))
    (hf2 : program.fetch pc2 = some w2) (hd2 : decode w2 = some (.evex (.bcast 64 64 512 rZB (.mem { base := none, index := none, scale := 0, disp := dispZB, rip := true, fs := false }) 0 false), l2))
    (hf3 : program.fetch pc3 = some w3) (hd3 : decode w3 = some (.evex (.op (.pint (.muldq true)) 64 512 rE rDiff (.xmm rZB) 0 0 false), l3))
    (hf4 : program.fetch pc4 = some w4) (hd4 : decode w4 = some (.evex (.uop (.shift .srl) 64 512 rT (.xmm rDiff) 0 32 0 false), l4))
    (hf5 : program.fetch pc5 = some w5) (hd5 : decode w5 = some (.evex (.op (.pint (.muldq true)) 64 512 rO rT (.xmm rZB) 0 0 false), l5))
    (hf6 : program.fetch pc6 = some w6) (hd6 : decode w6 = some (.evex (.uop (.shift .srl) 64 512 rE (.xmm rE) 0 32 0 false), l6))
    (hf7 : program.fetch pc7 = some w7) (hd7 : decode w7 = some (.evex (.op (.pint (.mull 32)) 32 512 rDiff rDiff (.mem { base := none, index := none, scale := 0, disp := dispZ, rip := true, fs := false }) 32 0 false), l7))
    (hf8 : program.fetch pc8 = some w8) (hd8 : decode w8 = some (.evex (.op (.ternlog 248) 32 512 rE rO (.xmm 0) 0 0 false), l8))
    (hf9 : program.fetch pc9 = some w9) (hd9 : decode w9 = some (.evex (.op (.pint (.mull 32)) 32 512 rQN rE (.xmm 1) 0 0 false), l9))
    (hf10 : program.fetch pc10 = some w10) (hd10 : decode w10 = some (.evex (.op (.pint (.add 32)) 32 512 rDiff rQN (.xmm rDiff) 0 0 false), l10))
    (heaZB : ((pc2 + l2) % 2 ^ 64 + dispZB % 2 ^ 64) % 2 ^ 64 = roBase + offZB)
    (heaZ : ((pc7 + l7) % 2 ^ 64 + dispZ % 2 ^ 64) % 2 ^ 64 = roBase + offZ)
    (hoffZB : offZB + 8 ≤ roLen) (hoffZ : offZ + 4 ≤ roLen)
    (hroZB : BitVec.ofNat 32 (roReadLE4 offZB) = zb)
    (hroZ : BitVec.ofNat 32 (roReadLE4 offZ) = z)
    (hro : RodataLoaded s.mem)
    (hne : rSum ≠ rA ∧ rSum ≠ rB ∧ rSum ≠ rDiff ∧ rSum ≠ rZB ∧ rSum ≠ rE ∧ rSum ≠ rT ∧ rSum ≠ rO ∧ rSum ≠ rQN ∧
           rDiff ≠ rZB ∧ rDiff ≠ rT ∧ rDiff ≠ rO ∧ rE ≠ rDiff ∧ rE ≠ rZB ∧ rT ≠ rZB ∧ rT ≠ rE ∧ rO ≠ rE ∧
           rE ≠ 0 ∧ rT ≠ 0 ∧ rO ≠ 0 ∧ rDiff ≠ 0 ∧ rZB ≠ 0 ∧ rSum ≠ 0 ∧
           rE ≠ 1 ∧ rT ≠ 1 ∧ rO ≠ 1 ∧ rDiff ≠ 1 ∧ rZB ≠ 1 ∧ rSum ≠ 1 ∧ rQN ≠ rDiff)
    (hA : Zmm32 s rA fa) (hB : Zmm32 s rB fb)
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    ∃ s', ExecTo 11 s s' [
      { rip := pc0, mem := [] }, { rip := pc1, mem := [] },
      { rip := pc2, mem := [.read (roBase + offZB) 8] },
      { rip := pc3, mem := [] }, { rip := pc4, mem := [] }, { rip := pc5, mem := [] },
      { rip := pc6, mem := [] },
      { rip := pc7, mem := [.read (roBase + offZ) 4] },
      { rip := pc8, mem := [] }, { rip := pc9, mem := [] }, { rip := pc10, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc10 + l10) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧
      Zmm32 s' rSum (fun j => fa j + fb j) ∧
      Zmm32 s' rDiff (fun j => shoupMul (fa j - fb j) z zb) ∧
      (∀ m, m ≠ rSum → m ≠ rDiff → m ≠ rZB → m ≠ rE → m ≠ rT → m ≠ rO → m ≠ rQN → s'.zmm m = s.zmm m) := by
  obtain ⟨hSA, hSB, hSD, hSZB, hSE, hST, hSO, hSQN, hDZB, hDT, hDO, hED, hEZB, hTZB, hTE, hOE,
          hE0, hT0, hO0, hD0, hZB0, hS0, hE1, hT1, hO1, hD1, hZB1, hS1, hQND⟩ := hne
  obtain ⟨s1, ht0, hrip1, hm1, hr1, _, hz1_S, hz1_ne⟩ := exec_evex_op_rr hpc0 (by omega) hrip hf0 hd0 rfl
  rw [h01] at hrip1
  have hSum1 : Zmm32 s1 rSum (fun j => fa j + fb j) := fun j hj => by
    rw [hz1_S, lane32_add _ _ _ fb fa hB hA j hj, BitVec.add_comm]
  obtain ⟨s2, ht1, hrip2, hm2, hr2, _, hz2_D, hz2_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip1 hf1 hd1 rfl
  rw [h12] at hrip2
  have hDiff2 : Zmm32 s2 rDiff (fun j => fa j - fb j) := fun j hj => by
    rw [hz2_D]; exact lane32_sub _ _ _ fa fb (hA.of_zmm_eq (hz1_ne _ hSA.symm)) (hB.of_zmm_eq (hz1_ne _ hSB.symm)) j hj
  obtain ⟨s3, ht2, hrip3, hm3, hr3, _, hz3_ZB, hz3_ne⟩ := exec_evex_bcast_mem (by omega) (by omega) hrip2 hf2 hd2
    (eaNat_rip s2 _ dispZB (roBase + offZB) heaZB) (by unfold roBase roLen at *; omega)
    (by rw [hm2, hm1]; exact hro.accessible hoffZB)
  rw [h23] at hrip3
  have hZB3 : ZmmEven32 s3 rZB (fun _ => zb) := fun k hk => by
    rw [hz3_ZB, hm2, hm1]; exact rodata_bcast64_zmmEven32 hro hoffZB hroZB k hk
  obtain ⟨s7, ht36, hrip7, hm7, hr7, _, hE7, hO7, hz7_ne⟩ :=
    exec_shoup_qhat4 (fzb := fun _ => zb) (by omega) h34 h45 h56 (by omega) hrip3
    hf3 hd3 hf4 hd4 hf5 hd5 hf6 hd6
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hED hEZB hTZB hTE hOE
    (hDiff2.of_zmm_eq (hz3_ne _ hDZB)) hZB3 (fun _ _ => rfl)
  rw [h67] at hrip7
  have hm7_eq : s7.mem = s.mem := by rw [hm7, hm3, hm2, hm1]
  obtain ⟨s11, ht7a, hrip11, hm11, hr11, _, hOut11, hz11_ne⟩ :=
    exec_shoup_tail4_mem_interleaved (fz := fun _ => z) (fzb := fun _ => zb) (by omega) h78 h89 h9a hlta hrip7
    hf7 hd7 hf8 hd8 hf9 hd9 hf10 hd10
    (eaNat_rip s7 _ dispZ (roBase + offZ) heaZ) (Or.inr rfl)
    (by simp only [ne_eq, show (32 : Nat) ≠ 0 by decide, not_false_eq_true, ↓reduceIte]; unfold roBase roLen at *; omega)
    (by simp only [ne_eq, show (32 : Nat) ≠ 0 by decide, not_false_eq_true, ↓reduceIte]; rw [hm7_eq]; exact hro.accessible hoffZ)
    (by simp only [ne_eq, show (32 : Nat) ≠ 0 by decide, not_false_eq_true, ↓reduceIte]; rw [hm7_eq]; exact rodata_memZ32 hro hoffZ hroZ)
    (Or.inr ⟨rfl, rfl⟩) hED.symm hDO hD0 hD1 hE1 hQND
    (hDiff2.of_zmm_eq (by rw [hz7_ne _ hED.symm (by omega) hDO, hz3_ne _ hDZB])) hE7 hO7
    (by show s7.zmm 0 = _; rw [hz7_ne 0 hE0.symm hT0.symm hO0.symm, hz3_ne 0 hZB0.symm, hz2_ne 0 hD0.symm, hz1_ne 0 hS0.symm]; exact hz0)
    (hz1.of_zmm_eq (by rw [hz7_ne 1 hE1.symm hT1.symm hO1.symm, hz3_ne 1 hZB1.symm, hz2_ne 1 hD1.symm, hz1_ne 1 hS1.symm]))
  refine ⟨s11, ?_, hrip11, by rw [hm11, hm7_eq], by rw [hr11, hr7, hr3, hr2, hr1],
    hSum1.of_zmm_eq (by rw [hz11_ne _ hSD hSE hSQN hSD, hz7_ne _ hSE hST hSO, hz3_ne _ hSZB, hz2_ne _ hSD]),
    hOut11, fun m h1 h2 h3 h4 h5 h6 h7 => by rw [hz11_ne m h2 h4 h7 h2, hz7_ne m h4 h5 h6, hz3_ne m h3, hz2_ne m h2, hz1_ne m h1]⟩
  have h := ht0.trans ht1 |>.trans ht2 |>.trans ht36 |>.trans ht7a
  simpa only [List.cons_append, List.nil_append, ne_eq, show (32 : Nat) ≠ 0 by decide, not_false_eq_true, ↓reduceIte] using h

/-! ## Scalar layer chunk-pair bridge lemmas (Layers 3, 2, 1, 0) -/

private theorem invL3_chunk_lo (f : Nat → BitVec 32) {b j : Nat} (hj : j < 16) :
    invL4 f (16 * (2 * b) + j) + invL4 f (16 * (2 * b + 1) + j) = invL3 f (16 * (2 * b) + j) := by
  unfold invL3
  rw [scalarInvLayer_lo (by omega), show 16 * (2 * b) + j + 16 = 16 * (2 * b + 1) + j by omega]

private theorem invL3_chunk_hi (f : Nat → BitVec 32) {b j : Nat} (hj : j < 16) :
    shoupMul (invL4 f (16 * (2 * b) + j) - invL4 f (16 * (2 * b + 1) + j))
      (mlDsaNegZetaStd (15 - b)) (mlDsaNegZetaBar (15 - b)) = invL3 f (16 * (2 * b + 1) + j) := by
  unfold invL3
  rw [scalarInvLayer_hi (by omega),
      show (16 * (2 * b + 1) + j) / (2 * 16) = b by omega,
      show 16 * (2 * b + 1) + j - 16 = 16 * (2 * b) + j by omega]

private theorem invL2_chunk_lo (f : Nat → BitVec 32) {b r j : Nat} (hr : r < 2) (hj : j < 16) :
    invL3 f (16 * (4 * b + r) + j) + invL3 f (16 * (4 * b + r + 2) + j) = invL2 f (16 * (4 * b + r) + j) := by
  unfold invL2
  rw [scalarInvLayer_lo (by omega), show 16 * (4 * b + r) + j + 32 = 16 * (4 * b + r + 2) + j by omega]

private theorem invL2_chunk_hi (f : Nat → BitVec 32) {b r j : Nat} (hr : r < 2) (hj : j < 16) :
    shoupMul (invL3 f (16 * (4 * b + r) + j) - invL3 f (16 * (4 * b + r + 2) + j))
      (mlDsaNegZetaStd (7 - b)) (mlDsaNegZetaBar (7 - b)) = invL2 f (16 * (4 * b + r + 2) + j) := by
  unfold invL2
  rw [scalarInvLayer_hi (by omega),
      show (16 * (4 * b + r + 2) + j) / (2 * 32) = b by omega,
      show 16 * (4 * b + r + 2) + j - 32 = 16 * (4 * b + r) + j by omega]

private theorem invL1_chunk_lo (f : Nat → BitVec 32) {b r j : Nat} (hr : r < 4) (hj : j < 16) :
    invL2 f (16 * (8 * b + r) + j) + invL2 f (16 * (8 * b + r + 4) + j) = invL1 f (16 * (8 * b + r) + j) := by
  unfold invL1
  rw [scalarInvLayer_lo (by omega), show 16 * (8 * b + r) + j + 64 = 16 * (8 * b + r + 4) + j by omega]

private theorem invL1_chunk_hi (f : Nat → BitVec 32) {b r j : Nat} (hr : r < 4) (hj : j < 16) :
    shoupMul (invL2 f (16 * (8 * b + r) + j) - invL2 f (16 * (8 * b + r + 4) + j))
      (mlDsaNegZetaStd (3 - b)) (mlDsaNegZetaBar (3 - b)) = invL1 f (16 * (8 * b + r + 4) + j) := by
  unfold invL1
  rw [scalarInvLayer_hi (by omega),
      show (16 * (8 * b + r + 4) + j) / (2 * 64) = b by omega,
      show 16 * (8 * b + r + 4) + j - 64 = 16 * (8 * b + r) + j by omega]

private theorem invL0_chunk_lo (f : Nat → BitVec 32) {c j : Nat} (hc : c < 8) (hj : j < 16) :
    invL1 f (16 * c + j) + invL1 f (16 * (c + 8) + j) = invL0 f (16 * c + j) := by
  unfold invL0
  rw [scalarInvLayer_lo (by omega), show 16 * c + j + 128 = 16 * (c + 8) + j by omega]

private theorem invL0_chunk_hi (f : Nat → BitVec 32) {c j : Nat} (hc : c < 8) (hj : j < 16) :
    shoupMul (invL1 f (16 * c + j) - invL1 f (16 * (c + 8) + j))
      mlDsaScalingLast mlDsaScalingLastBar = invL0 f (16 * (c + 8) + j) := by
  unfold invL0
  rw [scalarInvLayer_hi (by omega), show 16 * (c + 8) + j - 128 = 16 * c + j by omega]

/-! ## Section 3: Unrolled Layer 3 (120 steps: instructions 108..227) -/

def invNttLayer3LoTrace (F : Nat) : List StepObs := [
  { rip := baseInvNtt + 759, mem := [.read (F + 0) 64] },
  { rip := baseInvNtt + 766, mem := [.read (F + 64) 64] },
  { rip := baseInvNtt + 774, mem := [.read (F + 128) 64] },
  { rip := baseInvNtt + 782, mem := [.read (F + 192) 64] },
  { rip := baseInvNtt + 790, mem := [] }, { rip := baseInvNtt + 796, mem := [] },
  { rip := baseInvNtt + 802, mem := [.read (roBase + 904) 8] },
  { rip := baseInvNtt + 812, mem := [] }, { rip := baseInvNtt + 818, mem := [] },
  { rip := baseInvNtt + 825, mem := [] }, { rip := baseInvNtt + 831, mem := [] },
  { rip := baseInvNtt + 838, mem := [] },
  { rip := baseInvNtt + 845, mem := [.read (roBase + 48) 4] },
  { rip := baseInvNtt + 855, mem := [] }, { rip := baseInvNtt + 861, mem := [] },
  { rip := baseInvNtt + 867, mem := [.write (F + 0) 64] },
  { rip := baseInvNtt + 874, mem := [.write (F + 64) 64] },
  { rip := baseInvNtt + 882, mem := [] }, { rip := baseInvNtt + 888, mem := [] },
  { rip := baseInvNtt + 894, mem := [.read (roBase + 816) 8] },
  { rip := baseInvNtt + 904, mem := [] }, { rip := baseInvNtt + 910, mem := [] },
  { rip := baseInvNtt + 917, mem := [] }, { rip := baseInvNtt + 923, mem := [] },
  { rip := baseInvNtt + 930, mem := [] },
  { rip := baseInvNtt + 937, mem := [.read (roBase + 0) 4] },
  { rip := baseInvNtt + 947, mem := [] }, { rip := baseInvNtt + 953, mem := [] },
  { rip := baseInvNtt + 959, mem := [.write (F + 128) 64] },
  { rip := baseInvNtt + 967, mem := [.write (F + 192) 64] },
  { rip := baseInvNtt + 975, mem := [.read (F + 256) 64] },
  { rip := baseInvNtt + 983, mem := [.read (F + 320) 64] },
  { rip := baseInvNtt + 991, mem := [] }, { rip := baseInvNtt + 997, mem := [] },
  { rip := baseInvNtt + 1003, mem := [.read (roBase + 920) 8] },
  { rip := baseInvNtt + 1013, mem := [] }, { rip := baseInvNtt + 1019, mem := [] },
  { rip := baseInvNtt + 1026, mem := [] }, { rip := baseInvNtt + 1032, mem := [] },
  { rip := baseInvNtt + 1039, mem := [] },
  { rip := baseInvNtt + 1046, mem := [.read (roBase + 56) 4] },
  { rip := baseInvNtt + 1056, mem := [] }, { rip := baseInvNtt + 1062, mem := [] },
  { rip := baseInvNtt + 1068, mem := [.write (F + 256) 64] },
  { rip := baseInvNtt + 1076, mem := [.write (F + 320) 64] },
  { rip := baseInvNtt + 1084, mem := [.read (F + 384) 64] },
  { rip := baseInvNtt + 1092, mem := [.read (F + 448) 64] },
  { rip := baseInvNtt + 1100, mem := [] },
  { rip := baseInvNtt + 1106, mem := [.read (roBase + 872) 8] },
  { rip := baseInvNtt + 1116, mem := [] }, { rip := baseInvNtt + 1122, mem := [] },
  { rip := baseInvNtt + 1128, mem := [] }, { rip := baseInvNtt + 1135, mem := [] },
  { rip := baseInvNtt + 1141, mem := [] }, { rip := baseInvNtt + 1148, mem := [] },
  { rip := baseInvNtt + 1155, mem := [.read (roBase + 12) 4] },
  { rip := baseInvNtt + 1165, mem := [] }, { rip := baseInvNtt + 1171, mem := [] },
  { rip := baseInvNtt + 1177, mem := [.write (F + 384) 64] },
  { rip := baseInvNtt + 1185, mem := [.write (F + 448) 64] }
]

def invNttLayer3HiTrace (F : Nat) : List StepObs := [
  { rip := baseInvNtt + 1193, mem := [.read (F + 512) 64] },
  { rip := baseInvNtt + 1201, mem := [.read (F + 576) 64] },
  { rip := baseInvNtt + 1209, mem := [] }, { rip := baseInvNtt + 1215, mem := [] },
  { rip := baseInvNtt + 1221, mem := [.read (roBase + 776) 8] },
  { rip := baseInvNtt + 1231, mem := [] }, { rip := baseInvNtt + 1237, mem := [] },
  { rip := baseInvNtt + 1244, mem := [] }, { rip := baseInvNtt + 1250, mem := [] },
  { rip := baseInvNtt + 1257, mem := [.read (roBase + 40) 4] },
  { rip := baseInvNtt + 1267, mem := [] }, { rip := baseInvNtt + 1274, mem := [] },
  { rip := baseInvNtt + 1280, mem := [] },
  { rip := baseInvNtt + 1286, mem := [.write (F + 512) 64] },
  { rip := baseInvNtt + 1294, mem := [.write (F + 576) 64] },
  { rip := baseInvNtt + 1302, mem := [.read (F + 640) 64] },
  { rip := baseInvNtt + 1310, mem := [.read (F + 704) 64] },
  { rip := baseInvNtt + 1318, mem := [] }, { rip := baseInvNtt + 1324, mem := [] },
  { rip := baseInvNtt + 1330, mem := [.read (roBase + 768) 8] },
  { rip := baseInvNtt + 1340, mem := [] }, { rip := baseInvNtt + 1346, mem := [] },
  { rip := baseInvNtt + 1353, mem := [] }, { rip := baseInvNtt + 1359, mem := [] },
  { rip := baseInvNtt + 1366, mem := [] },
  { rip := baseInvNtt + 1373, mem := [.read (roBase + 16) 4] },
  { rip := baseInvNtt + 1383, mem := [] }, { rip := baseInvNtt + 1389, mem := [] },
  { rip := baseInvNtt + 1395, mem := [.write (F + 640) 64] },
  { rip := baseInvNtt + 1403, mem := [.write (F + 704) 64] },
  { rip := baseInvNtt + 1411, mem := [.read (F + 768) 64] },
  { rip := baseInvNtt + 1419, mem := [.read (F + 832) 64] },
  { rip := baseInvNtt + 1427, mem := [] }, { rip := baseInvNtt + 1433, mem := [] },
  { rip := baseInvNtt + 1439, mem := [.read (roBase + 800) 8] },
  { rip := baseInvNtt + 1449, mem := [] }, { rip := baseInvNtt + 1455, mem := [] },
  { rip := baseInvNtt + 1462, mem := [] }, { rip := baseInvNtt + 1468, mem := [] },
  { rip := baseInvNtt + 1475, mem := [] },
  { rip := baseInvNtt + 1482, mem := [.read (roBase + 52) 4] },
  { rip := baseInvNtt + 1492, mem := [] }, { rip := baseInvNtt + 1498, mem := [] },
  { rip := baseInvNtt + 1504, mem := [.write (F + 768) 64] },
  { rip := baseInvNtt + 1512, mem := [.write (F + 832) 64] },
  { rip := baseInvNtt + 1520, mem := [.read (F + 896) 64] },
  { rip := baseInvNtt + 1528, mem := [.read (F + 960) 64] },
  { rip := baseInvNtt + 1536, mem := [] },
  { rip := baseInvNtt + 1542, mem := [.read (roBase + 848) 8] },
  { rip := baseInvNtt + 1552, mem := [] }, { rip := baseInvNtt + 1558, mem := [] },
  { rip := baseInvNtt + 1564, mem := [] }, { rip := baseInvNtt + 1571, mem := [] },
  { rip := baseInvNtt + 1577, mem := [] }, { rip := baseInvNtt + 1584, mem := [] },
  { rip := baseInvNtt + 1591, mem := [.read (roBase + 72) 4] },
  { rip := baseInvNtt + 1601, mem := [] }, { rip := baseInvNtt + 1607, mem := [] },
  { rip := baseInvNtt + 1613, mem := [.write (F + 896) 64] },
  { rip := baseInvNtt + 1621, mem := [.write (F + 960) 64] }
]

def invNttLayer3Trace (F : Nat) : List StepObs :=
  invNttLayer3LoTrace F ++ invNttLayer3HiTrace F

private theorem invNtt_layer3_lo
    (s : State) (m0 : Memory) (F : Nat) (f : Nat → BitVec 32)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true) (hF_w : m0.accessible F 1024 true = true)
    (hro0 : RodataLoaded m0) (hF_ro : F + 1024 ≤ roBase ∨ roBase + roLen ≤ F)
    (hrip : s.rip = BitVec.ofNat 64 (baseInvNtt + 759))
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hfom : FrameOnlyMod m0 s.mem F)
    (hArr : MemArray32 s.mem F (invL4 f))
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    ∃ s', ExecTo 60 s s' (invNttLayer3LoTrace F) ∧
      s'.rip = BitVec.ofNat 64 (baseInvNtt + 1193) ∧ s'.regs = s.regs ∧
      FrameOnlyMod m0 s'.mem F ∧
      (∀ c < 16, MemChunk32 s'.mem F c (fun j => (if c < 8 then invL3 f else invL4 f) (16 * c + j))) ∧
      ZmmHi32Mask s' 0 ∧ Zmm32 s' 1 (fun _ => negQ32) := by
  -- Pairs 0 & 1 (108..137): load chunks 0..3
  obtain ⟨s1, ht108, hrip1, hm1, hr1, hC0_1, hz1_ne⟩ := exec_frame_load (by decide) (by decide) hrip (fetch_windowInvNtt 759) decodeInvNtt_108 (c := 0) (by decide) hF_hi hF_al hF_r hr4 hfom (hArr 0 (by decide))
  obtain ⟨s2, ht109, hrip2, hm2, hr2, hC1_2, hz2_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip1) (fetch_windowInvNtt 766) decodeInvNtt_109 (c := 1) (by decide) hF_hi hF_al hF_r (by rw [hr1, hr4]) (by rw [hm1]; exact hfom) (by rw [hm1]; exact hArr 1 (by decide))
  obtain ⟨s3, ht110, hrip3, hm3, hr3, hC2_3, hz3_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip2) (fetch_windowInvNtt 774) decodeInvNtt_110 (c := 2) (by decide) hF_hi hF_al hF_r (by rw [hr2, hr1, hr4]) (by rw [hm2, hm1]; exact hfom) (by rw [hm2, hm1]; exact hArr 2 (by decide))
  obtain ⟨s4, ht111, hrip4, hm4, hr4', hC3_4, hz4_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip3) (fetch_windowInvNtt 782) decodeInvNtt_111 (c := 3) (by decide) hF_hi hF_al hF_r (by rw [hr3, hr2, hr1, hr4]) (by rw [hm3, hm2, hm1]; exact hfom) (by rw [hm3, hm2, hm1]; exact hArr 3 (by decide))
  have hs4_mem : s4.mem = s.mem := by rw [hm4, hm3, hm2, hm1]
  have hs4_regs : s4.regs = s.regs := by rw [hr4', hr3, hr2, hr1]
  have hs4_z0 : ZmmHi32Mask s4 0 := by show s4.zmm 0 = _; rw [hz4_ne 0 (by decide), hz3_ne 0 (by decide), hz2_ne 0 (by decide), hz1_ne 0 (by decide)]; exact hz0
  have hs4_z1 : Zmm32 s4 1 (fun _ => negQ32) := hz1.of_zmm_eq (by rw [hz4_ne 1 (by decide), hz3_ne 1 (by decide), hz2_ne 1 (by decide), hz1_ne 1 (by decide)])
  -- Pair 0 butterfly (112..122) + stores (123..124)
  obtain ⟨s15, ht112_122, hrip15, hm15, hr15, hSum0, hDiff0, hz15_ne⟩ :=
    exec_inv_bfly_mem_std (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip4)
      (fetch_windowInvNtt 790) decodeInvNtt_112 (fetch_windowInvNtt 796) decodeInvNtt_113
      (fetch_windowInvNtt 802) decodeInvNtt_114 (fetch_windowInvNtt 812) decodeInvNtt_115
      (fetch_windowInvNtt 818) decodeInvNtt_116 (fetch_windowInvNtt 825) decodeInvNtt_117
      (fetch_windowInvNtt 831) decodeInvNtt_118 (fetch_windowInvNtt 838) decodeInvNtt_119
      (fetch_windowInvNtt 845) decodeInvNtt_120 (fetch_windowInvNtt 855) decodeInvNtt_121
      (fetch_windowInvNtt 861) decodeInvNtt_122
      (offZB := 904) (offZ := 48) (by decide) (by decide) (by decide) (by decide) ro_nzb15 ro_nz15
      (by rw [hs4_mem]; exact hfom.rodata hro0 hF_ro) (by decide)
      (hC0_1.of_zmm_eq (by rw [hz4_ne 2 (by decide), hz3_ne 2 (by decide), hz2_ne 2 (by decide)]))
      (hC1_2.of_zmm_eq (by rw [hz4_ne 3 (by decide), hz3_ne 3 (by decide)])) hs4_z0 hs4_z1
  obtain ⟨s16, ht123, hrip16, hr16, hfom16, hM0_16, hP16, hz16⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip15) (fetch_windowInvNtt 867) decodeInvNtt_123 (c := 0) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr15, hs4_regs, hr4]) (by rw [hm15, hs4_mem]; exact hfom)
    (hSum0.congr (fun j hj => invL3_chunk_lo f (b := 0) hj))
  obtain ⟨s17, ht124, hrip17, hr17, hfom17, hM1_17, hP17, hz17⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip16) (fetch_windowInvNtt 874) decodeInvNtt_124 (c := 1) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr16, hr15, hs4_regs, hr4]) hfom16
    ((hDiff0.of_zmm_eq (hz16 2)).congr (fun j hj => invL3_chunk_hi f (b := 0) hj))
  have hs17_regs : s17.regs = s.regs := by rw [hr17, hr16, hr15, hs4_regs]
  have hs17_z : ∀ m, m = 0 ∨ m = 1 ∨ m = 4 ∨ m = 5 → s17.zmm m = s4.zmm m := fun m hm => by
    rw [hz17, hz16, hz15_ne m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  -- Pair 1 butterfly (125..135) + stores (136..137)
  obtain ⟨s28, ht125_135, hrip28, hm28, hr28, hSum1, hDiff1, hz28_ne⟩ :=
    exec_inv_bfly_mem_std (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip17)
      (fetch_windowInvNtt 882) decodeInvNtt_125 (fetch_windowInvNtt 888) decodeInvNtt_126
      (fetch_windowInvNtt 894) decodeInvNtt_127 (fetch_windowInvNtt 904) decodeInvNtt_128
      (fetch_windowInvNtt 910) decodeInvNtt_129 (fetch_windowInvNtt 917) decodeInvNtt_130
      (fetch_windowInvNtt 923) decodeInvNtt_131 (fetch_windowInvNtt 930) decodeInvNtt_132
      (fetch_windowInvNtt 937) decodeInvNtt_133 (fetch_windowInvNtt 947) decodeInvNtt_134
      (fetch_windowInvNtt 953) decodeInvNtt_135
      (offZB := 816) (offZ := 0) (by decide) (by decide) (by decide) (by decide) ro_nzb14 ro_nz14
      (hfom17.rodata hro0 hF_ro) (by decide)
      (hC2_3.of_zmm_eq (by rw [hs17_z 4 (by omega), hz4_ne 4 (by decide)]))
      (hC3_4.of_zmm_eq (hs17_z 5 (by omega)))
      (by show s17.zmm 0 = _; rw [hs17_z 0 (by omega)]; exact hs4_z0)
      (hs4_z1.of_zmm_eq (hs17_z 1 (by omega)))
  obtain ⟨s29, ht136, hrip29, hr29, hfom29, hM2_29, hP29, hz29⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip28) (fetch_windowInvNtt 959) decodeInvNtt_136 (c := 2) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr28, hs17_regs, hr4]) (by rw [hm28]; exact hfom17)
    (hSum1.congr (fun j hj => invL3_chunk_lo f (b := 1) hj))
  obtain ⟨s30, ht137, hrip30, hr30, hfom30, hM3_30, hP30, hz30⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip29) (fetch_windowInvNtt 967) decodeInvNtt_137 (c := 3) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr29, hr28, hs17_regs, hr4]) hfom29
    ((hDiff1.of_zmm_eq (hz29 3)).congr (fun j hj => invL3_chunk_hi f (b := 1) hj))
  have hs30_regs : s30.regs = s.regs := by rw [hr30, hr29, hr28, hs17_regs]
  have hs30_z0 : ZmmHi32Mask s30 0 := by show s30.zmm 0 = _; rw [hz30, hz29, hz28_ne 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs17_z 0 (by omega)]; exact hs4_z0
  have hs30_z1 : Zmm32 s30 1 (fun _ => negQ32) := hs4_z1.of_zmm_eq (by rw [hz30, hz29, hz28_ne 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs17_z 1 (by omega)])
  have hM30_unch : ∀ c, 4 ≤ c → c < 16 → MemChunk32 s30.mem F c (fun j => invL4 f (16 * c + j)) := fun c hge hlt =>
    hP30 c (by omega) _ (hP29 c (by omega) _ (by rw [hm28]; exact hP17 c (by omega) _ (hP16 c (by omega) _ (by rw [hm15, hs4_mem]; exact hArr c hlt))))
  -- Pair 2 (138..152): chunks 4, 5
  obtain ⟨s31, ht138, hrip31, hm31, hr31, hC4_31, hz31_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip30) (fetch_windowInvNtt 975) decodeInvNtt_138 (c := 4) (by decide) hF_hi hF_al hF_r (by rw [hs30_regs, hr4]) hfom30 (hM30_unch 4 (by decide) (by decide))
  obtain ⟨s32, ht139, hrip32, hm32, hr32, hC5_32, hz32_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip31) (fetch_windowInvNtt 983) decodeInvNtt_139 (c := 5) (by decide) hF_hi hF_al hF_r (by rw [hr31, hs30_regs, hr4]) (by rw [hm31]; exact hfom30) (by rw [hm31]; exact hM30_unch 5 (by decide) (by decide))
  obtain ⟨s43, ht140_150, hrip43, hm43, hr43, hSum2, hDiff2, hz43_ne⟩ :=
    exec_inv_bfly_mem_std (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip32)
      (fetch_windowInvNtt 991) decodeInvNtt_140 (fetch_windowInvNtt 997) decodeInvNtt_141
      (fetch_windowInvNtt 1003) decodeInvNtt_142 (fetch_windowInvNtt 1013) decodeInvNtt_143
      (fetch_windowInvNtt 1019) decodeInvNtt_144 (fetch_windowInvNtt 1026) decodeInvNtt_145
      (fetch_windowInvNtt 1032) decodeInvNtt_146 (fetch_windowInvNtt 1039) decodeInvNtt_147
      (fetch_windowInvNtt 1046) decodeInvNtt_148 (fetch_windowInvNtt 1056) decodeInvNtt_149
      (fetch_windowInvNtt 1062) decodeInvNtt_150
      (offZB := 920) (offZ := 56) (by decide) (by decide) (by decide) (by decide) ro_nzb13 ro_nz13
      (by rw [hm32, hm31]; exact hfom30.rodata hro0 hF_ro) (by decide)
      (hC4_31.of_zmm_eq (hz32_ne 2 (by decide))) hC5_32
      (by show s32.zmm 0 = _; rw [hz32_ne 0 (by decide), hz31_ne 0 (by decide)]; exact hs30_z0)
      (hs30_z1.of_zmm_eq (by rw [hz32_ne 1 (by decide), hz31_ne 1 (by decide)]))
  obtain ⟨s44, ht151, hrip44, hr44, hfom44, hM4_44, hP44, hz44⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip43) (fetch_windowInvNtt 1068) decodeInvNtt_151 (c := 4) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr43, hr32, hr31, hs30_regs, hr4]) (by rw [hm43, hm32, hm31]; exact hfom30)
    (hSum2.congr (fun j hj => invL3_chunk_lo f (b := 2) hj))
  obtain ⟨s45, ht152, hrip45, hr45, hfom45, hM5_45, hP45, hz45⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip44) (fetch_windowInvNtt 1076) decodeInvNtt_152 (c := 5) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr44, hr43, hr32, hr31, hs30_regs, hr4]) hfom44
    ((hDiff2.of_zmm_eq (hz44 2)).congr (fun j hj => invL3_chunk_hi f (b := 2) hj))
  have hs45_regs : s45.regs = s.regs := by rw [hr45, hr44, hr43, hr32, hr31, hs30_regs]
  have hs45_z0 : ZmmHi32Mask s45 0 := by show s45.zmm 0 = _; rw [hz45, hz44, hz43_ne 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz32_ne 0 (by decide), hz31_ne 0 (by decide)]; exact hs30_z0
  have hs45_z1 : Zmm32 s45 1 (fun _ => negQ32) := hs30_z1.of_zmm_eq (by rw [hz45, hz44, hz43_ne 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz32_ne 1 (by decide), hz31_ne 1 (by decide)])
  have hM45_unch : ∀ c, 6 ≤ c → c < 16 → MemChunk32 s45.mem F c (fun j => invL4 f (16 * c + j)) := fun c hge hlt =>
    hP45 c (by omega) _ (hP44 c (by omega) _ (by rw [hm43, hm32, hm31]; exact hM30_unch c (by omega) hlt))
  -- Pair 3 (153..167): chunks 6, 7 (bcast64 before sub!)
  obtain ⟨s46, ht153, hrip46, hm46, hr46, hC6_46, hz46_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip45) (fetch_windowInvNtt 1084) decodeInvNtt_153 (c := 6) (by decide) hF_hi hF_al hF_r (by rw [hs45_regs, hr4]) hfom45 (hM45_unch 6 (by decide) (by decide))
  obtain ⟨s47, ht154, hrip47, hm47, hr47, hC7_47, hz47_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip46) (fetch_windowInvNtt 1092) decodeInvNtt_154 (c := 7) (by decide) hF_hi hF_al hF_r (by rw [hr46, hs45_regs, hr4]) (by rw [hm46]; exact hfom45) (by rw [hm46]; exact hM45_unch 7 (by decide) (by decide))
  obtain ⟨s58, ht155_165, hrip58, hm58, hr58, hSum3, hDiff3, hz58_ne⟩ :=
    exec_inv_bfly_mem_bmid (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip47)
      (fetch_windowInvNtt 1100) decodeInvNtt_155 (fetch_windowInvNtt 1106) decodeInvNtt_156
      (fetch_windowInvNtt 1116) decodeInvNtt_157 (fetch_windowInvNtt 1122) decodeInvNtt_158
      (fetch_windowInvNtt 1128) decodeInvNtt_159 (fetch_windowInvNtt 1135) decodeInvNtt_160
      (fetch_windowInvNtt 1141) decodeInvNtt_161 (fetch_windowInvNtt 1148) decodeInvNtt_162
      (fetch_windowInvNtt 1155) decodeInvNtt_163 (fetch_windowInvNtt 1165) decodeInvNtt_164
      (fetch_windowInvNtt 1171) decodeInvNtt_165
      (offZB := 872) (offZ := 12) (by decide) (by decide) (by decide) (by decide) ro_nzb12 ro_nz12
      (by rw [hm47, hm46]; exact hfom45.rodata hro0 hF_ro) (by decide)
      (hC6_46.of_zmm_eq (hz47_ne 2 (by decide))) hC7_47
      (by show s47.zmm 0 = _; rw [hz47_ne 0 (by decide), hz46_ne 0 (by decide)]; exact hs45_z0)
      (hs45_z1.of_zmm_eq (by rw [hz47_ne 1 (by decide), hz46_ne 1 (by decide)]))
  obtain ⟨s59, ht166, hrip59, hr59, hfom59, hM6_59, hP59, hz59⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip58) (fetch_windowInvNtt 1177) decodeInvNtt_166 (c := 6) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr58, hr47, hr46, hs45_regs, hr4]) (by rw [hm58, hm47, hm46]; exact hfom45)
    (hSum3.congr (fun j hj => invL3_chunk_lo f (b := 3) hj))
  obtain ⟨s60, ht167, hrip60, hr60, hfom60, hM7_60, hP60, hz60⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip59) (fetch_windowInvNtt 1185) decodeInvNtt_167 (c := 7) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr59, hr58, hr47, hr46, hs45_regs, hr4]) hfom59
    ((hDiff3.of_zmm_eq (hz59 2)).congr (fun j hj => invL3_chunk_hi f (b := 3) hj))
  refine ⟨s60, ?_, rip_norm hrip60, by rw [hr60, hr59, hr58, hr47, hr46, hs45_regs], hfom60, ?_,
    by show s60.zmm 0 = _; rw [hz60, hz59, hz58_ne 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz47_ne 0 (by decide), hz46_ne 0 (by decide)]; exact hs45_z0,
    hs45_z1.of_zmm_eq (by rw [hz60, hz59, hz58_ne 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz47_ne 1 (by decide), hz46_ne 1 (by decide)])⟩
  · have hA := ht108.trans ht109 |>.trans ht110 |>.trans ht111 |>.trans ht112_122 |>.trans ht123 |>.trans ht124
      |>.trans ht125_135 |>.trans ht136 |>.trans ht137
    have hB := ht138.trans ht139 |>.trans ht140_150 |>.trans ht151 |>.trans ht152
      |>.trans ht153 |>.trans ht154 |>.trans ht155_165 |>.trans ht166 |>.trans ht167
    have hAll := hA.trans hB
    simpa only [invNttLayer3LoTrace, List.cons_append, List.nil_append] using hAll
  · intro c hc
    by_cases hlt : c < 8
    · simp only [hlt, ↓reduceIte]
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hP60 0 (by decide) _ (hP59 0 (by decide) _ (by rw [hm58, hm47, hm46]; exact hP45 0 (by decide) _ (hP44 0 (by decide) _ (by rw [hm43, hm32, hm31]; exact hP30 0 (by decide) _ (hP29 0 (by decide) _ (by rw [hm28]; exact hP17 0 (by decide) _ hM0_16))))))
      · exact hP60 1 (by decide) _ (hP59 1 (by decide) _ (by rw [hm58, hm47, hm46]; exact hP45 1 (by decide) _ (hP44 1 (by decide) _ (by rw [hm43, hm32, hm31]; exact hP30 1 (by decide) _ (hP29 1 (by decide) _ (by rw [hm28]; exact hM1_17))))))
      · exact hP60 2 (by decide) _ (hP59 2 (by decide) _ (by rw [hm58, hm47, hm46]; exact hP45 2 (by decide) _ (hP44 2 (by decide) _ (by rw [hm43, hm32, hm31]; exact hP30 2 (by decide) _ hM2_29))))
      · exact hP60 3 (by decide) _ (hP59 3 (by decide) _ (by rw [hm58, hm47, hm46]; exact hP45 3 (by decide) _ (hP44 3 (by decide) _ (by rw [hm43, hm32, hm31]; exact hM3_30))))
      · exact hP60 4 (by decide) _ (hP59 4 (by decide) _ (by rw [hm58, hm47, hm46]; exact hP45 4 (by decide) _ hM4_44))
      · exact hP60 5 (by decide) _ (hP59 5 (by decide) _ (by rw [hm58, hm47, hm46]; exact hM5_45))
      · exact hP60 6 (by decide) _ hM6_59
      · exact hM7_60
    · simp only [hlt, ↓reduceIte]
      exact hP60 c (by omega) _ (hP59 c (by omega) _ (by rw [hm58, hm47, hm46]; exact hM45_unch c (by omega) hc))

private theorem invNtt_layer3_hi
    (s : State) (m0 : Memory) (F : Nat) (f : Nat → BitVec 32)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true) (hF_w : m0.accessible F 1024 true = true)
    (hro0 : RodataLoaded m0) (hF_ro : F + 1024 ≤ roBase ∨ roBase + roLen ≤ F)
    (hrip : s.rip = BitVec.ofNat 64 (baseInvNtt + 1193))
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hfom : FrameOnlyMod m0 s.mem F)
    (hArr : ∀ c < 16, MemChunk32 s.mem F c (fun j => (if c < 8 then invL3 f else invL4 f) (16 * c + j)))
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    ∃ s', ExecTo 60 s s' (invNttLayer3HiTrace F) ∧
      s'.rip = BitVec.ofNat 64 (baseInvNtt + 1629) ∧ s'.regs = s.regs ∧
      FrameOnlyMod m0 s'.mem F ∧
      MemArray32 s'.mem F (invL3 f) ∧
      ZmmHi32Mask s' 0 ∧ Zmm32 s' 1 (fun _ => negQ32) := by
  have hArrHi : ∀ c, 8 ≤ c → c < 16 → MemChunk32 s.mem F c (fun j => invL4 f (16 * c + j)) := fun c hge hlt => by
    have h := hArr c hlt; simp only [show ¬(c < 8) by omega, ↓reduceIte] at h; exact h
  -- Pair 4 (168..182): chunks 8, 9 (interleaved!)
  obtain ⟨s1, ht168, hrip1, hm1, hr1, hC8_1, hz1_ne⟩ := exec_frame_load (by decide) (by decide) hrip (fetch_windowInvNtt 1193) decodeInvNtt_168 (c := 8) (by decide) hF_hi hF_al hF_r hr4 hfom (hArrHi 8 (by decide) (by decide))
  obtain ⟨s2, ht169, hrip2, hm2, hr2, hC9_2, hz2_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip1) (fetch_windowInvNtt 1201) decodeInvNtt_169 (c := 9) (by decide) hF_hi hF_al hF_r (by rw [hr1, hr4]) (by rw [hm1]; exact hfom) (by rw [hm1]; exact hArrHi 9 (by decide) (by decide))
  obtain ⟨s13, ht170_180, hrip13, hm13, hr13, hSum4, hDiff4, hz13_ne⟩ :=
    exec_inv_bfly_mem_inter (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip2)
      (fetch_windowInvNtt 1209) decodeInvNtt_170 (fetch_windowInvNtt 1215) decodeInvNtt_171
      (fetch_windowInvNtt 1221) decodeInvNtt_172 (fetch_windowInvNtt 1231) decodeInvNtt_173
      (fetch_windowInvNtt 1237) decodeInvNtt_174 (fetch_windowInvNtt 1244) decodeInvNtt_175
      (fetch_windowInvNtt 1250) decodeInvNtt_176 (fetch_windowInvNtt 1257) decodeInvNtt_177
      (fetch_windowInvNtt 1267) decodeInvNtt_178 (fetch_windowInvNtt 1274) decodeInvNtt_179
      (fetch_windowInvNtt 1280) decodeInvNtt_180
      (offZB := 776) (offZ := 40) (by decide) (by decide) (by decide) (by decide) ro_nzb11 ro_nz11
      (by rw [hm2, hm1]; exact hfom.rodata hro0 hF_ro) (by decide)
      (hC8_1.of_zmm_eq (hz2_ne 2 (by decide))) hC9_2
      (by show s2.zmm 0 = _; rw [hz2_ne 0 (by decide), hz1_ne 0 (by decide)]; exact hz0)
      (hz1.of_zmm_eq (by rw [hz2_ne 1 (by decide), hz1_ne 1 (by decide)]))
  obtain ⟨s14, ht181, hrip14, hr14, hfom14, hM8_14, hP14, hz14⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip13) (fetch_windowInvNtt 1286) decodeInvNtt_181 (c := 8) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr13, hr2, hr1, hr4]) (by rw [hm13, hm2, hm1]; exact hfom)
    (hSum4.congr (fun j hj => invL3_chunk_lo f (b := 4) hj))
  obtain ⟨s15, ht182, hrip15, hr15, hfom15, hM9_15, hP15, hz15⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip14) (fetch_windowInvNtt 1294) decodeInvNtt_182 (c := 9) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr14, hr13, hr2, hr1, hr4]) hfom14
    ((hDiff4.of_zmm_eq (hz14 2)).congr (fun j hj => invL3_chunk_hi f (b := 4) hj))
  have hs15_regs : s15.regs = s.regs := by rw [hr15, hr14, hr13, hr2, hr1]
  have hs15_z0 : ZmmHi32Mask s15 0 := by show s15.zmm 0 = _; rw [hz15, hz14, hz13_ne 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz2_ne 0 (by decide), hz1_ne 0 (by decide)]; exact hz0
  have hs15_z1 : Zmm32 s15 1 (fun _ => negQ32) := hz1.of_zmm_eq (by rw [hz15, hz14, hz13_ne 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz2_ne 1 (by decide), hz1_ne 1 (by decide)])
  have hM15_hi : ∀ c, 10 ≤ c → c < 16 → MemChunk32 s15.mem F c (fun j => invL4 f (16 * c + j)) := fun c hge hlt =>
    hP15 c (by omega) _ (hP14 c (by omega) _ (by rw [hm13, hm2, hm1]; exact hArrHi c (by omega) hlt))
  -- Pair 5 (183..197): chunks 10, 11
  obtain ⟨s16, ht183, hrip16, hm16, hr16, hC10_16, hz16_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip15) (fetch_windowInvNtt 1302) decodeInvNtt_183 (c := 10) (by decide) hF_hi hF_al hF_r (by rw [hs15_regs, hr4]) hfom15 (hM15_hi 10 (by decide) (by decide))
  obtain ⟨s17, ht184, hrip17, hm17, hr17, hC11_17, hz17_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip16) (fetch_windowInvNtt 1310) decodeInvNtt_184 (c := 11) (by decide) hF_hi hF_al hF_r (by rw [hr16, hs15_regs, hr4]) (by rw [hm16]; exact hfom15) (by rw [hm16]; exact hM15_hi 11 (by decide) (by decide))
  obtain ⟨s28, ht185_195, hrip28, hm28, hr28, hSum5, hDiff5, hz28_ne⟩ :=
    exec_inv_bfly_mem_std (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip17)
      (fetch_windowInvNtt 1318) decodeInvNtt_185 (fetch_windowInvNtt 1324) decodeInvNtt_186
      (fetch_windowInvNtt 1330) decodeInvNtt_187 (fetch_windowInvNtt 1340) decodeInvNtt_188
      (fetch_windowInvNtt 1346) decodeInvNtt_189 (fetch_windowInvNtt 1353) decodeInvNtt_190
      (fetch_windowInvNtt 1359) decodeInvNtt_191 (fetch_windowInvNtt 1366) decodeInvNtt_192
      (fetch_windowInvNtt 1373) decodeInvNtt_193 (fetch_windowInvNtt 1383) decodeInvNtt_194
      (fetch_windowInvNtt 1389) decodeInvNtt_195
      (offZB := 768) (offZ := 16) (by decide) (by decide) (by decide) (by decide) ro_nzb10 ro_nz10
      (by rw [hm17, hm16]; exact hfom15.rodata hro0 hF_ro) (by decide)
      (hC10_16.of_zmm_eq (hz17_ne 2 (by decide))) hC11_17
      (by show s17.zmm 0 = _; rw [hz17_ne 0 (by decide), hz16_ne 0 (by decide)]; exact hs15_z0)
      (hs15_z1.of_zmm_eq (by rw [hz17_ne 1 (by decide), hz16_ne 1 (by decide)]))
  obtain ⟨s29, ht196, hrip29, hr29, hfom29, hM10_29, hP29, hz29⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip28) (fetch_windowInvNtt 1395) decodeInvNtt_196 (c := 10) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr28, hr17, hr16, hs15_regs, hr4]) (by rw [hm28, hm17, hm16]; exact hfom15)
    (hSum5.congr (fun j hj => invL3_chunk_lo f (b := 5) hj))
  obtain ⟨s30, ht197, hrip30, hr30, hfom30, hM11_30, hP30, hz30⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip29) (fetch_windowInvNtt 1403) decodeInvNtt_197 (c := 11) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr29, hr28, hr17, hr16, hs15_regs, hr4]) hfom29
    ((hDiff5.of_zmm_eq (hz29 2)).congr (fun j hj => invL3_chunk_hi f (b := 5) hj))
  have hs30_regs : s30.regs = s.regs := by rw [hr30, hr29, hr28, hr17, hr16, hs15_regs]
  have hs30_z0 : ZmmHi32Mask s30 0 := by show s30.zmm 0 = _; rw [hz30, hz29, hz28_ne 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz17_ne 0 (by decide), hz16_ne 0 (by decide)]; exact hs15_z0
  have hs30_z1 : Zmm32 s30 1 (fun _ => negQ32) := hs15_z1.of_zmm_eq (by rw [hz30, hz29, hz28_ne 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz17_ne 1 (by decide), hz16_ne 1 (by decide)])
  have hM30_hi : ∀ c, 12 ≤ c → c < 16 → MemChunk32 s30.mem F c (fun j => invL4 f (16 * c + j)) := fun c hge hlt =>
    hP30 c (by omega) _ (hP29 c (by omega) _ (by rw [hm28, hm17, hm16]; exact hM15_hi c (by omega) hlt))
  -- Pair 6 (198..212): chunks 12, 13
  obtain ⟨s31, ht198, hrip31, hm31, hr31, hC12_31, hz31_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip30) (fetch_windowInvNtt 1411) decodeInvNtt_198 (c := 12) (by decide) hF_hi hF_al hF_r (by rw [hs30_regs, hr4]) hfom30 (hM30_hi 12 (by decide) (by decide))
  obtain ⟨s32, ht199, hrip32, hm32, hr32, hC13_32, hz32_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip31) (fetch_windowInvNtt 1419) decodeInvNtt_199 (c := 13) (by decide) hF_hi hF_al hF_r (by rw [hr31, hs30_regs, hr4]) (by rw [hm31]; exact hfom30) (by rw [hm31]; exact hM30_hi 13 (by decide) (by decide))
  obtain ⟨s43, ht200_210, hrip43, hm43, hr43, hSum6, hDiff6, hz43_ne⟩ :=
    exec_inv_bfly_mem_std (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip32)
      (fetch_windowInvNtt 1427) decodeInvNtt_200 (fetch_windowInvNtt 1433) decodeInvNtt_201
      (fetch_windowInvNtt 1439) decodeInvNtt_202 (fetch_windowInvNtt 1449) decodeInvNtt_203
      (fetch_windowInvNtt 1455) decodeInvNtt_204 (fetch_windowInvNtt 1462) decodeInvNtt_205
      (fetch_windowInvNtt 1468) decodeInvNtt_206 (fetch_windowInvNtt 1475) decodeInvNtt_207
      (fetch_windowInvNtt 1482) decodeInvNtt_208 (fetch_windowInvNtt 1492) decodeInvNtt_209
      (fetch_windowInvNtt 1498) decodeInvNtt_210
      (offZB := 800) (offZ := 52) (by decide) (by decide) (by decide) (by decide) ro_nzb9 ro_nz9
      (by rw [hm32, hm31]; exact hfom30.rodata hro0 hF_ro) (by decide)
      (hC12_31.of_zmm_eq (hz32_ne 2 (by decide))) hC13_32
      (by show s32.zmm 0 = _; rw [hz32_ne 0 (by decide), hz31_ne 0 (by decide)]; exact hs30_z0)
      (hs30_z1.of_zmm_eq (by rw [hz32_ne 1 (by decide), hz31_ne 1 (by decide)]))
  obtain ⟨s44, ht211, hrip44, hr44, hfom44, hM12_44, hP44, hz44⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip43) (fetch_windowInvNtt 1504) decodeInvNtt_211 (c := 12) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr43, hr32, hr31, hs30_regs, hr4]) (by rw [hm43, hm32, hm31]; exact hfom30)
    (hSum6.congr (fun j hj => invL3_chunk_lo f (b := 6) hj))
  obtain ⟨s45, ht212, hrip45, hr45, hfom45, hM13_45, hP45, hz45⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip44) (fetch_windowInvNtt 1512) decodeInvNtt_212 (c := 13) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr44, hr43, hr32, hr31, hs30_regs, hr4]) hfom44
    ((hDiff6.of_zmm_eq (hz44 2)).congr (fun j hj => invL3_chunk_hi f (b := 6) hj))
  have hs45_regs : s45.regs = s.regs := by rw [hr45, hr44, hr43, hr32, hr31, hs30_regs]
  have hs45_z0 : ZmmHi32Mask s45 0 := by show s45.zmm 0 = _; rw [hz45, hz44, hz43_ne 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz32_ne 0 (by decide), hz31_ne 0 (by decide)]; exact hs30_z0
  have hs45_z1 : Zmm32 s45 1 (fun _ => negQ32) := hs30_z1.of_zmm_eq (by rw [hz45, hz44, hz43_ne 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz32_ne 1 (by decide), hz31_ne 1 (by decide)])
  have hM45_hi : ∀ c, 14 ≤ c → c < 16 → MemChunk32 s45.mem F c (fun j => invL4 f (16 * c + j)) := fun c hge hlt =>
    hP45 c (by omega) _ (hP44 c (by omega) _ (by rw [hm43, hm32, hm31]; exact hM30_hi c (by omega) hlt))
  -- Pair 7 (213..227): chunks 14, 15 (bcast64 before sub!)
  obtain ⟨s46, ht213, hrip46, hm46, hr46, hC14_46, hz46_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip45) (fetch_windowInvNtt 1520) decodeInvNtt_213 (c := 14) (by decide) hF_hi hF_al hF_r (by rw [hs45_regs, hr4]) hfom45 (hM45_hi 14 (by decide) (by decide))
  obtain ⟨s47, ht214, hrip47, hm47, hr47, hC15_47, hz47_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip46) (fetch_windowInvNtt 1528) decodeInvNtt_214 (c := 15) (by decide) hF_hi hF_al hF_r (by rw [hr46, hs45_regs, hr4]) (by rw [hm46]; exact hfom45) (by rw [hm46]; exact hM45_hi 15 (by decide) (by decide))
  obtain ⟨s58, ht215_225, hrip58, hm58, hr58, hSum7, hDiff7, hz58_ne⟩ :=
    exec_inv_bfly_mem_bmid (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip47)
      (fetch_windowInvNtt 1536) decodeInvNtt_215 (fetch_windowInvNtt 1542) decodeInvNtt_216
      (fetch_windowInvNtt 1552) decodeInvNtt_217 (fetch_windowInvNtt 1558) decodeInvNtt_218
      (fetch_windowInvNtt 1564) decodeInvNtt_219 (fetch_windowInvNtt 1571) decodeInvNtt_220
      (fetch_windowInvNtt 1577) decodeInvNtt_221 (fetch_windowInvNtt 1584) decodeInvNtt_222
      (fetch_windowInvNtt 1591) decodeInvNtt_223 (fetch_windowInvNtt 1601) decodeInvNtt_224
      (fetch_windowInvNtt 1607) decodeInvNtt_225
      (offZB := 848) (offZ := 72) (by decide) (by decide) (by decide) (by decide) ro_nzb8 ro_nz8
      (by rw [hm47, hm46]; exact hfom45.rodata hro0 hF_ro) (by decide)
      (hC14_46.of_zmm_eq (hz47_ne 2 (by decide))) hC15_47
      (by show s47.zmm 0 = _; rw [hz47_ne 0 (by decide), hz46_ne 0 (by decide)]; exact hs45_z0)
      (hs45_z1.of_zmm_eq (by rw [hz47_ne 1 (by decide), hz46_ne 1 (by decide)]))
  obtain ⟨s59, ht226, hrip59, hr59, hfom59, hM14_59, hP59, hz59⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip58) (fetch_windowInvNtt 1613) decodeInvNtt_226 (c := 14) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr58, hr47, hr46, hs45_regs, hr4]) (by rw [hm58, hm47, hm46]; exact hfom45)
    (hSum7.congr (fun j hj => invL3_chunk_lo f (b := 7) hj))
  obtain ⟨s60, ht227, hrip60, hr60, hfom60, hM15_60, hP60, hz60⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip59) (fetch_windowInvNtt 1621) decodeInvNtt_227 (c := 15) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr59, hr58, hr47, hr46, hs45_regs, hr4]) hfom59
    ((hDiff7.of_zmm_eq (hz59 2)).congr (fun j hj => invL3_chunk_hi f (b := 7) hj))
  refine ⟨s60, ?_, rip_norm hrip60, by rw [hr60, hr59, hr58, hr47, hr46, hs45_regs], hfom60, ?_,
    by show s60.zmm 0 = _; rw [hz60, hz59, hz58_ne 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz47_ne 0 (by decide), hz46_ne 0 (by decide)]; exact hs45_z0,
    hs45_z1.of_zmm_eq (by rw [hz60, hz59, hz58_ne 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz47_ne 1 (by decide), hz46_ne 1 (by decide)])⟩
  · have hA := ht168.trans ht169 |>.trans ht170_180 |>.trans ht181 |>.trans ht182
      |>.trans ht183 |>.trans ht184 |>.trans ht185_195 |>.trans ht196 |>.trans ht197
    have hB := ht198.trans ht199 |>.trans ht200_210 |>.trans ht211 |>.trans ht212
      |>.trans ht213 |>.trans ht214 |>.trans ht215_225 |>.trans ht226 |>.trans ht227
    have hAll := hA.trans hB
    simpa only [invNttLayer3HiTrace, List.cons_append, List.nil_append] using hAll
  · intro c hc
    by_cases hlt : c < 8
    · have h0 := hArr c hc; simp only [hlt, ↓reduceIte] at h0
      exact hP60 c (by omega) _ (hP59 c (by omega) _ (by rw [hm58, hm47, hm46]; exact hP45 c (by omega) _ (hP44 c (by omega) _ (by rw [hm43, hm32, hm31]; exact hP30 c (by omega) _ (hP29 c (by omega) _ (by rw [hm28, hm17, hm16]; exact hP15 c (by omega) _ (hP14 c (by omega) _ (by rw [hm13, hm2, hm1]; exact h0))))))))
    · rcases (show c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hP60 8 (by decide) _ (hP59 8 (by decide) _ (by rw [hm58, hm47, hm46]; exact hP45 8 (by decide) _ (hP44 8 (by decide) _ (by rw [hm43, hm32, hm31]; exact hP30 8 (by decide) _ (hP29 8 (by decide) _ (by rw [hm28, hm17, hm16]; exact hP15 8 (by decide) _ hM8_14))))))
      · exact hP60 9 (by decide) _ (hP59 9 (by decide) _ (by rw [hm58, hm47, hm46]; exact hP45 9 (by decide) _ (hP44 9 (by decide) _ (by rw [hm43, hm32, hm31]; exact hP30 9 (by decide) _ (hP29 9 (by decide) _ (by rw [hm28, hm17, hm16]; exact hM9_15))))))
      · exact hP60 10 (by decide) _ (hP59 10 (by decide) _ (by rw [hm58, hm47, hm46]; exact hP45 10 (by decide) _ (hP44 10 (by decide) _ (by rw [hm43, hm32, hm31]; exact hP30 10 (by decide) _ hM10_29))))
      · exact hP60 11 (by decide) _ (hP59 11 (by decide) _ (by rw [hm58, hm47, hm46]; exact hP45 11 (by decide) _ (hP44 11 (by decide) _ (by rw [hm43, hm32, hm31]; exact hM11_30))))
      · exact hP60 12 (by decide) _ (hP59 12 (by decide) _ (by rw [hm58, hm47, hm46]; exact hP45 12 (by decide) _ hM12_44))
      · exact hP60 13 (by decide) _ (hP59 13 (by decide) _ (by rw [hm58, hm47, hm46]; exact hM13_45))
      · exact hP60 14 (by decide) _ hM14_59
      · exact hM15_60

private theorem invNtt_layer3
    (s : State) (m0 : Memory) (F : Nat) (f : Nat → BitVec 32)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true) (hF_w : m0.accessible F 1024 true = true)
    (hro0 : RodataLoaded m0) (hF_ro : F + 1024 ≤ roBase ∨ roBase + roLen ≤ F)
    (hrip : s.rip = BitVec.ofNat 64 (baseInvNtt + 759))
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hfom : FrameOnlyMod m0 s.mem F)
    (hArr : MemArray32 s.mem F (invL4 f))
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    ∃ s', ExecTo 120 s s' (invNttLayer3Trace F) ∧
      s'.rip = BitVec.ofNat 64 (baseInvNtt + 1629) ∧ s'.regs = s.regs ∧
      FrameOnlyMod m0 s'.mem F ∧
      MemArray32 s'.mem F (invL3 f) ∧
      ZmmHi32Mask s' 0 ∧ Zmm32 s' 1 (fun _ => negQ32) := by
  obtain ⟨sM, htLo, hripM, hrM, hfomM, hArrM, hzM0, hzM1⟩ :=
    invNtt_layer3_lo s m0 F f hF_hi hF_al hF_r hF_w hro0 hF_ro hrip hr4 hfom hArr hz0 hz1
  obtain ⟨s', htHi, hrip', hr', hfom', hArr', hz'0, hz'1⟩ :=
    invNtt_layer3_hi sM m0 F f hF_hi hF_al hF_r hF_w hro0 hF_ro hripM (by rw [hrM, hr4]) hfomM hArrM hzM0 hzM1
  exact ⟨s', htLo.trans htHi, hrip', hr'.trans hrM, hfom', hArr', hz'0, hz'1⟩
/-! ## Register-twiddle butterfly helpers (Layers 2, 1, 0) -/

/-- Pattern 4 (10 steps): `add, sub, qhat5, tail3_rr` (reused 11× across Layers 2, 1, 0). -/
private theorem exec_inv_bfly_rr {s : State}
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : List Nat}
    {pc0 pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 pc9 : Nat}
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 : Nat}
    {rA rB rSum rDiff rZB rE rT rO rZ rBZ rQN : Nat}
    {fa fb : Nat → BitVec 32} {z zb : BitVec 32}
    (hpc0 : 0 < pc0)
    (h01 : pc0 + l0 = pc1) (h12 : pc1 + l1 = pc2) (h23 : pc2 + l2 = pc3)
    (h34 : pc3 + l3 = pc4) (h45 : pc4 + l4 = pc5) (h56 : pc5 + l5 = pc6)
    (h67 : pc6 + l6 = pc7) (h78 : pc7 + l7 = pc8) (h89 : pc8 + l8 = pc9)
    (hlt9 : pc9 + l9 < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc0)
    (hf0 : program.fetch pc0 = some w0) (hd0 : decode w0 = some (.evex (.op (.pint (.add 32)) 32 512 rSum rB (.xmm rA) 0 0 false), l0))
    (hf1 : program.fetch pc1 = some w1) (hd1 : decode w1 = some (.evex (.op (.pint (.sub 32)) 32 512 rDiff rA (.xmm rB) 0 0 false), l1))
    (hf2 : program.fetch pc2 = some w2) (hd2 : decode w2 = some (.evex (.op (.pint (.muldq true)) 64 512 rE rDiff (.xmm rZB) 0 0 false), l2))
    (hf3 : program.fetch pc3 = some w3) (hd3 : decode w3 = some (.evex (.uop (.shift .srl) 64 512 rT (.xmm rDiff) 0 32 0 false), l3))
    (hf4 : program.fetch pc4 = some w4) (hd4 : decode w4 = some (.evex (.op (.pint (.muldq true)) 64 512 rO rT (.xmm rZB) 0 0 false), l4))
    (hf5 : program.fetch pc5 = some w5) (hd5 : decode w5 = some (.evex (.uop (.shift .srl) 64 512 rE (.xmm rE) 0 32 0 false), l5))
    (hf6 : program.fetch pc6 = some w6) (hd6 : decode w6 = some (.evex (.op (.ternlog 248) 32 512 rE rO (.xmm 0) 0 0 false), l6))
    (hf7 : program.fetch pc7 = some w7) (hd7 : decode w7 = some (.evex (.op (.pint (.mull 32)) 32 512 rBZ rDiff (.xmm rZ) 0 0 false), l7))
    (hf8 : program.fetch pc8 = some w8) (hd8 : decode w8 = some (.evex (.op (.pint (.mull 32)) 32 512 rQN rE (.xmm 1) 0 0 false), l8))
    (hf9 : program.fetch pc9 = some w9) (hd9 : decode w9 = some (.evex (.op (.pint (.add 32)) 32 512 rBZ rQN (.xmm rBZ) 0 0 false), l9))
    (hne : rSum ≠ rA ∧ rSum ≠ rB ∧ rSum ≠ rDiff ∧ rSum ≠ rE ∧ rSum ≠ rT ∧ rSum ≠ rO ∧ rSum ≠ rBZ ∧ rSum ≠ rQN ∧
           rSum ≠ rZB ∧ rSum ≠ rZ ∧ rDiff ≠ rZB ∧ rDiff ≠ rZ ∧ rDiff ≠ rT ∧ rDiff ≠ rO ∧
           rE ≠ rDiff ∧ rE ≠ rZB ∧ rE ≠ rZ ∧ rT ≠ rZB ∧ rT ≠ rZ ∧ rT ≠ rE ∧ rO ≠ rE ∧ rO ≠ rZ ∧
           rE ≠ 0 ∧ rT ≠ 0 ∧ rO ≠ 0 ∧ rDiff ≠ 0 ∧ rSum ≠ 0 ∧
           rE ≠ 1 ∧ rT ≠ 1 ∧ rO ≠ 1 ∧ rDiff ≠ 1 ∧ rSum ≠ 1 ∧
           rBZ ≠ rE ∧ rBZ ≠ 1 ∧ rQN ≠ rBZ)
    (hA : Zmm32 s rA fa) (hB : Zmm32 s rB fb)
    (hZ : Zmm32 s rZ (fun _ => z)) (hZB : ZmmEven32 s rZB (fun _ => zb))
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    ∃ s', ExecTo 10 s s' [
      { rip := pc0, mem := [] }, { rip := pc1, mem := [] }, { rip := pc2, mem := [] },
      { rip := pc3, mem := [] }, { rip := pc4, mem := [] }, { rip := pc5, mem := [] },
      { rip := pc6, mem := [] }, { rip := pc7, mem := [] }, { rip := pc8, mem := [] },
      { rip := pc9, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc9 + l9) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧
      Zmm32 s' rSum (fun j => fa j + fb j) ∧
      Zmm32 s' rBZ (fun j => shoupMul (fa j - fb j) z zb) ∧
      (∀ m, m ≠ rSum → m ≠ rDiff → m ≠ rE → m ≠ rT → m ≠ rO → m ≠ rBZ → m ≠ rQN → s'.zmm m = s.zmm m) := by
  obtain ⟨hSA, hSB, hSD, hSE, hST, hSO, hSBZ, hSQN, hSZB, hSZ, hDZB, hDZ, hDT, hDO,
          hED, hEZB, hEZ, hTZB, hTZ, hTE, hOE, hOZ, hE0, hT0, hO0, hD0, hS0,
          hE1, hT1, hO1, hD1, hS1, hBZE, hBZ1, hQNBZ⟩ := hne
  obtain ⟨s1, ht0, hrip1, hm1, hr1, _, hz1_S, hz1_ne⟩ := exec_evex_op_rr hpc0 (by omega) hrip hf0 hd0 rfl
  rw [h01] at hrip1
  have hSum1 : Zmm32 s1 rSum (fun j => fa j + fb j) := fun j hj => by
    rw [hz1_S, lane32_add _ _ _ fb fa hB hA j hj, BitVec.add_comm]
  obtain ⟨s2, ht1, hrip2, hm2, hr2, _, hz2_D, hz2_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip1 hf1 hd1 rfl
  rw [h12] at hrip2
  have hDiff2 : Zmm32 s2 rDiff (fun j => fa j - fb j) := fun j hj => by
    rw [hz2_D]; exact lane32_sub _ _ _ fa fb (hA.of_zmm_eq (hz1_ne _ hSA.symm)) (hB.of_zmm_eq (hz1_ne _ hSB.symm)) j hj
  obtain ⟨s7, ht26, hrip7, hm7, hr7, _, hQ7, hz7_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => zb) (by omega) h23 h34 h45 h56 (by omega) hrip2
    hf2 hd2 hf3 hd3 hf4 hd4 hf5 hd5 hf6 hd6
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hED hEZB hTZB hTE hOE hE0 hT0 hO0
    hDiff2 (hZB.of_zmm_eq (by rw [hz2_ne _ hDZB.symm, hz1_ne _ hSZB.symm])) (fun _ _ => rfl)
    (by show s2.zmm 0 = _; rw [hz2_ne 0 hD0.symm, hz1_ne 0 hS0.symm]; exact hz0)
  rw [h67] at hrip7
  obtain ⟨s10, ht79, hrip10, hm10, hr10, _, hOut10, hz10_ne⟩ :=
    exec_shoup_tail3_rr (fz := fun _ => z) (fzb := fun _ => zb) (by omega) h78 h89 hlt9 hrip7
    hf7 hd7 hf8 hd8 hf9 hd9
    (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hBZE hBZ1 hQNBZ
    (hDiff2.of_zmm_eq (hz7_ne _ hED.symm hDT hDO))
    (hZ.of_zmm_eq (by rw [hz7_ne _ hEZ.symm hTZ.symm hOZ.symm, hz2_ne _ hDZ.symm, hz1_ne _ hSZ.symm]))
    hQ7
    (hz1.of_zmm_eq (by rw [hz7_ne 1 hE1.symm hT1.symm hO1.symm, hz2_ne 1 hD1.symm, hz1_ne 1 hS1.symm]))
  refine ⟨s10, ?_, hrip10, by rw [hm10, hm7, hm2, hm1], by rw [hr10, hr7, hr2, hr1],
    hSum1.of_zmm_eq (by rw [hz10_ne _ hSBZ hSQN hSBZ, hz7_ne _ hSE hST hSO, hz2_ne _ hSD]),
    hOut10, fun m h1 h2 h3 h4 h5 h6 h7 => by rw [hz10_ne m h6 h7 h6, hz7_ne m h3 h4 h5, hz2_ne m h2, hz1_ne m h1]⟩
  have h := ht0.trans ht1 |>.trans ht26 |>.trans ht79
  simpa only [List.cons_append, List.nil_append] using h

/-- Pattern 5 (12 steps): `add, sub, bcast64 zbar, qhat4, bcast32 z, ternlog, tail3_rr` (Layer 2 b0a, b1a). -/
private theorem exec_inv_bfly_bc_mid {s : State}
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : List Nat}
    {pc0 pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 pc9 pc10 pc11 : Nat}
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : Nat}
    {rA rB rSum rDiff rZB rE rT rO rZ rQN dispZB dispZ offZB offZ : Nat}
    {fa fb : Nat → BitVec 32} {z zb : BitVec 32}
    (hpc0 : 0 < pc0)
    (h01 : pc0 + l0 = pc1) (h12 : pc1 + l1 = pc2) (h23 : pc2 + l2 = pc3)
    (h34 : pc3 + l3 = pc4) (h45 : pc4 + l4 = pc5) (h56 : pc5 + l5 = pc6)
    (h67 : pc6 + l6 = pc7) (h78 : pc7 + l7 = pc8) (h89 : pc8 + l8 = pc9)
    (h9a : pc9 + l9 = pc10) (hab : pc10 + l10 = pc11) (hltb : pc11 + l11 < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc0)
    (hf0 : program.fetch pc0 = some w0) (hd0 : decode w0 = some (.evex (.op (.pint (.add 32)) 32 512 rSum rB (.xmm rA) 0 0 false), l0))
    (hf1 : program.fetch pc1 = some w1) (hd1 : decode w1 = some (.evex (.op (.pint (.sub 32)) 32 512 rDiff rA (.xmm rB) 0 0 false), l1))
    (hf2 : program.fetch pc2 = some w2) (hd2 : decode w2 = some (.evex (.bcast 64 64 512 rZB (.mem { base := none, index := none, scale := 0, disp := dispZB, rip := true, fs := false }) 0 false), l2))
    (hf3 : program.fetch pc3 = some w3) (hd3 : decode w3 = some (.evex (.op (.pint (.muldq true)) 64 512 rE rDiff (.xmm rZB) 0 0 false), l3))
    (hf4 : program.fetch pc4 = some w4) (hd4 : decode w4 = some (.evex (.uop (.shift .srl) 64 512 rT (.xmm rDiff) 0 32 0 false), l4))
    (hf5 : program.fetch pc5 = some w5) (hd5 : decode w5 = some (.evex (.op (.pint (.muldq true)) 64 512 rO rT (.xmm rZB) 0 0 false), l5))
    (hf6 : program.fetch pc6 = some w6) (hd6 : decode w6 = some (.evex (.uop (.shift .srl) 64 512 rE (.xmm rE) 0 32 0 false), l6))
    (hf7 : program.fetch pc7 = some w7) (hd7 : decode w7 = some (.evex (.bcast 32 32 512 rZ (.mem { base := none, index := none, scale := 0, disp := dispZ, rip := true, fs := false }) 0 false), l7))
    (hf8 : program.fetch pc8 = some w8) (hd8 : decode w8 = some (.evex (.op (.ternlog 248) 32 512 rE rO (.xmm 0) 0 0 false), l8))
    (hf9 : program.fetch pc9 = some w9) (hd9 : decode w9 = some (.evex (.op (.pint (.mull 32)) 32 512 rDiff rDiff (.xmm rZ) 0 0 false), l9))
    (hf10 : program.fetch pc10 = some w10) (hd10 : decode w10 = some (.evex (.op (.pint (.mull 32)) 32 512 rQN rE (.xmm 1) 0 0 false), l10))
    (hf11 : program.fetch pc11 = some w11) (hd11 : decode w11 = some (.evex (.op (.pint (.add 32)) 32 512 rDiff rQN (.xmm rDiff) 0 0 false), l11))
    (heaZB : ((pc2 + l2) % 2 ^ 64 + dispZB % 2 ^ 64) % 2 ^ 64 = roBase + offZB)
    (heaZ : ((pc7 + l7) % 2 ^ 64 + dispZ % 2 ^ 64) % 2 ^ 64 = roBase + offZ)
    (hoffZB : offZB + 8 ≤ roLen) (hoffZ : offZ + 4 ≤ roLen)
    (hroZB : BitVec.ofNat 32 (roReadLE4 offZB) = zb) (hroZ : BitVec.ofNat 32 (roReadLE4 offZ) = z)
    (hro : RodataLoaded s.mem)
    (hne : rSum ≠ rA ∧ rSum ≠ rB ∧ rSum ≠ rDiff ∧ rSum ≠ rZB ∧ rSum ≠ rE ∧ rSum ≠ rT ∧ rSum ≠ rO ∧ rSum ≠ rZ ∧ rSum ≠ rQN ∧
           rDiff ≠ rZB ∧ rDiff ≠ rT ∧ rDiff ≠ rO ∧ rDiff ≠ rZ ∧
           rE ≠ rDiff ∧ rE ≠ rZB ∧ rE ≠ rZ ∧ rT ≠ rZB ∧ rT ≠ rE ∧ rO ≠ rE ∧ rO ≠ rZB ∧ rO ≠ rZ ∧
           rZ ≠ rZB ∧ rZ ≠ rQN ∧ rQN ≠ rDiff ∧ rQN ≠ rZB ∧
           rE ≠ 0 ∧ rT ≠ 0 ∧ rO ≠ 0 ∧ rDiff ≠ 0 ∧ rZB ≠ 0 ∧ rZ ≠ 0 ∧ rSum ≠ 0 ∧
           rE ≠ 1 ∧ rT ≠ 1 ∧ rO ≠ 1 ∧ rDiff ≠ 1 ∧ rZB ≠ 1 ∧ rZ ≠ 1 ∧ rSum ≠ 1)
    (hA : Zmm32 s rA fa) (hB : Zmm32 s rB fb)
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    ∃ s', ExecTo 12 s s' [
      { rip := pc0, mem := [] }, { rip := pc1, mem := [] },
      { rip := pc2, mem := [.read (roBase + offZB) 8] },
      { rip := pc3, mem := [] }, { rip := pc4, mem := [] }, { rip := pc5, mem := [] }, { rip := pc6, mem := [] },
      { rip := pc7, mem := [.read (roBase + offZ) 4] },
      { rip := pc8, mem := [] }, { rip := pc9, mem := [] }, { rip := pc10, mem := [] }, { rip := pc11, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc11 + l11) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧
      Zmm32 s' rSum (fun j => fa j + fb j) ∧
      Zmm32 s' rDiff (fun j => shoupMul (fa j - fb j) z zb) ∧
      Zmm32 s' rZ (fun _ => z) ∧ ZmmEven32 s' rZB (fun _ => zb) ∧
      (∀ m, m ≠ rSum → m ≠ rDiff → m ≠ rZB → m ≠ rE → m ≠ rT → m ≠ rO → m ≠ rZ → m ≠ rQN → s'.zmm m = s.zmm m) := by
  obtain ⟨hSA, hSB, hSD, hSZB, hSE, hST, hSO, hSZ, hSQN, hDZB, hDT, hDO, hDZ,
          hED, hEZB, hEZ, hTZB, hTE, hOE, hOZB, hOZ, hZZB, hZQN, hQND, hQNZB,
          hE0, hT0, hO0, hD0, hZB0, hZ0, hS0, hE1, hT1, hO1, hD1, hZB1, hZ1, hS1⟩ := hne
  obtain ⟨s1, ht0, hrip1, hm1, hr1, _, hz1_S, hz1_ne⟩ := exec_evex_op_rr hpc0 (by omega) hrip hf0 hd0 rfl
  rw [h01] at hrip1
  have hSum1 : Zmm32 s1 rSum (fun j => fa j + fb j) := fun j hj => by
    rw [hz1_S, lane32_add _ _ _ fb fa hB hA j hj, BitVec.add_comm]
  obtain ⟨s2, ht1, hrip2, hm2, hr2, _, hz2_D, hz2_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip1 hf1 hd1 rfl
  rw [h12] at hrip2
  have hDiff2 : Zmm32 s2 rDiff (fun j => fa j - fb j) := fun j hj => by
    rw [hz2_D]; exact lane32_sub _ _ _ fa fb (hA.of_zmm_eq (hz1_ne _ hSA.symm)) (hB.of_zmm_eq (hz1_ne _ hSB.symm)) j hj
  obtain ⟨s3, ht2, hrip3, hm3, hr3, _, hz3_ZB, hz3_ne⟩ := exec_evex_bcast_mem (by omega) (by omega) hrip2 hf2 hd2
    (eaNat_rip s2 _ dispZB (roBase + offZB) heaZB) (by unfold roBase roLen at *; omega)
    (by rw [hm2, hm1]; exact hro.accessible hoffZB)
  rw [h23] at hrip3
  have hZB3 : ZmmEven32 s3 rZB (fun _ => zb) := fun k hk => by
    rw [hz3_ZB, hm2, hm1]; exact rodata_bcast64_zmmEven32 hro hoffZB hroZB k hk
  obtain ⟨s7, ht36, hrip7, hm7, hr7, _, hE7, hO7, hz7_ne⟩ :=
    exec_shoup_qhat4 (fzb := fun _ => zb) (by omega) h34 h45 h56 (by omega) hrip3
    hf3 hd3 hf4 hd4 hf5 hd5 hf6 hd6
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hED hEZB hTZB hTE hOE
    (hDiff2.of_zmm_eq (hz3_ne _ hDZB)) hZB3 (fun _ _ => rfl)
  rw [h67] at hrip7
  have hm7_eq : s7.mem = s.mem := by rw [hm7, hm3, hm2, hm1]
  obtain ⟨s8, ht7, hrip8, hm8, hr8, _, hz8_Z, hz8_ne⟩ := exec_evex_bcast_mem (by omega) (by omega) hrip7 hf7 hd7
    (eaNat_rip s7 _ dispZ (roBase + offZ) heaZ) (by unfold roBase roLen at *; omega)
    (by rw [hm7_eq]; exact hro.accessible hoffZ)
  rw [h78] at hrip8
  have hZ8 : Zmm32 s8 rZ (fun _ => z) := fun j hj => by
    rw [hz8_Z, hm7_eq]; exact rodata_bcast32_zmm32 hro hoffZ hroZ j hj
  obtain ⟨s9, ht8, hrip9, hm9, hr9, _, hz9_E, hz9_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip8 hf8 hd8 rfl
  rw [h89] at hrip9
  have hQ9 : Zmm32 s9 rE (fun j => shoupQhat (fa j - fb j) zb) := fun j hj => by
    have hHm8 : s8.zmm 0 = ExecEVEX.repl 64 512 0xFFFFFFFF00000000 := by
      rw [hz8_ne 0 hZ0.symm, hz7_ne 0 hE0.symm hT0.symm hO0.symm, hz3_ne 0 hZB0.symm, hz2_ne 0 hD0.symm, hz1_ne 0 hS0.symm]; exact hz0
    rw [hz9_E, hHm8]
    exact lane32_ternlog248_shoupQhat _ _ (fun j => fa j - fb j) (fun _ => zb) (zmm_lt s8 rE) (zmm_lt s8 rO)
      (hE7.of_zmm_eq (hz8_ne _ hEZ)) (hO7.of_zmm_eq (hz8_ne _ hOZ)) j hj
  obtain ⟨s12, ht9b, hrip12, hm12, hr12, _, hOut12, hz12_ne⟩ :=
    exec_shoup_tail3_rr (fz := fun _ => z) (fzb := fun _ => zb) (by omega) h9a hab hltb hrip9
    hf9 hd9 hf10 hd10 hf11 hd11
    (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hED.symm hD1 hQND
    (hDiff2.of_zmm_eq (by rw [hz9_ne _ hED.symm, hz8_ne _ hDZ, hz7_ne _ hED.symm hDT hDO, hz3_ne _ hDZB]))
    (hZ8.of_zmm_eq (hz9_ne _ hEZ.symm))
    hQ9
    (hz1.of_zmm_eq (by rw [hz9_ne 1 hE1.symm, hz8_ne 1 hZ1.symm, hz7_ne 1 hE1.symm hT1.symm hO1.symm, hz3_ne 1 hZB1.symm, hz2_ne 1 hD1.symm, hz1_ne 1 hS1.symm]))
  refine ⟨s12, ?_, hrip12, by rw [hm12, hm9, hm8, hm7_eq], by rw [hr12, hr9, hr8, hr7, hr3, hr2, hr1],
    hSum1.of_zmm_eq (by rw [hz12_ne _ hSD hSQN hSD, hz9_ne _ hSE, hz8_ne _ hSZ, hz7_ne _ hSE hST hSO, hz3_ne _ hSZB, hz2_ne _ hSD]),
    hOut12,
    hZ8.of_zmm_eq (by rw [hz12_ne _ hDZ.symm hZQN hDZ.symm, hz9_ne _ hEZ.symm]),
    hZB3.of_zmm_eq (by rw [hz12_ne _ hDZB.symm hQNZB.symm hDZB.symm, hz9_ne _ hEZB.symm, hz8_ne _ hZZB.symm, hz7_ne _ hEZB.symm hTZB.symm hOZB.symm]),
    fun m h1 h2 h3 h4 h5 h6 h7 h8 => by rw [hz12_ne m h2 h8 h2, hz9_ne m h4, hz8_ne m h7, hz7_ne m h4 h5 h6, hz3_ne m h3, hz2_ne m h2, hz1_ne m h1]⟩
  have h := ht0.trans ht1 |>.trans ht2 |>.trans ht36 |>.trans ht7 |>.trans ht8 |>.trans ht9b
  simpa only [List.cons_append, List.nil_append] using h

/-- Pattern 6 (12 steps): `add, sub, bcast64 zbar, qhat5, bcast32 z, tail3_rr` (Layer 2 b2a, b3a; Layer 1 b1a). -/
private theorem exec_inv_bfly_bc_after {s : State}
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : List Nat}
    {pc0 pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 pc9 pc10 pc11 : Nat}
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : Nat}
    {rA rB rSum rDiff rZB rE rT rO rZ rQN dispZB dispZ offZB offZ : Nat}
    {fa fb : Nat → BitVec 32} {z zb : BitVec 32}
    (hpc0 : 0 < pc0)
    (h01 : pc0 + l0 = pc1) (h12 : pc1 + l1 = pc2) (h23 : pc2 + l2 = pc3)
    (h34 : pc3 + l3 = pc4) (h45 : pc4 + l4 = pc5) (h56 : pc5 + l5 = pc6)
    (h67 : pc6 + l6 = pc7) (h78 : pc7 + l7 = pc8) (h89 : pc8 + l8 = pc9)
    (h9a : pc9 + l9 = pc10) (hab : pc10 + l10 = pc11) (hltb : pc11 + l11 < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc0)
    (hf0 : program.fetch pc0 = some w0) (hd0 : decode w0 = some (.evex (.op (.pint (.add 32)) 32 512 rSum rB (.xmm rA) 0 0 false), l0))
    (hf1 : program.fetch pc1 = some w1) (hd1 : decode w1 = some (.evex (.op (.pint (.sub 32)) 32 512 rDiff rA (.xmm rB) 0 0 false), l1))
    (hf2 : program.fetch pc2 = some w2) (hd2 : decode w2 = some (.evex (.bcast 64 64 512 rZB (.mem { base := none, index := none, scale := 0, disp := dispZB, rip := true, fs := false }) 0 false), l2))
    (hf3 : program.fetch pc3 = some w3) (hd3 : decode w3 = some (.evex (.op (.pint (.muldq true)) 64 512 rE rDiff (.xmm rZB) 0 0 false), l3))
    (hf4 : program.fetch pc4 = some w4) (hd4 : decode w4 = some (.evex (.uop (.shift .srl) 64 512 rT (.xmm rDiff) 0 32 0 false), l4))
    (hf5 : program.fetch pc5 = some w5) (hd5 : decode w5 = some (.evex (.op (.pint (.muldq true)) 64 512 rO rT (.xmm rZB) 0 0 false), l5))
    (hf6 : program.fetch pc6 = some w6) (hd6 : decode w6 = some (.evex (.uop (.shift .srl) 64 512 rE (.xmm rE) 0 32 0 false), l6))
    (hf7 : program.fetch pc7 = some w7) (hd7 : decode w7 = some (.evex (.op (.ternlog 248) 32 512 rE rO (.xmm 0) 0 0 false), l7))
    (hf8 : program.fetch pc8 = some w8) (hd8 : decode w8 = some (.evex (.bcast 32 32 512 rZ (.mem { base := none, index := none, scale := 0, disp := dispZ, rip := true, fs := false }) 0 false), l8))
    (hf9 : program.fetch pc9 = some w9) (hd9 : decode w9 = some (.evex (.op (.pint (.mull 32)) 32 512 rDiff rDiff (.xmm rZ) 0 0 false), l9))
    (hf10 : program.fetch pc10 = some w10) (hd10 : decode w10 = some (.evex (.op (.pint (.mull 32)) 32 512 rQN rE (.xmm 1) 0 0 false), l10))
    (hf11 : program.fetch pc11 = some w11) (hd11 : decode w11 = some (.evex (.op (.pint (.add 32)) 32 512 rDiff rQN (.xmm rDiff) 0 0 false), l11))
    (heaZB : ((pc2 + l2) % 2 ^ 64 + dispZB % 2 ^ 64) % 2 ^ 64 = roBase + offZB)
    (heaZ : ((pc8 + l8) % 2 ^ 64 + dispZ % 2 ^ 64) % 2 ^ 64 = roBase + offZ)
    (hoffZB : offZB + 8 ≤ roLen) (hoffZ : offZ + 4 ≤ roLen)
    (hroZB : BitVec.ofNat 32 (roReadLE4 offZB) = zb) (hroZ : BitVec.ofNat 32 (roReadLE4 offZ) = z)
    (hro : RodataLoaded s.mem)
    (hne : rSum ≠ rA ∧ rSum ≠ rB ∧ rSum ≠ rDiff ∧ rSum ≠ rZB ∧ rSum ≠ rE ∧ rSum ≠ rT ∧ rSum ≠ rO ∧ rSum ≠ rZ ∧ rSum ≠ rQN ∧
           rDiff ≠ rZB ∧ rDiff ≠ rT ∧ rDiff ≠ rO ∧ rDiff ≠ rZ ∧
           rE ≠ rDiff ∧ rE ≠ rZB ∧ rE ≠ rZ ∧ rT ≠ rZB ∧ rT ≠ rE ∧ rO ≠ rE ∧ rO ≠ rZB ∧
           rZ ≠ rZB ∧ rZ ≠ rQN ∧ rQN ≠ rDiff ∧ rQN ≠ rZB ∧
           rE ≠ 0 ∧ rT ≠ 0 ∧ rO ≠ 0 ∧ rDiff ≠ 0 ∧ rZB ≠ 0 ∧ rZ ≠ 0 ∧ rSum ≠ 0 ∧
           rE ≠ 1 ∧ rT ≠ 1 ∧ rO ≠ 1 ∧ rDiff ≠ 1 ∧ rZB ≠ 1 ∧ rZ ≠ 1 ∧ rSum ≠ 1)
    (hA : Zmm32 s rA fa) (hB : Zmm32 s rB fb)
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    ∃ s', ExecTo 12 s s' [
      { rip := pc0, mem := [] }, { rip := pc1, mem := [] },
      { rip := pc2, mem := [.read (roBase + offZB) 8] },
      { rip := pc3, mem := [] }, { rip := pc4, mem := [] }, { rip := pc5, mem := [] },
      { rip := pc6, mem := [] }, { rip := pc7, mem := [] },
      { rip := pc8, mem := [.read (roBase + offZ) 4] },
      { rip := pc9, mem := [] }, { rip := pc10, mem := [] }, { rip := pc11, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc11 + l11) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧
      Zmm32 s' rSum (fun j => fa j + fb j) ∧
      Zmm32 s' rDiff (fun j => shoupMul (fa j - fb j) z zb) ∧
      Zmm32 s' rZ (fun _ => z) ∧ ZmmEven32 s' rZB (fun _ => zb) ∧
      (∀ m, m ≠ rSum → m ≠ rDiff → m ≠ rZB → m ≠ rE → m ≠ rT → m ≠ rO → m ≠ rZ → m ≠ rQN → s'.zmm m = s.zmm m) := by
  obtain ⟨hSA, hSB, hSD, hSZB, hSE, hST, hSO, hSZ, hSQN, hDZB, hDT, hDO, hDZ,
          hED, hEZB, hEZ, hTZB, hTE, hOE, hOZB, hZZB, hZQN, hQND, hQNZB,
          hE0, hT0, hO0, hD0, hZB0, hZ0, hS0, hE1, hT1, hO1, hD1, hZB1, hZ1, hS1⟩ := hne
  obtain ⟨s1, ht0, hrip1, hm1, hr1, _, hz1_S, hz1_ne⟩ := exec_evex_op_rr hpc0 (by omega) hrip hf0 hd0 rfl
  rw [h01] at hrip1
  have hSum1 : Zmm32 s1 rSum (fun j => fa j + fb j) := fun j hj => by
    rw [hz1_S, lane32_add _ _ _ fb fa hB hA j hj, BitVec.add_comm]
  obtain ⟨s2, ht1, hrip2, hm2, hr2, _, hz2_D, hz2_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip1 hf1 hd1 rfl
  rw [h12] at hrip2
  have hDiff2 : Zmm32 s2 rDiff (fun j => fa j - fb j) := fun j hj => by
    rw [hz2_D]; exact lane32_sub _ _ _ fa fb (hA.of_zmm_eq (hz1_ne _ hSA.symm)) (hB.of_zmm_eq (hz1_ne _ hSB.symm)) j hj
  obtain ⟨s3, ht2, hrip3, hm3, hr3, _, hz3_ZB, hz3_ne⟩ := exec_evex_bcast_mem (by omega) (by omega) hrip2 hf2 hd2
    (eaNat_rip s2 _ dispZB (roBase + offZB) heaZB) (by unfold roBase roLen at *; omega)
    (by rw [hm2, hm1]; exact hro.accessible hoffZB)
  rw [h23] at hrip3
  have hZB3 : ZmmEven32 s3 rZB (fun _ => zb) := fun k hk => by
    rw [hz3_ZB, hm2, hm1]; exact rodata_bcast64_zmmEven32 hro hoffZB hroZB k hk
  obtain ⟨s8, ht37, hrip8, hm8, hr8, _, hQ8, hz8_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => zb) (by omega) h34 h45 h56 h67 (by omega) hrip3
    hf3 hd3 hf4 hd4 hf5 hd5 hf6 hd6 hf7 hd7
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hED hEZB hTZB hTE hOE hE0 hT0 hO0
    (hDiff2.of_zmm_eq (hz3_ne _ hDZB)) hZB3 (fun _ _ => rfl)
    (by show s3.zmm 0 = _; rw [hz3_ne 0 hZB0.symm, hz2_ne 0 hD0.symm, hz1_ne 0 hS0.symm]; exact hz0)
  rw [h78] at hrip8
  have hm8_eq : s8.mem = s.mem := by rw [hm8, hm3, hm2, hm1]
  obtain ⟨s9, ht8, hrip9, hm9, hr9, _, hz9_Z, hz9_ne⟩ := exec_evex_bcast_mem (by omega) (by omega) hrip8 hf8 hd8
    (eaNat_rip s8 _ dispZ (roBase + offZ) heaZ) (by unfold roBase roLen at *; omega)
    (by rw [hm8_eq]; exact hro.accessible hoffZ)
  rw [h89] at hrip9
  have hZ9 : Zmm32 s9 rZ (fun _ => z) := fun j hj => by
    rw [hz9_Z, hm8_eq]; exact rodata_bcast32_zmm32 hro hoffZ hroZ j hj
  obtain ⟨s12, ht9b, hrip12, hm12, hr12, _, hOut12, hz12_ne⟩ :=
    exec_shoup_tail3_rr (fz := fun _ => z) (fzb := fun _ => zb) (by omega) h9a hab hltb hrip9
    hf9 hd9 hf10 hd10 hf11 hd11
    (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hED.symm hD1 hQND
    (hDiff2.of_zmm_eq (by rw [hz9_ne _ hDZ, hz8_ne _ hED.symm hDT hDO, hz3_ne _ hDZB]))
    hZ9 (hQ8.of_zmm_eq (hz9_ne _ hEZ))
    (hz1.of_zmm_eq (by rw [hz9_ne 1 hZ1.symm, hz8_ne 1 hE1.symm hT1.symm hO1.symm, hz3_ne 1 hZB1.symm, hz2_ne 1 hD1.symm, hz1_ne 1 hS1.symm]))
  refine ⟨s12, ?_, hrip12, by rw [hm12, hm9, hm8_eq], by rw [hr12, hr9, hr8, hr3, hr2, hr1],
    hSum1.of_zmm_eq (by rw [hz12_ne _ hSD hSQN hSD, hz9_ne _ hSZ, hz8_ne _ hSE hST hSO, hz3_ne _ hSZB, hz2_ne _ hSD]),
    hOut12,
    hZ9.of_zmm_eq (hz12_ne _ hDZ.symm hZQN hDZ.symm),
    hZB3.of_zmm_eq (by rw [hz12_ne _ hDZB.symm hQNZB.symm hDZB.symm, hz9_ne _ hZZB.symm, hz8_ne _ hEZB.symm hTZB.symm hOZB.symm]),
    fun m h1 h2 h3 h4 h5 h6 h7 h8 => by rw [hz12_ne m h2 h8 h2, hz9_ne m h7, hz8_ne m h4 h5 h6, hz3_ne m h3, hz2_ne m h2, hz1_ne m h1]⟩
  have h := ht0.trans ht1 |>.trans ht2 |>.trans ht37 |>.trans ht8 |>.trans ht9b
  simpa only [List.cons_append, List.nil_append] using h

/-- Pattern 7 (12 steps): `add, bcast64 zbar, sub, qhat5, bcast32 z, tail3_rr` (Layer 1 b0a). -/
private theorem exec_inv_bfly_bc_split {s : State}
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 : List Nat}
    {pc0 pc1 pc2 pc3 pc4 pc5 pc6 pc7 pc8 pc9 pc10 pc11 : Nat}
    {l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 : Nat}
    {rA rB rSum rDiff rZB rE rT rO rZ rQN dispZB dispZ offZB offZ : Nat}
    {fa fb : Nat → BitVec 32} {z zb : BitVec 32}
    (hpc0 : 0 < pc0)
    (h01 : pc0 + l0 = pc1) (h12 : pc1 + l1 = pc2) (h23 : pc2 + l2 = pc3)
    (h34 : pc3 + l3 = pc4) (h45 : pc4 + l4 = pc5) (h56 : pc5 + l5 = pc6)
    (h67 : pc6 + l6 = pc7) (h78 : pc7 + l7 = pc8) (h89 : pc8 + l8 = pc9)
    (h9a : pc9 + l9 = pc10) (hab : pc10 + l10 = pc11) (hltb : pc11 + l11 < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc0)
    (hf0 : program.fetch pc0 = some w0) (hd0 : decode w0 = some (.evex (.op (.pint (.add 32)) 32 512 rSum rB (.xmm rA) 0 0 false), l0))
    (hf1 : program.fetch pc1 = some w1) (hd1 : decode w1 = some (.evex (.bcast 64 64 512 rZB (.mem { base := none, index := none, scale := 0, disp := dispZB, rip := true, fs := false }) 0 false), l1))
    (hf2 : program.fetch pc2 = some w2) (hd2 : decode w2 = some (.evex (.op (.pint (.sub 32)) 32 512 rDiff rA (.xmm rB) 0 0 false), l2))
    (hf3 : program.fetch pc3 = some w3) (hd3 : decode w3 = some (.evex (.op (.pint (.muldq true)) 64 512 rE rDiff (.xmm rZB) 0 0 false), l3))
    (hf4 : program.fetch pc4 = some w4) (hd4 : decode w4 = some (.evex (.uop (.shift .srl) 64 512 rT (.xmm rDiff) 0 32 0 false), l4))
    (hf5 : program.fetch pc5 = some w5) (hd5 : decode w5 = some (.evex (.op (.pint (.muldq true)) 64 512 rO rT (.xmm rZB) 0 0 false), l5))
    (hf6 : program.fetch pc6 = some w6) (hd6 : decode w6 = some (.evex (.uop (.shift .srl) 64 512 rE (.xmm rE) 0 32 0 false), l6))
    (hf7 : program.fetch pc7 = some w7) (hd7 : decode w7 = some (.evex (.op (.ternlog 248) 32 512 rE rO (.xmm 0) 0 0 false), l7))
    (hf8 : program.fetch pc8 = some w8) (hd8 : decode w8 = some (.evex (.bcast 32 32 512 rZ (.mem { base := none, index := none, scale := 0, disp := dispZ, rip := true, fs := false }) 0 false), l8))
    (hf9 : program.fetch pc9 = some w9) (hd9 : decode w9 = some (.evex (.op (.pint (.mull 32)) 32 512 rDiff rDiff (.xmm rZ) 0 0 false), l9))
    (hf10 : program.fetch pc10 = some w10) (hd10 : decode w10 = some (.evex (.op (.pint (.mull 32)) 32 512 rQN rE (.xmm 1) 0 0 false), l10))
    (hf11 : program.fetch pc11 = some w11) (hd11 : decode w11 = some (.evex (.op (.pint (.add 32)) 32 512 rDiff rQN (.xmm rDiff) 0 0 false), l11))
    (heaZB : ((pc1 + l1) % 2 ^ 64 + dispZB % 2 ^ 64) % 2 ^ 64 = roBase + offZB)
    (heaZ : ((pc8 + l8) % 2 ^ 64 + dispZ % 2 ^ 64) % 2 ^ 64 = roBase + offZ)
    (hoffZB : offZB + 8 ≤ roLen) (hoffZ : offZ + 4 ≤ roLen)
    (hroZB : BitVec.ofNat 32 (roReadLE4 offZB) = zb) (hroZ : BitVec.ofNat 32 (roReadLE4 offZ) = z)
    (hro : RodataLoaded s.mem)
    (hne : rSum ≠ rA ∧ rSum ≠ rB ∧ rSum ≠ rDiff ∧ rSum ≠ rZB ∧ rSum ≠ rE ∧ rSum ≠ rT ∧ rSum ≠ rO ∧ rSum ≠ rZ ∧ rSum ≠ rQN ∧
           rZB ≠ rA ∧ rZB ≠ rB ∧ rDiff ≠ rZB ∧ rDiff ≠ rT ∧ rDiff ≠ rO ∧ rDiff ≠ rZ ∧
           rE ≠ rDiff ∧ rE ≠ rZB ∧ rE ≠ rZ ∧ rT ≠ rZB ∧ rT ≠ rE ∧ rO ≠ rE ∧ rO ≠ rZB ∧
           rZ ≠ rZB ∧ rZ ≠ rQN ∧ rQN ≠ rDiff ∧ rQN ≠ rZB ∧
           rE ≠ 0 ∧ rT ≠ 0 ∧ rO ≠ 0 ∧ rDiff ≠ 0 ∧ rZB ≠ 0 ∧ rZ ≠ 0 ∧ rSum ≠ 0 ∧
           rE ≠ 1 ∧ rT ≠ 1 ∧ rO ≠ 1 ∧ rDiff ≠ 1 ∧ rZB ≠ 1 ∧ rZ ≠ 1 ∧ rSum ≠ 1)
    (hA : Zmm32 s rA fa) (hB : Zmm32 s rB fb)
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    ∃ s', ExecTo 12 s s' [
      { rip := pc0, mem := [] },
      { rip := pc1, mem := [.read (roBase + offZB) 8] },
      { rip := pc2, mem := [] },
      { rip := pc3, mem := [] }, { rip := pc4, mem := [] }, { rip := pc5, mem := [] },
      { rip := pc6, mem := [] }, { rip := pc7, mem := [] },
      { rip := pc8, mem := [.read (roBase + offZ) 4] },
      { rip := pc9, mem := [] }, { rip := pc10, mem := [] }, { rip := pc11, mem := [] }] ∧
      s'.rip = BitVec.ofNat 64 (pc11 + l11) ∧ s'.mem = s.mem ∧ s'.regs = s.regs ∧
      Zmm32 s' rSum (fun j => fa j + fb j) ∧
      Zmm32 s' rDiff (fun j => shoupMul (fa j - fb j) z zb) ∧
      Zmm32 s' rZ (fun _ => z) ∧ ZmmEven32 s' rZB (fun _ => zb) ∧
      (∀ m, m ≠ rSum → m ≠ rDiff → m ≠ rZB → m ≠ rE → m ≠ rT → m ≠ rO → m ≠ rZ → m ≠ rQN → s'.zmm m = s.zmm m) := by
  obtain ⟨hSA, hSB, hSD, hSZB, hSE, hST, hSO, hSZ, hSQN, hZBA, hZBB, hDZB, hDT, hDO, hDZ,
          hED, hEZB, hEZ, hTZB, hTE, hOE, hOZB, hZZB, hZQN, hQND, hQNZB,
          hE0, hT0, hO0, hD0, hZB0, hZ0, hS0, hE1, hT1, hO1, hD1, hZB1, hZ1, hS1⟩ := hne
  obtain ⟨s1, ht0, hrip1, hm1, hr1, _, hz1_S, hz1_ne⟩ := exec_evex_op_rr hpc0 (by omega) hrip hf0 hd0 rfl
  rw [h01] at hrip1
  have hSum1 : Zmm32 s1 rSum (fun j => fa j + fb j) := fun j hj => by
    rw [hz1_S, lane32_add _ _ _ fb fa hB hA j hj, BitVec.add_comm]
  obtain ⟨s2, ht1, hrip2, hm2, hr2, _, hz2_ZB, hz2_ne⟩ := exec_evex_bcast_mem (by omega) (by omega) hrip1 hf1 hd1
    (eaNat_rip s1 _ dispZB (roBase + offZB) heaZB) (by unfold roBase roLen at *; omega)
    (by rw [hm1]; exact hro.accessible hoffZB)
  rw [h12] at hrip2
  have hZB2 : ZmmEven32 s2 rZB (fun _ => zb) := fun k hk => by
    rw [hz2_ZB, hm1]; exact rodata_bcast64_zmmEven32 hro hoffZB hroZB k hk
  obtain ⟨s3, ht2, hrip3, hm3, hr3, _, hz3_D, hz3_ne⟩ := exec_evex_op_rr (by omega) (by omega) hrip2 hf2 hd2 rfl
  rw [h23] at hrip3
  have hDiff3 : Zmm32 s3 rDiff (fun j => fa j - fb j) := fun j hj => by
    rw [hz3_D]
    exact lane32_sub _ _ _ fa fb (hA.of_zmm_eq (by rw [hz2_ne _ hZBA.symm, hz1_ne _ hSA.symm]))
      (hB.of_zmm_eq (by rw [hz2_ne _ hZBB.symm, hz1_ne _ hSB.symm])) j hj
  obtain ⟨s8, ht37, hrip8, hm8, hr8, _, hQ8, hz8_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => zb) (by omega) h34 h45 h56 h67 (by omega) hrip3
    hf3 hd3 hf4 hd4 hf5 hd5 hf6 hd6 hf7 hd7
    (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) hED hEZB hTZB hTE hOE hE0 hT0 hO0
    hDiff3 (hZB2.of_zmm_eq (hz3_ne _ hDZB.symm)) (fun _ _ => rfl)
    (by show s3.zmm 0 = _; rw [hz3_ne 0 hD0.symm, hz2_ne 0 hZB0.symm, hz1_ne 0 hS0.symm]; exact hz0)
  rw [h78] at hrip8
  have hm8_eq : s8.mem = s.mem := by rw [hm8, hm3, hm2, hm1]
  obtain ⟨s9, ht8, hrip9, hm9, hr9, _, hz9_Z, hz9_ne⟩ := exec_evex_bcast_mem (by omega) (by omega) hrip8 hf8 hd8
    (eaNat_rip s8 _ dispZ (roBase + offZ) heaZ) (by unfold roBase roLen at *; omega)
    (by rw [hm8_eq]; exact hro.accessible hoffZ)
  rw [h89] at hrip9
  have hZ9 : Zmm32 s9 rZ (fun _ => z) := fun j hj => by
    rw [hz9_Z, hm8_eq]; exact rodata_bcast32_zmm32 hro hoffZ hroZ j hj
  obtain ⟨s12, ht9b, hrip12, hm12, hr12, _, hOut12, hz12_ne⟩ :=
    exec_shoup_tail3_rr (fz := fun _ => z) (fzb := fun _ => zb) (by omega) h9a hab hltb hrip9
    hf9 hd9 hf10 hd10 hf11 hd11
    (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hED.symm hD1 hQND
    (hDiff3.of_zmm_eq (by rw [hz9_ne _ hDZ, hz8_ne _ hED.symm hDT hDO]))
    hZ9 (hQ8.of_zmm_eq (hz9_ne _ hEZ))
    (hz1.of_zmm_eq (by rw [hz9_ne 1 hZ1.symm, hz8_ne 1 hE1.symm hT1.symm hO1.symm, hz3_ne 1 hD1.symm, hz2_ne 1 hZB1.symm, hz1_ne 1 hS1.symm]))
  refine ⟨s12, ?_, hrip12, by rw [hm12, hm9, hm8_eq], by rw [hr12, hr9, hr8, hr3, hr2, hr1],
    hSum1.of_zmm_eq (by rw [hz12_ne _ hSD hSQN hSD, hz9_ne _ hSZ, hz8_ne _ hSE hST hSO, hz3_ne _ hSD, hz2_ne _ hSZB]),
    hOut12,
    hZ9.of_zmm_eq (hz12_ne _ hDZ.symm hZQN hDZ.symm),
    hZB2.of_zmm_eq (by rw [hz12_ne _ hDZB.symm hQNZB.symm hDZB.symm, hz9_ne _ hZZB.symm, hz8_ne _ hEZB.symm hTZB.symm hOZB.symm, hz3_ne _ hDZB.symm]),
    fun m h1 h2 h3 h4 h5 h6 h7 h8 => by rw [hz12_ne m h2 h8 h2, hz9_ne m h7, hz8_ne m h4 h5 h6, hz3_ne m h2, hz2_ne m h3, hz1_ne m h1]⟩
  have h := ht0.trans ht1 |>.trans ht2 |>.trans ht37 |>.trans ht8 |>.trans ht9b
  simpa only [List.cons_append, List.nil_append] using h

/-! ## Section 4: Unrolled Layer 2 (116 steps: instructions 228..343) -/

def invNttLayer2LoTrace (F : Nat) : List StepObs := [
  { rip := baseInvNtt + 1629, mem := [.read (F + 0) 64] },
  { rip := baseInvNtt + 1636, mem := [.read (F + 128) 64] },
  { rip := baseInvNtt + 1644, mem := [] }, { rip := baseInvNtt + 1650, mem := [] },
  { rip := baseInvNtt + 1656, mem := [.read (roBase + 888) 8] },
  { rip := baseInvNtt + 1666, mem := [] }, { rip := baseInvNtt + 1672, mem := [] },
  { rip := baseInvNtt + 1679, mem := [] }, { rip := baseInvNtt + 1685, mem := [] },
  { rip := baseInvNtt + 1692, mem := [.read (roBase + 84) 4] },
  { rip := baseInvNtt + 1702, mem := [] }, { rip := baseInvNtt + 1709, mem := [] },
  { rip := baseInvNtt + 1715, mem := [] }, { rip := baseInvNtt + 1721, mem := [] },
  { rip := baseInvNtt + 1727, mem := [.write (F + 0) 64] },
  { rip := baseInvNtt + 1734, mem := [.write (F + 128) 64] },
  { rip := baseInvNtt + 1742, mem := [.read (F + 64) 64] },
  { rip := baseInvNtt + 1750, mem := [.read (F + 192) 64] },
  { rip := baseInvNtt + 1758, mem := [] }, { rip := baseInvNtt + 1764, mem := [] },
  { rip := baseInvNtt + 1770, mem := [] }, { rip := baseInvNtt + 1776, mem := [] },
  { rip := baseInvNtt + 1783, mem := [] }, { rip := baseInvNtt + 1789, mem := [] },
  { rip := baseInvNtt + 1796, mem := [] }, { rip := baseInvNtt + 1803, mem := [] },
  { rip := baseInvNtt + 1809, mem := [] }, { rip := baseInvNtt + 1815, mem := [] },
  { rip := baseInvNtt + 1821, mem := [.write (F + 64) 64] },
  { rip := baseInvNtt + 1829, mem := [.write (F + 192) 64] },
  { rip := baseInvNtt + 1837, mem := [.read (F + 256) 64] },
  { rip := baseInvNtt + 1845, mem := [.read (F + 384) 64] },
  { rip := baseInvNtt + 1853, mem := [] }, { rip := baseInvNtt + 1859, mem := [] },
  { rip := baseInvNtt + 1865, mem := [.read (roBase + 856) 8] },
  { rip := baseInvNtt + 1875, mem := [] }, { rip := baseInvNtt + 1881, mem := [] },
  { rip := baseInvNtt + 1888, mem := [] }, { rip := baseInvNtt + 1894, mem := [] },
  { rip := baseInvNtt + 1901, mem := [.read (roBase + 28) 4] },
  { rip := baseInvNtt + 1911, mem := [] }, { rip := baseInvNtt + 1918, mem := [] },
  { rip := baseInvNtt + 1924, mem := [] }, { rip := baseInvNtt + 1930, mem := [] },
  { rip := baseInvNtt + 1936, mem := [.write (F + 384) 64] },
  { rip := baseInvNtt + 1944, mem := [.read (F + 320) 64] },
  { rip := baseInvNtt + 1952, mem := [.read (F + 448) 64] },
  { rip := baseInvNtt + 1960, mem := [] }, { rip := baseInvNtt + 1966, mem := [] },
  { rip := baseInvNtt + 1972, mem := [] }, { rip := baseInvNtt + 1978, mem := [] },
  { rip := baseInvNtt + 1985, mem := [] }, { rip := baseInvNtt + 1991, mem := [] },
  { rip := baseInvNtt + 1998, mem := [] }, { rip := baseInvNtt + 2005, mem := [] },
  { rip := baseInvNtt + 2011, mem := [] }, { rip := baseInvNtt + 2017, mem := [] },
  { rip := baseInvNtt + 2023, mem := [.write (F + 448) 64] }
]

def invNttLayer2HiTrace (F : Nat) : List StepObs := [
  { rip := baseInvNtt + 2031, mem := [.read (F + 512) 64] },
  { rip := baseInvNtt + 2039, mem := [.read (F + 640) 64] },
  { rip := baseInvNtt + 2047, mem := [] }, { rip := baseInvNtt + 2053, mem := [] },
  { rip := baseInvNtt + 2059, mem := [.read (roBase + 808) 8] },
  { rip := baseInvNtt + 2069, mem := [] }, { rip := baseInvNtt + 2075, mem := [] },
  { rip := baseInvNtt + 2082, mem := [] }, { rip := baseInvNtt + 2088, mem := [] },
  { rip := baseInvNtt + 2095, mem := [] },
  { rip := baseInvNtt + 2102, mem := [.read (roBase + 76) 4] },
  { rip := baseInvNtt + 2112, mem := [] }, { rip := baseInvNtt + 2118, mem := [] },
  { rip := baseInvNtt + 2124, mem := [] },
  { rip := baseInvNtt + 2130, mem := [.write (F + 512) 64] },
  { rip := baseInvNtt + 2138, mem := [.write (F + 640) 64] },
  { rip := baseInvNtt + 2146, mem := [.read (F + 576) 64] },
  { rip := baseInvNtt + 2154, mem := [.read (F + 704) 64] },
  { rip := baseInvNtt + 2162, mem := [] }, { rip := baseInvNtt + 2168, mem := [] },
  { rip := baseInvNtt + 2174, mem := [] }, { rip := baseInvNtt + 2180, mem := [] },
  { rip := baseInvNtt + 2187, mem := [] }, { rip := baseInvNtt + 2193, mem := [] },
  { rip := baseInvNtt + 2200, mem := [] }, { rip := baseInvNtt + 2207, mem := [] },
  { rip := baseInvNtt + 2213, mem := [] }, { rip := baseInvNtt + 2219, mem := [] },
  { rip := baseInvNtt + 2225, mem := [.write (F + 576) 64] },
  { rip := baseInvNtt + 2233, mem := [.write (F + 704) 64] },
  { rip := baseInvNtt + 2241, mem := [.read (F + 768) 64] },
  { rip := baseInvNtt + 2249, mem := [.read (F + 896) 64] },
  { rip := baseInvNtt + 2257, mem := [] }, { rip := baseInvNtt + 2263, mem := [] },
  { rip := baseInvNtt + 2269, mem := [.read (roBase + 896) 8] },
  { rip := baseInvNtt + 2279, mem := [] }, { rip := baseInvNtt + 2285, mem := [] },
  { rip := baseInvNtt + 2292, mem := [] }, { rip := baseInvNtt + 2298, mem := [] },
  { rip := baseInvNtt + 2305, mem := [] },
  { rip := baseInvNtt + 2312, mem := [.read (roBase + 44) 4] },
  { rip := baseInvNtt + 2322, mem := [] }, { rip := baseInvNtt + 2328, mem := [] },
  { rip := baseInvNtt + 2334, mem := [] },
  { rip := baseInvNtt + 2340, mem := [.write (F + 896) 64] },
  { rip := baseInvNtt + 2348, mem := [.read (F + 832) 64] },
  { rip := baseInvNtt + 2356, mem := [.read (F + 960) 64] },
  { rip := baseInvNtt + 2364, mem := [] }, { rip := baseInvNtt + 2370, mem := [] },
  { rip := baseInvNtt + 2376, mem := [] }, { rip := baseInvNtt + 2382, mem := [] },
  { rip := baseInvNtt + 2389, mem := [] }, { rip := baseInvNtt + 2395, mem := [] },
  { rip := baseInvNtt + 2402, mem := [] }, { rip := baseInvNtt + 2409, mem := [] },
  { rip := baseInvNtt + 2415, mem := [] }, { rip := baseInvNtt + 2421, mem := [] },
  { rip := baseInvNtt + 2427, mem := [.write (F + 960) 64] }
]

def invNttLayer2Trace (F : Nat) : List StepObs :=
  invNttLayer2LoTrace F ++ invNttLayer2HiTrace F

private theorem invNtt_layer2_lo
    (s : State) (m0 : Memory) (F : Nat) (f : Nat → BitVec 32)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true) (hF_w : m0.accessible F 1024 true = true)
    (hro0 : RodataLoaded m0) (hF_ro : F + 1024 ≤ roBase ∨ roBase + roLen ≤ F)
    (hrip : s.rip = BitVec.ofNat 64 (baseInvNtt + 1629))
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hfom : FrameOnlyMod m0 s.mem F)
    (hArr : MemArray32 s.mem F (invL3 f))
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    ∃ s', ExecTo 58 s s' (invNttLayer2LoTrace F) ∧
      s'.rip = BitVec.ofNat 64 (baseInvNtt + 2031) ∧ s'.regs = s.regs ∧
      FrameOnlyMod m0 s'.mem F ∧
      (∀ c < 16, c ≠ 4 → c ≠ 5 → MemChunk32 s'.mem F c (fun j => (if c < 8 then invL2 f else invL3 f) (16 * c + j))) ∧
      Zmm32 s' 2 (fun j => invL2 f (16 * 4 + j)) ∧
      Zmm32 s' 3 (fun j => invL2 f (16 * 5 + j)) ∧
      ZmmHi32Mask s' 0 ∧ Zmm32 s' 1 (fun _ => negQ32) := by
  -- Block 0a (228..243): chunks (0, 2)
  obtain ⟨s1, ht228, hrip1, hm1, hr1, hC0_1, hz1_ne⟩ := exec_frame_load (by decide) (by decide) hrip (fetch_windowInvNtt 1629) decodeInvNtt_228 (c := 0) (by decide) hF_hi hF_al hF_r hr4 hfom (hArr 0 (by decide))
  obtain ⟨s2, ht229, hrip2, hm2, hr2, hC2_2, hz2_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip1) (fetch_windowInvNtt 1636) decodeInvNtt_229 (c := 2) (by decide) hF_hi hF_al hF_r (by rw [hr1, hr4]) (by rw [hm1]; exact hfom) (by rw [hm1]; exact hArr 2 (by decide))
  obtain ⟨s14, ht230_241, hrip14, hm14, hr14, hSum0a, hDiff0a, hZ7, hZB7, hz14_ne⟩ :=
    exec_inv_bfly_bc_mid (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip2)
      (fetch_windowInvNtt 1644) decodeInvNtt_230 (fetch_windowInvNtt 1650) decodeInvNtt_231
      (fetch_windowInvNtt 1656) decodeInvNtt_232 (fetch_windowInvNtt 1666) decodeInvNtt_233
      (fetch_windowInvNtt 1672) decodeInvNtt_234 (fetch_windowInvNtt 1679) decodeInvNtt_235
      (fetch_windowInvNtt 1685) decodeInvNtt_236 (fetch_windowInvNtt 1692) decodeInvNtt_237
      (fetch_windowInvNtt 1702) decodeInvNtt_238 (fetch_windowInvNtt 1709) decodeInvNtt_239
      (fetch_windowInvNtt 1715) decodeInvNtt_240 (fetch_windowInvNtt 1721) decodeInvNtt_241
      (offZB := 888) (offZ := 84) (by decide) (by decide) (by decide) (by decide) ro_nzb7 ro_nz7
      (by rw [hm2, hm1]; exact hfom.rodata hro0 hF_ro) (by decide)
      (hC0_1.of_zmm_eq (hz2_ne 2 (by decide))) hC2_2
      (by show s2.zmm 0 = _; rw [hz2_ne 0 (by decide), hz1_ne 0 (by decide)]; exact hz0)
      (hz1.of_zmm_eq (by rw [hz2_ne 1 (by decide), hz1_ne 1 (by decide)]))
  obtain ⟨s15, ht242, hrip15, hr15, hfom15, hM0_15, hP15, hz15⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip14) (fetch_windowInvNtt 1727) decodeInvNtt_242 (c := 0) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr14, hr2, hr1, hr4]) (by rw [hm14, hm2, hm1]; exact hfom)
    (hSum0a.congr (fun j hj => invL2_chunk_lo f (b := 0) (r := 0) (by decide) hj))
  obtain ⟨s16, ht243, hrip16, hr16, hfom16, hM2_16, hP16, hz16⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip15) (fetch_windowInvNtt 1734) decodeInvNtt_243 (c := 2) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr15, hr14, hr2, hr1, hr4]) hfom15
    ((hDiff0a.of_zmm_eq (hz15 2)).congr (fun j hj => invL2_chunk_hi f (b := 0) (r := 0) (by decide) hj))
  have hs16_regs : s16.regs = s.regs := by rw [hr16, hr15, hr14, hr2, hr1]
  have hs16_z0 : ZmmHi32Mask s16 0 := by show s16.zmm 0 = _; rw [hz16, hz15, hz14_ne 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz2_ne 0 (by decide), hz1_ne 0 (by decide)]; exact hz0
  have hs16_z1 : Zmm32 s16 1 (fun _ => negQ32) := hz1.of_zmm_eq (by rw [hz16, hz15, hz14_ne 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz2_ne 1 (by decide), hz1_ne 1 (by decide)])
  have hM16_u : ∀ c < 16, c ≠ 0 → c ≠ 2 → MemChunk32 s16.mem F c (fun j => invL3 f (16 * c + j)) := fun c hc h0 h2 =>
    hP16 c h2 _ (hP15 c h0 _ (by rw [hm14, hm2, hm1]; exact hArr c hc))
  -- Block 0b (244..257): chunks (1, 3)
  obtain ⟨s17, ht244, hrip17, hm17, hr17, hC1_17, hz17_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip16) (fetch_windowInvNtt 1742) decodeInvNtt_244 (c := 1) (by decide) hF_hi hF_al hF_r (by rw [hs16_regs, hr4]) hfom16 (hM16_u 1 (by decide) (by decide) (by decide))
  obtain ⟨s18, ht245, hrip18, hm18, hr18, hC3_18, hz18_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip17) (fetch_windowInvNtt 1750) decodeInvNtt_245 (c := 3) (by decide) hF_hi hF_al hF_r (by rw [hr17, hs16_regs, hr4]) (by rw [hm17]; exact hfom16) (by rw [hm17]; exact hM16_u 3 (by decide) (by decide) (by decide))
  obtain ⟨s28, ht246_255, hrip28, hm28, hr28, hSum0b, hDiff0b, hz28_ne⟩ :=
    exec_inv_bfly_rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip18)
      (fetch_windowInvNtt 1758) decodeInvNtt_246 (fetch_windowInvNtt 1764) decodeInvNtt_247
      (fetch_windowInvNtt 1770) decodeInvNtt_248 (fetch_windowInvNtt 1776) decodeInvNtt_249
      (fetch_windowInvNtt 1783) decodeInvNtt_250 (fetch_windowInvNtt 1789) decodeInvNtt_251
      (fetch_windowInvNtt 1796) decodeInvNtt_252 (fetch_windowInvNtt 1803) decodeInvNtt_253
      (fetch_windowInvNtt 1809) decodeInvNtt_254 (fetch_windowInvNtt 1815) decodeInvNtt_255
      (by decide) (hC1_17.of_zmm_eq (hz18_ne 2 (by decide))) hC3_18
      (hZ7.of_zmm_eq (by rw [hz18_ne 7 (by decide), hz17_ne 7 (by decide), hz16, hz15]))
      (hZB7.of_zmm_eq (by rw [hz18_ne 3 (by decide), hz17_ne 3 (by decide), hz16, hz15]))
      (by show s18.zmm 0 = _; rw [hz18_ne 0 (by decide), hz17_ne 0 (by decide)]; exact hs16_z0)
      (hs16_z1.of_zmm_eq (by rw [hz18_ne 1 (by decide), hz17_ne 1 (by decide)]))
  obtain ⟨s29, ht256, hrip29, hr29, hfom29, hM1_29, hP29, hz29⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip28) (fetch_windowInvNtt 1821) decodeInvNtt_256 (c := 1) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr28, hr18, hr17, hs16_regs, hr4]) (by rw [hm28, hm18, hm17]; exact hfom16)
    (hSum0b.congr (fun j hj => invL2_chunk_lo f (b := 0) (r := 1) (by decide) hj))
  obtain ⟨s30, ht257, hrip30, hr30, hfom30, hM3_30, hP30, hz30⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip29) (fetch_windowInvNtt 1829) decodeInvNtt_257 (c := 3) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr29, hr28, hr18, hr17, hs16_regs, hr4]) hfom29
    ((hDiff0b.of_zmm_eq (hz29 2)).congr (fun j hj => invL2_chunk_hi f (b := 0) (r := 1) (by decide) hj))
  have hs30_regs : s30.regs = s.regs := by rw [hr30, hr29, hr28, hr18, hr17, hs16_regs]
  have hs30_z0 : ZmmHi32Mask s30 0 := by show s30.zmm 0 = _; rw [hz30, hz29, hz28_ne 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz18_ne 0 (by decide), hz17_ne 0 (by decide)]; exact hs16_z0
  have hs30_z1 : Zmm32 s30 1 (fun _ => negQ32) := hs16_z1.of_zmm_eq (by rw [hz30, hz29, hz28_ne 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz18_ne 1 (by decide), hz17_ne 1 (by decide)])
  have hM30_u : ∀ c, 4 ≤ c → c < 16 → MemChunk32 s30.mem F c (fun j => invL3 f (16 * c + j)) := fun c hge hlt =>
    hP30 c (by omega) _ (hP29 c (by omega) _ (by rw [hm28, hm18, hm17]; exact hM16_u c hlt (by omega) (by omega)))
  -- Block 1a (258..272): chunks (4, 6), keep new c=4 in z2, store only c=6!
  obtain ⟨s31, ht258, hrip31, hm31, hr31, hC4_31, hz31_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip30) (fetch_windowInvNtt 1837) decodeInvNtt_258 (c := 4) (by decide) hF_hi hF_al hF_r (by rw [hs30_regs, hr4]) hfom30 (hM30_u 4 (by decide) (by decide))
  obtain ⟨s32, ht259, hrip32, hm32, hr32, hC6_32, hz32_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip31) (fetch_windowInvNtt 1845) decodeInvNtt_259 (c := 6) (by decide) hF_hi hF_al hF_r (by rw [hr31, hs30_regs, hr4]) (by rw [hm31]; exact hfom30) (by rw [hm31]; exact hM30_u 6 (by decide) (by decide))
  obtain ⟨s44, ht260_271, hrip44, hm44, hr44, hSum1a, hDiff1a, hZ6, hZB6, hz44_ne⟩ :=
    exec_inv_bfly_bc_mid (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip32)
      (fetch_windowInvNtt 1853) decodeInvNtt_260 (fetch_windowInvNtt 1859) decodeInvNtt_261
      (fetch_windowInvNtt 1865) decodeInvNtt_262 (fetch_windowInvNtt 1875) decodeInvNtt_263
      (fetch_windowInvNtt 1881) decodeInvNtt_264 (fetch_windowInvNtt 1888) decodeInvNtt_265
      (fetch_windowInvNtt 1894) decodeInvNtt_266 (fetch_windowInvNtt 1901) decodeInvNtt_267
      (fetch_windowInvNtt 1911) decodeInvNtt_268 (fetch_windowInvNtt 1918) decodeInvNtt_269
      (fetch_windowInvNtt 1924) decodeInvNtt_270 (fetch_windowInvNtt 1930) decodeInvNtt_271
      (offZB := 856) (offZ := 28) (by decide) (by decide) (by decide) (by decide) ro_nzb6 ro_nz6
      (by rw [hm32, hm31]; exact hfom30.rodata hro0 hF_ro) (by decide)
      (hC4_31.of_zmm_eq (hz32_ne 3 (by decide))) hC6_32
      (by show s32.zmm 0 = _; rw [hz32_ne 0 (by decide), hz31_ne 0 (by decide)]; exact hs30_z0)
      (hs30_z1.of_zmm_eq (by rw [hz32_ne 1 (by decide), hz31_ne 1 (by decide)]))
  obtain ⟨s45, ht272, hrip45, hr45, hfom45, hM6_45, hP45, hz45⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip44) (fetch_windowInvNtt 1936) decodeInvNtt_272 (c := 6) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr44, hr32, hr31, hs30_regs, hr4]) (by rw [hm44, hm32, hm31]; exact hfom30)
    (hDiff1a.congr (fun j hj => invL2_chunk_hi f (b := 1) (r := 0) (by decide) hj))
  have hs45_regs : s45.regs = s.regs := by rw [hr45, hr44, hr32, hr31, hs30_regs]
  have hs45_z0 : ZmmHi32Mask s45 0 := by show s45.zmm 0 = _; rw [hz45, hz44_ne 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz32_ne 0 (by decide), hz31_ne 0 (by decide)]; exact hs30_z0
  have hs45_z1 : Zmm32 s45 1 (fun _ => negQ32) := hs30_z1.of_zmm_eq (by rw [hz45, hz44_ne 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz32_ne 1 (by decide), hz31_ne 1 (by decide)])
  have hM45_u : ∀ c, 5 ≤ c → c < 16 → c ≠ 6 → MemChunk32 s45.mem F c (fun j => invL3 f (16 * c + j)) := fun c hge hlt h6 =>
    hP45 c h6 _ (by rw [hm44, hm32, hm31]; exact hM30_u c (by omega) hlt)
  -- Block 1b (273..285): chunks (5, 7), keep new c=5 in z3, store only c=7! (z2 untouched!)
  obtain ⟨s46, ht273, hrip46, hm46, hr46, hC5_46, hz46_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip45) (fetch_windowInvNtt 1944) decodeInvNtt_273 (c := 5) (by decide) hF_hi hF_al hF_r (by rw [hs45_regs, hr4]) hfom45 (hM45_u 5 (by decide) (by decide) (by decide))
  obtain ⟨s47, ht274, hrip47, hm47, hr47, hC7_47, hz47_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip46) (fetch_windowInvNtt 1952) decodeInvNtt_274 (c := 7) (by decide) hF_hi hF_al hF_r (by rw [hr46, hs45_regs, hr4]) (by rw [hm46]; exact hfom45) (by rw [hm46]; exact hM45_u 7 (by decide) (by decide) (by decide))
  obtain ⟨s57, ht275_284, hrip57, hm57, hr57, hSum1b, hDiff1b, hz57_ne⟩ :=
    exec_inv_bfly_rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip47)
      (fetch_windowInvNtt 1960) decodeInvNtt_275 (fetch_windowInvNtt 1966) decodeInvNtt_276
      (fetch_windowInvNtt 1972) decodeInvNtt_277 (fetch_windowInvNtt 1978) decodeInvNtt_278
      (fetch_windowInvNtt 1985) decodeInvNtt_279 (fetch_windowInvNtt 1991) decodeInvNtt_280
      (fetch_windowInvNtt 1998) decodeInvNtt_281 (fetch_windowInvNtt 2005) decodeInvNtt_282
      (fetch_windowInvNtt 2011) decodeInvNtt_283 (fetch_windowInvNtt 2017) decodeInvNtt_284
      (by decide) (hC5_46.of_zmm_eq (hz47_ne 5 (by decide))) hC7_47
      (hZ6.of_zmm_eq (by rw [hz47_ne 7 (by decide), hz46_ne 7 (by decide), hz45]))
      (hZB6.of_zmm_eq (by rw [hz47_ne 4 (by decide), hz46_ne 4 (by decide), hz45]))
      (by show s47.zmm 0 = _; rw [hz47_ne 0 (by decide), hz46_ne 0 (by decide)]; exact hs45_z0)
      (hs45_z1.of_zmm_eq (by rw [hz47_ne 1 (by decide), hz46_ne 1 (by decide)]))
  obtain ⟨s58, ht285, hrip58, hr58, hfom58, hM7_58, hP58, hz58⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip57) (fetch_windowInvNtt 2023) decodeInvNtt_285 (c := 7) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr57, hr47, hr46, hs45_regs, hr4]) (by rw [hm57, hm47, hm46]; exact hfom45)
    (hDiff1b.congr (fun j hj => invL2_chunk_hi f (b := 1) (r := 1) (by decide) hj))
  refine ⟨s58, ?_, rip_norm hrip58, by rw [hr58, hr57, hr47, hr46, hs45_regs], hfom58, ?_,
    (hSum1a.congr (fun j hj => invL2_chunk_lo f (b := 1) (r := 0) (by decide) hj)).of_zmm_eq
      (by rw [hz58, hz57_ne 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz47_ne 2 (by decide), hz46_ne 2 (by decide), hz45]),
    (hSum1b.congr (fun j hj => invL2_chunk_lo f (b := 1) (r := 1) (by decide) hj)).of_zmm_eq (hz58 3),
    by show s58.zmm 0 = _; rw [hz58, hz57_ne 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz47_ne 0 (by decide), hz46_ne 0 (by decide)]; exact hs45_z0,
    hs45_z1.of_zmm_eq (by rw [hz58, hz57_ne 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz47_ne 1 (by decide), hz46_ne 1 (by decide)])⟩
  · have hA := ht228.trans ht229 |>.trans ht230_241 |>.trans ht242 |>.trans ht243
      |>.trans ht244 |>.trans ht245 |>.trans ht246_255 |>.trans ht256 |>.trans ht257
    have hB := ht258.trans ht259 |>.trans ht260_271 |>.trans ht272
      |>.trans ht273 |>.trans ht274 |>.trans ht275_284 |>.trans ht285
    have hAll := hA.trans hB
    simpa only [invNttLayer2LoTrace, List.cons_append, List.nil_append] using hAll
  · intro c hc hne4 hne5
    by_cases hlt : c < 8
    · simp only [hlt, ↓reduceIte]
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 6 ∨ c = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact hP58 0 (by decide) _ (by rw [hm57, hm47, hm46]; exact hP45 0 (by decide) _ (by rw [hm44, hm32, hm31]; exact hP30 0 (by decide) _ (hP29 0 (by decide) _ (by rw [hm28, hm18, hm17]; exact hP16 0 (by decide) _ hM0_15))))
      · exact hP58 1 (by decide) _ (by rw [hm57, hm47, hm46]; exact hP45 1 (by decide) _ (by rw [hm44, hm32, hm31]; exact hP30 1 (by decide) _ hM1_29))
      · exact hP58 2 (by decide) _ (by rw [hm57, hm47, hm46]; exact hP45 2 (by decide) _ (by rw [hm44, hm32, hm31]; exact hP30 2 (by decide) _ (hP29 2 (by decide) _ (by rw [hm28, hm18, hm17]; exact hM2_16))))
      · exact hP58 3 (by decide) _ (by rw [hm57, hm47, hm46]; exact hP45 3 (by decide) _ (by rw [hm44, hm32, hm31]; exact hM3_30))
      · exact hP58 6 (by decide) _ (by rw [hm57, hm47, hm46]; exact hM6_45)
      · exact hM7_58
    · simp only [hlt, ↓reduceIte]
      exact hP58 c (by omega) _ (by rw [hm57, hm47, hm46]; exact hM45_u c (by omega) hc (by omega))

private theorem invNtt_layer2_hi
    (s : State) (m0 : Memory) (F : Nat) (f : Nat → BitVec 32)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true) (hF_w : m0.accessible F 1024 true = true)
    (hro0 : RodataLoaded m0) (hF_ro : F + 1024 ≤ roBase ∨ roBase + roLen ≤ F)
    (hrip : s.rip = BitVec.ofNat 64 (baseInvNtt + 2031))
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hfom : FrameOnlyMod m0 s.mem F)
    (hArr : ∀ c < 16, c ≠ 4 → c ≠ 5 → MemChunk32 s.mem F c (fun j => (if c < 8 then invL2 f else invL3 f) (16 * c + j)))
    (hz2 : Zmm32 s 2 (fun j => invL2 f (16 * 4 + j)))
    (hz3 : Zmm32 s 3 (fun j => invL2 f (16 * 5 + j)))
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    ∃ s', ExecTo 58 s s' (invNttLayer2HiTrace F) ∧
      s'.rip = BitVec.ofNat 64 (baseInvNtt + 2435) ∧ s'.regs = s.regs ∧
      FrameOnlyMod m0 s'.mem F ∧
      (∀ c < 16, c ≠ 4 → c ≠ 5 → c ≠ 12 → c ≠ 13 → MemChunk32 s'.mem F c (fun j => invL2 f (16 * c + j))) ∧
      Zmm32 s' 2 (fun j => invL2 f (16 * 4 + j)) ∧
      Zmm32 s' 3 (fun j => invL2 f (16 * 5 + j)) ∧
      Zmm32 s' 4 (fun j => invL2 f (16 * 12 + j)) ∧
      Zmm32 s' 5 (fun j => invL2 f (16 * 13 + j)) ∧
      ZmmHi32Mask s' 0 ∧ Zmm32 s' 1 (fun _ => negQ32) := by
  have hArrHi : ∀ c, 8 ≤ c → c < 16 → MemChunk32 s.mem F c (fun j => invL3 f (16 * c + j)) := fun c hge hlt => by
    have h := hArr c hlt (by omega) (by omega); simp only [show ¬(c < 8) by omega, ↓reduceIte] at h; exact h
  -- Block 2a (286..301): chunks (8, 10)
  obtain ⟨s1, ht286, hrip1, hm1, hr1, hC8_1, hz1_ne⟩ := exec_frame_load (by decide) (by decide) hrip (fetch_windowInvNtt 2031) decodeInvNtt_286 (c := 8) (by decide) hF_hi hF_al hF_r hr4 hfom (hArrHi 8 (by decide) (by decide))
  obtain ⟨s2, ht287, hrip2, hm2, hr2, hC10_2, hz2_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip1) (fetch_windowInvNtt 2039) decodeInvNtt_287 (c := 10) (by decide) hF_hi hF_al hF_r (by rw [hr1, hr4]) (by rw [hm1]; exact hfom) (by rw [hm1]; exact hArrHi 10 (by decide) (by decide))
  obtain ⟨s14, ht288_299, hrip14, hm14, hr14, hSum2a, hDiff2a, hZ5, hZB5, hz14_ne⟩ :=
    exec_inv_bfly_bc_after (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip2)
      (fetch_windowInvNtt 2047) decodeInvNtt_288 (fetch_windowInvNtt 2053) decodeInvNtt_289
      (fetch_windowInvNtt 2059) decodeInvNtt_290 (fetch_windowInvNtt 2069) decodeInvNtt_291
      (fetch_windowInvNtt 2075) decodeInvNtt_292 (fetch_windowInvNtt 2082) decodeInvNtt_293
      (fetch_windowInvNtt 2088) decodeInvNtt_294 (fetch_windowInvNtt 2095) decodeInvNtt_295
      (fetch_windowInvNtt 2102) decodeInvNtt_296 (fetch_windowInvNtt 2112) decodeInvNtt_297
      (fetch_windowInvNtt 2118) decodeInvNtt_298 (fetch_windowInvNtt 2124) decodeInvNtt_299
      (offZB := 808) (offZ := 76) (by decide) (by decide) (by decide) (by decide) ro_nzb5 ro_nz5
      (by rw [hm2, hm1]; exact hfom.rodata hro0 hF_ro) (by decide)
      (hC8_1.of_zmm_eq (hz2_ne 4 (by decide))) hC10_2
      (by show s2.zmm 0 = _; rw [hz2_ne 0 (by decide), hz1_ne 0 (by decide)]; exact hz0)
      (hz1.of_zmm_eq (by rw [hz2_ne 1 (by decide), hz1_ne 1 (by decide)]))
  obtain ⟨s15, ht300, hrip15, hr15, hfom15, hM8_15, hP15, hz15⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip14) (fetch_windowInvNtt 2130) decodeInvNtt_300 (c := 8) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr14, hr2, hr1, hr4]) (by rw [hm14, hm2, hm1]; exact hfom)
    (hSum2a.congr (fun j hj => invL2_chunk_lo f (b := 2) (r := 0) (by decide) hj))
  obtain ⟨s16, ht301, hrip16, hr16, hfom16, hM10_16, hP16, hz16⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip15) (fetch_windowInvNtt 2138) decodeInvNtt_301 (c := 10) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr15, hr14, hr2, hr1, hr4]) hfom15
    ((hDiff2a.of_zmm_eq (hz15 4)).congr (fun j hj => invL2_chunk_hi f (b := 2) (r := 0) (by decide) hj))
  have hs16_regs : s16.regs = s.regs := by rw [hr16, hr15, hr14, hr2, hr1]
  have hs16_z03 : ∀ m < 4, s16.zmm m = s.zmm m := fun m hm => by
    rw [hz16, hz15, hz14_ne m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hz2_ne m (by omega), hz1_ne m (by omega)]
  have hM16_hi : ∀ c, 8 ≤ c → c < 16 → c ≠ 8 → c ≠ 10 → MemChunk32 s16.mem F c (fun j => invL3 f (16 * c + j)) := fun c hge hlt h8 h10 =>
    hP16 c h10 _ (hP15 c h8 _ (by rw [hm14, hm2, hm1]; exact hArrHi c hge hlt))
  -- Block 2b (302..315): chunks (9, 11)
  obtain ⟨s17, ht302, hrip17, hm17, hr17, hC9_17, hz17_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip16) (fetch_windowInvNtt 2146) decodeInvNtt_302 (c := 9) (by decide) hF_hi hF_al hF_r (by rw [hs16_regs, hr4]) hfom16 (hM16_hi 9 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s18, ht303, hrip18, hm18, hr18, hC11_18, hz18_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip17) (fetch_windowInvNtt 2154) decodeInvNtt_303 (c := 11) (by decide) hF_hi hF_al hF_r (by rw [hr17, hs16_regs, hr4]) (by rw [hm17]; exact hfom16) (by rw [hm17]; exact hM16_hi 11 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s28, ht304_313, hrip28, hm28, hr28, hSum2b, hDiff2b, hz28_ne⟩ :=
    exec_inv_bfly_rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip18)
      (fetch_windowInvNtt 2162) decodeInvNtt_304 (fetch_windowInvNtt 2168) decodeInvNtt_305
      (fetch_windowInvNtt 2174) decodeInvNtt_306 (fetch_windowInvNtt 2180) decodeInvNtt_307
      (fetch_windowInvNtt 2187) decodeInvNtt_308 (fetch_windowInvNtt 2193) decodeInvNtt_309
      (fetch_windowInvNtt 2200) decodeInvNtt_310 (fetch_windowInvNtt 2207) decodeInvNtt_311
      (fetch_windowInvNtt 2213) decodeInvNtt_312 (fetch_windowInvNtt 2219) decodeInvNtt_313
      (by decide) (hC9_17.of_zmm_eq (hz18_ne 4 (by decide))) hC11_18
      (hZ5.of_zmm_eq (by rw [hz18_ne 8 (by decide), hz17_ne 8 (by decide), hz16, hz15]))
      (hZB5.of_zmm_eq (by rw [hz18_ne 5 (by decide), hz17_ne 5 (by decide), hz16, hz15]))
      (by show s18.zmm 0 = _; rw [hz18_ne 0 (by decide), hz17_ne 0 (by decide), hs16_z03 0 (by decide)]; exact hz0)
      (hz1.of_zmm_eq (by rw [hz18_ne 1 (by decide), hz17_ne 1 (by decide), hs16_z03 1 (by decide)]))
  obtain ⟨s29, ht314, hrip29, hr29, hfom29, hM9_29, hP29, hz29⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip28) (fetch_windowInvNtt 2225) decodeInvNtt_314 (c := 9) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr28, hr18, hr17, hs16_regs, hr4]) (by rw [hm28, hm18, hm17]; exact hfom16)
    (hSum2b.congr (fun j hj => invL2_chunk_lo f (b := 2) (r := 1) (by decide) hj))
  obtain ⟨s30, ht315, hrip30, hr30, hfom30, hM11_30, hP30, hz30⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip29) (fetch_windowInvNtt 2233) decodeInvNtt_315 (c := 11) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr29, hr28, hr18, hr17, hs16_regs, hr4]) hfom29
    ((hDiff2b.of_zmm_eq (hz29 4)).congr (fun j hj => invL2_chunk_hi f (b := 2) (r := 1) (by decide) hj))
  have hs30_regs : s30.regs = s.regs := by rw [hr30, hr29, hr28, hr18, hr17, hs16_regs]
  have hs30_z03 : ∀ m < 4, s30.zmm m = s.zmm m := fun m hm => by
    rw [hz30, hz29, hz28_ne m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hz18_ne m (by omega), hz17_ne m (by omega), hs16_z03 m hm]
  have hM30_hi : ∀ c, 12 ≤ c → c < 16 → MemChunk32 s30.mem F c (fun j => invL3 f (16 * c + j)) := fun c hge hlt =>
    hP30 c (by omega) _ (hP29 c (by omega) _ (by rw [hm28, hm18, hm17]; exact hM16_hi c (by omega) hlt (by omega) (by omega)))
  -- Block 3a (316..330): chunks (12, 14), keep new c=12 in z4, store only c=14!
  obtain ⟨s31, ht316, hrip31, hm31, hr31, hC12_31, hz31_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip30) (fetch_windowInvNtt 2241) decodeInvNtt_316 (c := 12) (by decide) hF_hi hF_al hF_r (by rw [hs30_regs, hr4]) hfom30 (hM30_hi 12 (by decide) (by decide))
  obtain ⟨s32, ht317, hrip32, hm32, hr32, hC14_32, hz32_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip31) (fetch_windowInvNtt 2249) decodeInvNtt_317 (c := 14) (by decide) hF_hi hF_al hF_r (by rw [hr31, hs30_regs, hr4]) (by rw [hm31]; exact hfom30) (by rw [hm31]; exact hM30_hi 14 (by decide) (by decide))
  obtain ⟨s44, ht318_329, hrip44, hm44, hr44, hSum3a, hDiff3a, hZ4, hZB4, hz44_ne⟩ :=
    exec_inv_bfly_bc_after (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip32)
      (fetch_windowInvNtt 2257) decodeInvNtt_318 (fetch_windowInvNtt 2263) decodeInvNtt_319
      (fetch_windowInvNtt 2269) decodeInvNtt_320 (fetch_windowInvNtt 2279) decodeInvNtt_321
      (fetch_windowInvNtt 2285) decodeInvNtt_322 (fetch_windowInvNtt 2292) decodeInvNtt_323
      (fetch_windowInvNtt 2298) decodeInvNtt_324 (fetch_windowInvNtt 2305) decodeInvNtt_325
      (fetch_windowInvNtt 2312) decodeInvNtt_326 (fetch_windowInvNtt 2322) decodeInvNtt_327
      (fetch_windowInvNtt 2328) decodeInvNtt_328 (fetch_windowInvNtt 2334) decodeInvNtt_329
      (offZB := 896) (offZ := 44) (by decide) (by decide) (by decide) (by decide) ro_nzb4 ro_nz4
      (by rw [hm32, hm31]; exact hfom30.rodata hro0 hF_ro) (by decide)
      (hC12_31.of_zmm_eq (hz32_ne 5 (by decide))) hC14_32
      (by show s32.zmm 0 = _; rw [hz32_ne 0 (by decide), hz31_ne 0 (by decide), hs30_z03 0 (by decide)]; exact hz0)
      (hz1.of_zmm_eq (by rw [hz32_ne 1 (by decide), hz31_ne 1 (by decide), hs30_z03 1 (by decide)]))
  obtain ⟨s45, ht330, hrip45, hr45, hfom45, hM14_45, hP45, hz45⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip44) (fetch_windowInvNtt 2340) decodeInvNtt_330 (c := 14) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr44, hr32, hr31, hs30_regs, hr4]) (by rw [hm44, hm32, hm31]; exact hfom30)
    (hDiff3a.congr (fun j hj => invL2_chunk_hi f (b := 3) (r := 0) (by decide) hj))
  have hs45_regs : s45.regs = s.regs := by rw [hr45, hr44, hr32, hr31, hs30_regs]
  have hs45_z03 : ∀ m < 4, s45.zmm m = s.zmm m := fun m hm => by
    rw [hz45, hz44_ne m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hz32_ne m (by omega), hz31_ne m (by omega), hs30_z03 m hm]
  have hM45_hi : ∀ c, 13 ≤ c → c < 16 → c ≠ 14 → MemChunk32 s45.mem F c (fun j => invL3 f (16 * c + j)) := fun c hge hlt h14 =>
    hP45 c h14 _ (by rw [hm44, hm32, hm31]; exact hM30_hi c (by omega) hlt)
  -- Block 3b (331..343): chunks (13, 15), keep new c=13 in z5, store only c=15! (z0..z4 untouched!)
  obtain ⟨s46, ht331, hrip46, hm46, hr46, hC13_46, hz46_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip45) (fetch_windowInvNtt 2348) decodeInvNtt_331 (c := 13) (by decide) hF_hi hF_al hF_r (by rw [hs45_regs, hr4]) hfom45 (hM45_hi 13 (by decide) (by decide) (by decide))
  obtain ⟨s47, ht332, hrip47, hm47, hr47, hC15_47, hz47_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip46) (fetch_windowInvNtt 2356) decodeInvNtt_332 (c := 15) (by decide) hF_hi hF_al hF_r (by rw [hr46, hs45_regs, hr4]) (by rw [hm46]; exact hfom45) (by rw [hm46]; exact hM45_hi 15 (by decide) (by decide) (by decide))
  obtain ⟨s57, ht333_342, hrip57, hm57, hr57, hSum3b, hDiff3b, hz57_ne⟩ :=
    exec_inv_bfly_rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip47)
      (fetch_windowInvNtt 2364) decodeInvNtt_333 (fetch_windowInvNtt 2370) decodeInvNtt_334
      (fetch_windowInvNtt 2376) decodeInvNtt_335 (fetch_windowInvNtt 2382) decodeInvNtt_336
      (fetch_windowInvNtt 2389) decodeInvNtt_337 (fetch_windowInvNtt 2395) decodeInvNtt_338
      (fetch_windowInvNtt 2402) decodeInvNtt_339 (fetch_windowInvNtt 2409) decodeInvNtt_340
      (fetch_windowInvNtt 2415) decodeInvNtt_341 (fetch_windowInvNtt 2421) decodeInvNtt_342
      (by decide) (hC13_46.of_zmm_eq (hz47_ne 7 (by decide))) hC15_47
      (hZ4.of_zmm_eq (by rw [hz47_ne 8 (by decide), hz46_ne 8 (by decide), hz45]))
      (hZB4.of_zmm_eq (by rw [hz47_ne 6 (by decide), hz46_ne 6 (by decide), hz45]))
      (by show s47.zmm 0 = _; rw [hz47_ne 0 (by decide), hz46_ne 0 (by decide), hs45_z03 0 (by decide)]; exact hz0)
      (hz1.of_zmm_eq (by rw [hz47_ne 1 (by decide), hz46_ne 1 (by decide), hs45_z03 1 (by decide)]))
  obtain ⟨s58, ht343, hrip58, hr58, hfom58, hM15_58, hP58, hz58⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip57) (fetch_windowInvNtt 2427) decodeInvNtt_343 (c := 15) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr57, hr47, hr46, hs45_regs, hr4]) (by rw [hm57, hm47, hm46]; exact hfom45)
    (hDiff3b.congr (fun j hj => invL2_chunk_hi f (b := 3) (r := 1) (by decide) hj))
  have hs58_z03 : ∀ m < 4, s58.zmm m = s.zmm m := fun m hm => by
    rw [hz58, hz57_ne m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hz47_ne m (by omega), hz46_ne m (by omega), hs45_z03 m hm]
  refine ⟨s58, ?_, rip_norm hrip58, by rw [hr58, hr57, hr47, hr46, hs45_regs], hfom58, ?_,
    hz2.of_zmm_eq (hs58_z03 2 (by decide)), hz3.of_zmm_eq (hs58_z03 3 (by decide)),
    (hSum3a.congr (fun j hj => invL2_chunk_lo f (b := 3) (r := 0) (by decide) hj)).of_zmm_eq
      (by rw [hz58, hz57_ne 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hz47_ne 4 (by decide), hz46_ne 4 (by decide), hz45]),
    (hSum3b.congr (fun j hj => invL2_chunk_lo f (b := 3) (r := 1) (by decide) hj)).of_zmm_eq (hz58 5),
    by show s58.zmm 0 = _; rw [hs58_z03 0 (by decide)]; exact hz0,
    hz1.of_zmm_eq (hs58_z03 1 (by decide))⟩
  · have hA := ht286.trans ht287 |>.trans ht288_299 |>.trans ht300 |>.trans ht301
      |>.trans ht302 |>.trans ht303 |>.trans ht304_313 |>.trans ht314 |>.trans ht315
    have hB := ht316.trans ht317 |>.trans ht318_329 |>.trans ht330
      |>.trans ht331 |>.trans ht332 |>.trans ht333_342 |>.trans ht343
    have hAll := hA.trans hB
    simpa only [invNttLayer2HiTrace, List.cons_append, List.nil_append] using hAll
  · intro c hc h4 h5 h12 h13
    by_cases hlt : c < 8
    · have h0 := hArr c hc h4 h5; simp only [hlt, ↓reduceIte] at h0
      exact hP58 c (by omega) _ (by rw [hm57, hm47, hm46]; exact hP45 c (by omega) _ (by rw [hm44, hm32, hm31]; exact hP30 c (by omega) _ (hP29 c (by omega) _ (by rw [hm28, hm18, hm17]; exact hP16 c (by omega) _ (hP15 c (by omega) _ (by rw [hm14, hm2, hm1]; exact h0))))))
    · rcases (show c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 14 ∨ c = 15 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact hP58 8 (by decide) _ (by rw [hm57, hm47, hm46]; exact hP45 8 (by decide) _ (by rw [hm44, hm32, hm31]; exact hP30 8 (by decide) _ (hP29 8 (by decide) _ (by rw [hm28, hm18, hm17]; exact hP16 8 (by decide) _ hM8_15))))
      · exact hP58 9 (by decide) _ (by rw [hm57, hm47, hm46]; exact hP45 9 (by decide) _ (by rw [hm44, hm32, hm31]; exact hP30 9 (by decide) _ hM9_29))
      · exact hP58 10 (by decide) _ (by rw [hm57, hm47, hm46]; exact hP45 10 (by decide) _ (by rw [hm44, hm32, hm31]; exact hP30 10 (by decide) _ (hP29 10 (by decide) _ (by rw [hm28, hm18, hm17]; exact hM10_16))))
      · exact hP58 11 (by decide) _ (by rw [hm57, hm47, hm46]; exact hP45 11 (by decide) _ (by rw [hm44, hm32, hm31]; exact hM11_30))
      · exact hP58 14 (by decide) _ (by rw [hm57, hm47, hm46]; exact hM14_45)
      · exact hM15_58

private theorem invNtt_layer2
    (s : State) (m0 : Memory) (F : Nat) (f : Nat → BitVec 32)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true) (hF_w : m0.accessible F 1024 true = true)
    (hro0 : RodataLoaded m0) (hF_ro : F + 1024 ≤ roBase ∨ roBase + roLen ≤ F)
    (hrip : s.rip = BitVec.ofNat 64 (baseInvNtt + 1629))
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hfom : FrameOnlyMod m0 s.mem F)
    (hArr : MemArray32 s.mem F (invL3 f))
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    ∃ s', ExecTo 116 s s' (invNttLayer2Trace F) ∧
      s'.rip = BitVec.ofNat 64 (baseInvNtt + 2435) ∧ s'.regs = s.regs ∧
      FrameOnlyMod m0 s'.mem F ∧
      (∀ c < 16, c ≠ 4 → c ≠ 5 → c ≠ 12 → c ≠ 13 → MemChunk32 s'.mem F c (fun j => invL2 f (16 * c + j))) ∧
      Zmm32 s' 2 (fun j => invL2 f (16 * 4 + j)) ∧
      Zmm32 s' 3 (fun j => invL2 f (16 * 5 + j)) ∧
      Zmm32 s' 4 (fun j => invL2 f (16 * 12 + j)) ∧
      Zmm32 s' 5 (fun j => invL2 f (16 * 13 + j)) ∧
      ZmmHi32Mask s' 0 ∧ Zmm32 s' 1 (fun _ => negQ32) := by
  obtain ⟨sM, htLo, hripM, hrM, hfomM, hArrM, hzM2, hzM3, hzM0, hzM1⟩ :=
    invNtt_layer2_lo s m0 F f hF_hi hF_al hF_r hF_w hro0 hF_ro hrip hr4 hfom hArr hz0 hz1
  obtain ⟨s', htHi, hrip', hr', hfom', hArr', hz'2, hz'3, hz'4, hz'5, hz'0, hz'1⟩ :=
    invNtt_layer2_hi sM m0 F f hF_hi hF_al hF_r hF_w hro0 hF_ro hripM (by rw [hrM, hr4]) hfomM hArrM hzM2 hzM3 hzM0 hzM1
  exact ⟨s', htLo.trans htHi, hrip', hr'.trans hrM, hfom', hArr', hz'2, hz'3, hz'4, hz'5, hz'0, hz'1⟩

/-! ## Section 5: Unrolled Layer 1 (112 steps: instructions 344..455) -/

def invNttLayer1B0Trace (F : Nat) : List StepObs := [
  { rip := baseInvNtt + 2435, mem := [.read (F + 0) 64] },
  { rip := baseInvNtt + 2442, mem := [] },
  { rip := baseInvNtt + 2448, mem := [.read (roBase + 840) 8] },
  { rip := baseInvNtt + 2458, mem := [] }, { rip := baseInvNtt + 2464, mem := [] },
  { rip := baseInvNtt + 2470, mem := [] }, { rip := baseInvNtt + 2477, mem := [] },
  { rip := baseInvNtt + 2483, mem := [] }, { rip := baseInvNtt + 2490, mem := [] },
  { rip := baseInvNtt + 2497, mem := [.read (roBase + 20) 4] },
  { rip := baseInvNtt + 2507, mem := [] }, { rip := baseInvNtt + 2513, mem := [] },
  { rip := baseInvNtt + 2519, mem := [] },
  { rip := baseInvNtt + 2525, mem := [.write (F + 0) 64] },
  { rip := baseInvNtt + 2532, mem := [.write (F + 256) 64] },
  { rip := baseInvNtt + 2540, mem := [.read (F + 64) 64] },
  { rip := baseInvNtt + 2548, mem := [] }, { rip := baseInvNtt + 2554, mem := [] },
  { rip := baseInvNtt + 2560, mem := [] }, { rip := baseInvNtt + 2566, mem := [] },
  { rip := baseInvNtt + 2573, mem := [] }, { rip := baseInvNtt + 2579, mem := [] },
  { rip := baseInvNtt + 2586, mem := [] }, { rip := baseInvNtt + 2593, mem := [] },
  { rip := baseInvNtt + 2599, mem := [] }, { rip := baseInvNtt + 2605, mem := [] },
  { rip := baseInvNtt + 2611, mem := [.write (F + 64) 64] },
  { rip := baseInvNtt + 2619, mem := [.write (F + 320) 64] },
  { rip := baseInvNtt + 2627, mem := [.read (F + 128) 64] },
  { rip := baseInvNtt + 2635, mem := [.read (F + 384) 64] },
  { rip := baseInvNtt + 2643, mem := [] }, { rip := baseInvNtt + 2649, mem := [] },
  { rip := baseInvNtt + 2655, mem := [] }, { rip := baseInvNtt + 2661, mem := [] },
  { rip := baseInvNtt + 2668, mem := [] }, { rip := baseInvNtt + 2674, mem := [] },
  { rip := baseInvNtt + 2681, mem := [] }, { rip := baseInvNtt + 2688, mem := [] },
  { rip := baseInvNtt + 2694, mem := [] }, { rip := baseInvNtt + 2700, mem := [] },
  { rip := baseInvNtt + 2706, mem := [.write (F + 128) 64] },
  { rip := baseInvNtt + 2714, mem := [.write (F + 384) 64] },
  { rip := baseInvNtt + 2722, mem := [.read (F + 192) 64] },
  { rip := baseInvNtt + 2730, mem := [.read (F + 448) 64] },
  { rip := baseInvNtt + 2738, mem := [] }, { rip := baseInvNtt + 2744, mem := [] },
  { rip := baseInvNtt + 2750, mem := [] }, { rip := baseInvNtt + 2756, mem := [] },
  { rip := baseInvNtt + 2763, mem := [] }, { rip := baseInvNtt + 2769, mem := [] },
  { rip := baseInvNtt + 2776, mem := [] }, { rip := baseInvNtt + 2783, mem := [] },
  { rip := baseInvNtt + 2789, mem := [] }, { rip := baseInvNtt + 2795, mem := [] },
  { rip := baseInvNtt + 2801, mem := [.write (F + 192) 64] },
  { rip := baseInvNtt + 2809, mem := [.write (F + 448) 64] }
]

def invNttLayer1B1Trace (F : Nat) : List StepObs := [
  { rip := baseInvNtt + 2817, mem := [.read (F + 512) 64] },
  { rip := baseInvNtt + 2825, mem := [] }, { rip := baseInvNtt + 2831, mem := [] },
  { rip := baseInvNtt + 2837, mem := [.read (roBase + 912) 8] },
  { rip := baseInvNtt + 2847, mem := [] }, { rip := baseInvNtt + 2853, mem := [] },
  { rip := baseInvNtt + 2860, mem := [] }, { rip := baseInvNtt + 2866, mem := [] },
  { rip := baseInvNtt + 2873, mem := [] },
  { rip := baseInvNtt + 2880, mem := [.read (roBase + 64) 4] },
  { rip := baseInvNtt + 2890, mem := [] }, { rip := baseInvNtt + 2896, mem := [] },
  { rip := baseInvNtt + 2902, mem := [] },
  { rip := baseInvNtt + 2908, mem := [.write (F + 512) 64] },
  { rip := baseInvNtt + 2916, mem := [.write (F + 768) 64] },
  { rip := baseInvNtt + 2924, mem := [.read (F + 576) 64] },
  { rip := baseInvNtt + 2932, mem := [] }, { rip := baseInvNtt + 2938, mem := [] },
  { rip := baseInvNtt + 2944, mem := [] }, { rip := baseInvNtt + 2950, mem := [] },
  { rip := baseInvNtt + 2957, mem := [] }, { rip := baseInvNtt + 2963, mem := [] },
  { rip := baseInvNtt + 2970, mem := [] }, { rip := baseInvNtt + 2977, mem := [] },
  { rip := baseInvNtt + 2983, mem := [] }, { rip := baseInvNtt + 2989, mem := [] },
  { rip := baseInvNtt + 2995, mem := [.write (F + 576) 64] },
  { rip := baseInvNtt + 3003, mem := [.write (F + 832) 64] },
  { rip := baseInvNtt + 3011, mem := [.read (F + 640) 64] },
  { rip := baseInvNtt + 3019, mem := [.read (F + 896) 64] },
  { rip := baseInvNtt + 3027, mem := [] }, { rip := baseInvNtt + 3033, mem := [] },
  { rip := baseInvNtt + 3039, mem := [] }, { rip := baseInvNtt + 3045, mem := [] },
  { rip := baseInvNtt + 3052, mem := [] }, { rip := baseInvNtt + 3058, mem := [] },
  { rip := baseInvNtt + 3065, mem := [] }, { rip := baseInvNtt + 3072, mem := [] },
  { rip := baseInvNtt + 3078, mem := [] }, { rip := baseInvNtt + 3084, mem := [] },
  { rip := baseInvNtt + 3090, mem := [.write (F + 640) 64] },
  { rip := baseInvNtt + 3098, mem := [.write (F + 896) 64] },
  { rip := baseInvNtt + 3106, mem := [.read (F + 704) 64] },
  { rip := baseInvNtt + 3114, mem := [.read (F + 960) 64] },
  { rip := baseInvNtt + 3122, mem := [] }, { rip := baseInvNtt + 3128, mem := [] },
  { rip := baseInvNtt + 3134, mem := [] }, { rip := baseInvNtt + 3140, mem := [] },
  { rip := baseInvNtt + 3147, mem := [] }, { rip := baseInvNtt + 3153, mem := [] },
  { rip := baseInvNtt + 3160, mem := [] }, { rip := baseInvNtt + 3167, mem := [] },
  { rip := baseInvNtt + 3173, mem := [] }, { rip := baseInvNtt + 3179, mem := [] },
  { rip := baseInvNtt + 3185, mem := [.write (F + 704) 64] },
  { rip := baseInvNtt + 3193, mem := [.write (F + 960) 64] }
]

def invNttLayer1Trace (F : Nat) : List StepObs :=
  invNttLayer1B0Trace F ++ invNttLayer1B1Trace F

private theorem invNtt_layer1_b0
    (s : State) (m0 : Memory) (F : Nat) (f : Nat → BitVec 32)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true) (hF_w : m0.accessible F 1024 true = true)
    (hro0 : RodataLoaded m0) (hF_ro : F + 1024 ≤ roBase ∨ roBase + roLen ≤ F)
    (hrip : s.rip = BitVec.ofNat 64 (baseInvNtt + 2435))
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hfom : FrameOnlyMod m0 s.mem F)
    (hArr : ∀ c < 16, c ≠ 4 → c ≠ 5 → c ≠ 12 → c ≠ 13 → MemChunk32 s.mem F c (fun j => invL2 f (16 * c + j)))
    (hz2 : Zmm32 s 2 (fun j => invL2 f (16 * 4 + j)))
    (hz3 : Zmm32 s 3 (fun j => invL2 f (16 * 5 + j)))
    (hz4 : Zmm32 s 4 (fun j => invL2 f (16 * 12 + j)))
    (hz5 : Zmm32 s 5 (fun j => invL2 f (16 * 13 + j)))
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    ∃ s', ExecTo 56 s s' (invNttLayer1B0Trace F) ∧
      s'.rip = BitVec.ofNat 64 (baseInvNtt + 2817) ∧ s'.regs = s.regs ∧
      FrameOnlyMod m0 s'.mem F ∧
      (∀ c < 16, c ≠ 12 → c ≠ 13 → MemChunk32 s'.mem F c (fun j => (if c < 8 then invL1 f else invL2 f) (16 * c + j))) ∧
      Zmm32 s' 4 (fun j => invL2 f (16 * 12 + j)) ∧
      Zmm32 s' 5 (fun j => invL2 f (16 * 13 + j)) ∧
      ZmmHi32Mask s' 0 ∧ Zmm32 s' 1 (fun _ => negQ32) := by
  -- Pair (0, 4) (344..358): load c=0 into z6, use z2=c4
  obtain ⟨s1, ht344, hrip1, hm1, hr1, hC0_1, hz1_ne⟩ := exec_frame_load (by decide) (by decide) hrip (fetch_windowInvNtt 2435) decodeInvNtt_344 (c := 0) (by decide) hF_hi hF_al hF_r hr4 hfom (hArr 0 (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s13, ht345_356, hrip13, hm13, hr13, hSum0, hDiff0, hZ3, hZB3, hz13_ne⟩ :=
    exec_inv_bfly_bc_split (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip1)
      (fetch_windowInvNtt 2442) decodeInvNtt_345 (fetch_windowInvNtt 2448) decodeInvNtt_346
      (fetch_windowInvNtt 2458) decodeInvNtt_347 (fetch_windowInvNtt 2464) decodeInvNtt_348
      (fetch_windowInvNtt 2470) decodeInvNtt_349 (fetch_windowInvNtt 2477) decodeInvNtt_350
      (fetch_windowInvNtt 2483) decodeInvNtt_351 (fetch_windowInvNtt 2490) decodeInvNtt_352
      (fetch_windowInvNtt 2497) decodeInvNtt_353 (fetch_windowInvNtt 2507) decodeInvNtt_354
      (fetch_windowInvNtt 2513) decodeInvNtt_355 (fetch_windowInvNtt 2519) decodeInvNtt_356
      (offZB := 840) (offZ := 20) (by decide) (by decide) (by decide) (by decide) ro_nzb3 ro_nz3
      (by rw [hm1]; exact hfom.rodata hro0 hF_ro) (by decide)
      hC0_1 (hz2.of_zmm_eq (hz1_ne 2 (by decide)))
      (by show s1.zmm 0 = _; rw [hz1_ne 0 (by decide)]; exact hz0)
      (hz1.of_zmm_eq (hz1_ne 1 (by decide)))
  obtain ⟨s14, ht357, hrip14, hr14, hfom14, hM0_14, hP14, hz14⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip13) (fetch_windowInvNtt 2525) decodeInvNtt_357 (c := 0) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr13, hr1, hr4]) (by rw [hm13, hm1]; exact hfom)
    (hSum0.congr (fun j hj => invL1_chunk_lo f (b := 0) (r := 0) (by decide) hj))
  obtain ⟨s15, ht358, hrip15, hr15, hfom15, hM4_15, hP15, hz15⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip14) (fetch_windowInvNtt 2532) decodeInvNtt_358 (c := 4) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr14, hr13, hr1, hr4]) hfom14
    ((hDiff0.of_zmm_eq (hz14 2)).congr (fun j hj => invL1_chunk_hi f (b := 0) (r := 0) (by decide) hj))
  have hs15_regs : s15.regs = s.regs := by rw [hr15, hr14, hr13, hr1]
  have hs15_keep : ∀ m, m = 0 ∨ m = 1 ∨ m = 3 ∨ m = 4 ∨ m = 5 → s15.zmm m = s.zmm m := fun m hm => by
    rw [hz15, hz14, hz13_ne m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hz1_ne m (by omega)]
  have hM15_u : ∀ c < 16, c ≠ 0 → c ≠ 4 → c ≠ 5 → c ≠ 12 → c ≠ 13 → MemChunk32 s15.mem F c (fun j => invL2 f (16 * c + j)) :=
    fun c hc h0 h4 h5 h12 h13 => hP15 c h4 _ (hP14 c h0 _ (by rw [hm13, hm1]; exact hArr c hc h4 h5 h12 h13))
  -- Pair (1, 5) (359..371): load c=1 into z2, use z3=c5
  obtain ⟨s16, ht359, hrip16, hm16, hr16, hC1_16, hz16_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip15) (fetch_windowInvNtt 2540) decodeInvNtt_359 (c := 1) (by decide) hF_hi hF_al hF_r (by rw [hs15_regs, hr4]) hfom15 (hM15_u 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s26, ht360_369, hrip26, hm26, hr26, hSum1, hDiff1, hz26_ne⟩ :=
    exec_inv_bfly_rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip16)
      (fetch_windowInvNtt 2548) decodeInvNtt_360 (fetch_windowInvNtt 2554) decodeInvNtt_361
      (fetch_windowInvNtt 2560) decodeInvNtt_362 (fetch_windowInvNtt 2566) decodeInvNtt_363
      (fetch_windowInvNtt 2573) decodeInvNtt_364 (fetch_windowInvNtt 2579) decodeInvNtt_365
      (fetch_windowInvNtt 2586) decodeInvNtt_366 (fetch_windowInvNtt 2593) decodeInvNtt_367
      (fetch_windowInvNtt 2599) decodeInvNtt_368 (fetch_windowInvNtt 2605) decodeInvNtt_369
      (by decide) hC1_16 (hz3.of_zmm_eq (by rw [hz16_ne 3 (by decide), hs15_keep 3 (by omega)]))
      (hZ3.of_zmm_eq (by rw [hz16_ne 9 (by decide), hz15, hz14]))
      (hZB3.of_zmm_eq (by rw [hz16_ne 8 (by decide), hz15, hz14]))
      (by show s16.zmm 0 = _; rw [hz16_ne 0 (by decide), hs15_keep 0 (by omega)]; exact hz0)
      (hz1.of_zmm_eq (by rw [hz16_ne 1 (by decide), hs15_keep 1 (by omega)]))
  obtain ⟨s27, ht370, hrip27, hr27, hfom27, hM1_27, hP27, hz27⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip26) (fetch_windowInvNtt 2611) decodeInvNtt_370 (c := 1) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr26, hr16, hs15_regs, hr4]) (by rw [hm26, hm16]; exact hfom15)
    (hSum1.congr (fun j hj => invL1_chunk_lo f (b := 0) (r := 1) (by decide) hj))
  obtain ⟨s28, ht371, hrip28, hr28, hfom28, hM5_28, hP28, hz28⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip27) (fetch_windowInvNtt 2619) decodeInvNtt_371 (c := 5) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr27, hr26, hr16, hs15_regs, hr4]) hfom27
    ((hDiff1.of_zmm_eq (hz27 2)).congr (fun j hj => invL1_chunk_hi f (b := 0) (r := 1) (by decide) hj))
  have hs28_regs : s28.regs = s.regs := by rw [hr28, hr27, hr26, hr16, hs15_regs]
  have hs28_k : ∀ m, m = 0 ∨ m = 1 ∨ m = 4 ∨ m = 5 ∨ m = 8 ∨ m = 9 → s28.zmm m = s15.zmm m := fun m hm => by
    rw [hz28, hz27, hz26_ne m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hz16_ne m (by omega)]
  have hM28_u : ∀ c < 16, c ≠ 0 → c ≠ 1 → c ≠ 4 → c ≠ 5 → c ≠ 12 → c ≠ 13 → MemChunk32 s28.mem F c (fun j => invL2 f (16 * c + j)) :=
    fun c hc h0 h1 h4 h5 h12 h13 => hP28 c h5 _ (hP27 c h1 _ (by rw [hm26, hm16]; exact hM15_u c hc h0 h4 h5 h12 h13))
  -- Pair (2, 6) (372..385)
  obtain ⟨s29, ht372, hrip29, hm29, hr29, hC2_29, hz29_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip28) (fetch_windowInvNtt 2627) decodeInvNtt_372 (c := 2) (by decide) hF_hi hF_al hF_r (by rw [hs28_regs, hr4]) hfom28 (hM28_u 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s30, ht373, hrip30, hm30, hr30, hC6_30, hz30_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip29) (fetch_windowInvNtt 2635) decodeInvNtt_373 (c := 6) (by decide) hF_hi hF_al hF_r (by rw [hr29, hs28_regs, hr4]) (by rw [hm29]; exact hfom28) (by rw [hm29]; exact hM28_u 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s40, ht374_383, hrip40, hm40, hr40, hSum2, hDiff2, hz40_ne⟩ :=
    exec_inv_bfly_rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip30)
      (fetch_windowInvNtt 2643) decodeInvNtt_374 (fetch_windowInvNtt 2649) decodeInvNtt_375
      (fetch_windowInvNtt 2655) decodeInvNtt_376 (fetch_windowInvNtt 2661) decodeInvNtt_377
      (fetch_windowInvNtt 2668) decodeInvNtt_378 (fetch_windowInvNtt 2674) decodeInvNtt_379
      (fetch_windowInvNtt 2681) decodeInvNtt_380 (fetch_windowInvNtt 2688) decodeInvNtt_381
      (fetch_windowInvNtt 2694) decodeInvNtt_382 (fetch_windowInvNtt 2700) decodeInvNtt_383
      (by decide) (hC2_29.of_zmm_eq (hz30_ne 2 (by decide))) hC6_30
      (hZ3.of_zmm_eq (by rw [hz30_ne 9 (by decide), hz29_ne 9 (by decide), hs28_k 9 (by omega), hz15, hz14]))
      (hZB3.of_zmm_eq (by rw [hz30_ne 8 (by decide), hz29_ne 8 (by decide), hs28_k 8 (by omega), hz15, hz14]))
      (by show s30.zmm 0 = _; rw [hz30_ne 0 (by decide), hz29_ne 0 (by decide), hs28_k 0 (by omega), hs15_keep 0 (by omega)]; exact hz0)
      (hz1.of_zmm_eq (by rw [hz30_ne 1 (by decide), hz29_ne 1 (by decide), hs28_k 1 (by omega), hs15_keep 1 (by omega)]))
  obtain ⟨s41, ht384, hrip41, hr41, hfom41, hM2_41, hP41, hz41⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip40) (fetch_windowInvNtt 2706) decodeInvNtt_384 (c := 2) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr40, hr30, hr29, hs28_regs, hr4]) (by rw [hm40, hm30, hm29]; exact hfom28)
    (hSum2.congr (fun j hj => invL1_chunk_lo f (b := 0) (r := 2) (by decide) hj))
  obtain ⟨s42, ht385, hrip42, hr42, hfom42, hM6_42, hP42, hz42⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip41) (fetch_windowInvNtt 2714) decodeInvNtt_385 (c := 6) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr41, hr40, hr30, hr29, hs28_regs, hr4]) hfom41
    ((hDiff2.of_zmm_eq (hz41 2)).congr (fun j hj => invL1_chunk_hi f (b := 0) (r := 2) (by decide) hj))
  have hs42_regs : s42.regs = s.regs := by rw [hr42, hr41, hr40, hr30, hr29, hs28_regs]
  have hs42_k : ∀ m, m = 0 ∨ m = 1 ∨ m = 4 ∨ m = 5 ∨ m = 8 ∨ m = 9 → s42.zmm m = s15.zmm m := fun m hm => by
    rw [hz42, hz41, hz40_ne m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hz30_ne m (by omega), hz29_ne m (by omega), hs28_k m hm]
  have hM42_u : ∀ c < 16, c ≠ 0 → c ≠ 1 → c ≠ 2 → c ≠ 4 → c ≠ 5 → c ≠ 6 → c ≠ 12 → c ≠ 13 → MemChunk32 s42.mem F c (fun j => invL2 f (16 * c + j)) :=
    fun c hc h0 h1 h2 h4 h5 h6 h12 h13 => hP42 c h6 _ (hP41 c h2 _ (by rw [hm40, hm30, hm29]; exact hM28_u c hc h0 h1 h4 h5 h12 h13))
  -- Pair (3, 7) (386..399)
  obtain ⟨s43, ht386, hrip43, hm43, hr43, hC3_43, hz43_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip42) (fetch_windowInvNtt 2722) decodeInvNtt_386 (c := 3) (by decide) hF_hi hF_al hF_r (by rw [hs42_regs, hr4]) hfom42 (hM42_u 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s44, ht387, hrip44, hm44, hr44, hC7_44, hz44_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip43) (fetch_windowInvNtt 2730) decodeInvNtt_387 (c := 7) (by decide) hF_hi hF_al hF_r (by rw [hr43, hs42_regs, hr4]) (by rw [hm43]; exact hfom42) (by rw [hm43]; exact hM42_u 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s54, ht388_397, hrip54, hm54, hr54, hSum3, hDiff3, hz54_ne⟩ :=
    exec_inv_bfly_rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip44)
      (fetch_windowInvNtt 2738) decodeInvNtt_388 (fetch_windowInvNtt 2744) decodeInvNtt_389
      (fetch_windowInvNtt 2750) decodeInvNtt_390 (fetch_windowInvNtt 2756) decodeInvNtt_391
      (fetch_windowInvNtt 2763) decodeInvNtt_392 (fetch_windowInvNtt 2769) decodeInvNtt_393
      (fetch_windowInvNtt 2776) decodeInvNtt_394 (fetch_windowInvNtt 2783) decodeInvNtt_395
      (fetch_windowInvNtt 2789) decodeInvNtt_396 (fetch_windowInvNtt 2795) decodeInvNtt_397
      (by decide) (hC3_43.of_zmm_eq (hz44_ne 2 (by decide))) hC7_44
      (hZ3.of_zmm_eq (by rw [hz44_ne 9 (by decide), hz43_ne 9 (by decide), hs42_k 9 (by omega), hz15, hz14]))
      (hZB3.of_zmm_eq (by rw [hz44_ne 8 (by decide), hz43_ne 8 (by decide), hs42_k 8 (by omega), hz15, hz14]))
      (by show s44.zmm 0 = _; rw [hz44_ne 0 (by decide), hz43_ne 0 (by decide), hs42_k 0 (by omega), hs15_keep 0 (by omega)]; exact hz0)
      (hz1.of_zmm_eq (by rw [hz44_ne 1 (by decide), hz43_ne 1 (by decide), hs42_k 1 (by omega), hs15_keep 1 (by omega)]))
  obtain ⟨s55, ht398, hrip55, hr55, hfom55, hM3_55, hP55, hz55⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip54) (fetch_windowInvNtt 2801) decodeInvNtt_398 (c := 3) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr54, hr44, hr43, hs42_regs, hr4]) (by rw [hm54, hm44, hm43]; exact hfom42)
    (hSum3.congr (fun j hj => invL1_chunk_lo f (b := 0) (r := 3) (by decide) hj))
  obtain ⟨s56, ht399, hrip56, hr56, hfom56, hM7_56, hP56, hz56⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip55) (fetch_windowInvNtt 2809) decodeInvNtt_399 (c := 7) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr55, hr54, hr44, hr43, hs42_regs, hr4]) hfom55
    ((hDiff3.of_zmm_eq (hz55 2)).congr (fun j hj => invL1_chunk_hi f (b := 0) (r := 3) (by decide) hj))
  have hs56_k : ∀ m, m = 0 ∨ m = 1 ∨ m = 4 ∨ m = 5 → s56.zmm m = s.zmm m := fun m hm => by
    rw [hz56, hz55, hz54_ne m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hz44_ne m (by omega), hz43_ne m (by omega), hs42_k m (by omega), hs15_keep m (by omega)]
  refine ⟨s56, ?_, rip_norm hrip56, by rw [hr56, hr55, hr54, hr44, hr43, hs42_regs], hfom56, ?_,
    hz4.of_zmm_eq (hs56_k 4 (by omega)), hz5.of_zmm_eq (hs56_k 5 (by omega)),
    by show s56.zmm 0 = _; rw [hs56_k 0 (by omega)]; exact hz0,
    hz1.of_zmm_eq (hs56_k 1 (by omega))⟩
  · have hA := ht344.trans ht345_356 |>.trans ht357 |>.trans ht358 |>.trans ht359 |>.trans ht360_369 |>.trans ht370 |>.trans ht371
    have hB := ht372.trans ht373 |>.trans ht374_383 |>.trans ht384 |>.trans ht385 |>.trans ht386 |>.trans ht387 |>.trans ht388_397 |>.trans ht398 |>.trans ht399
    have hAll := hA.trans hB
    simpa only [invNttLayer1B0Trace, List.cons_append, List.nil_append] using hAll
  · intro c hc h12 h13
    by_cases hlt : c < 8
    · simp only [hlt, ↓reduceIte]
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hP56 0 (by decide) _ (hP55 0 (by decide) _ (by rw [hm54, hm44, hm43]; exact hP42 0 (by decide) _ (hP41 0 (by decide) _ (by rw [hm40, hm30, hm29]; exact hP28 0 (by decide) _ (hP27 0 (by decide) _ (by rw [hm26, hm16]; exact hP15 0 (by decide) _ hM0_14))))))
      · exact hP56 1 (by decide) _ (hP55 1 (by decide) _ (by rw [hm54, hm44, hm43]; exact hP42 1 (by decide) _ (hP41 1 (by decide) _ (by rw [hm40, hm30, hm29]; exact hP28 1 (by decide) _ hM1_27))))
      · exact hP56 2 (by decide) _ (hP55 2 (by decide) _ (by rw [hm54, hm44, hm43]; exact hP42 2 (by decide) _ hM2_41))
      · exact hP56 3 (by decide) _ hM3_55
      · exact hP56 4 (by decide) _ (hP55 4 (by decide) _ (by rw [hm54, hm44, hm43]; exact hP42 4 (by decide) _ (hP41 4 (by decide) _ (by rw [hm40, hm30, hm29]; exact hP28 4 (by decide) _ (hP27 4 (by decide) _ (by rw [hm26, hm16]; exact hM4_15))))))
      · exact hP56 5 (by decide) _ (hP55 5 (by decide) _ (by rw [hm54, hm44, hm43]; exact hP42 5 (by decide) _ (hP41 5 (by decide) _ (by rw [hm40, hm30, hm29]; exact hM5_28))))
      · exact hP56 6 (by decide) _ (hP55 6 (by decide) _ (by rw [hm54, hm44, hm43]; exact hM6_42))
      · exact hM7_56
    · simp only [hlt, ↓reduceIte]
      exact hP56 c (by omega) _ (hP55 c (by omega) _ (by rw [hm54, hm44, hm43]; exact hM42_u c hc (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h12 h13))

private theorem invNtt_layer1_b1
    (s : State) (m0 : Memory) (F : Nat) (f : Nat → BitVec 32)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true) (hF_w : m0.accessible F 1024 true = true)
    (hro0 : RodataLoaded m0) (hF_ro : F + 1024 ≤ roBase ∨ roBase + roLen ≤ F)
    (hrip : s.rip = BitVec.ofNat 64 (baseInvNtt + 2817))
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hfom : FrameOnlyMod m0 s.mem F)
    (hArr : ∀ c < 16, c ≠ 12 → c ≠ 13 → MemChunk32 s.mem F c (fun j => (if c < 8 then invL1 f else invL2 f) (16 * c + j)))
    (hz4 : Zmm32 s 4 (fun j => invL2 f (16 * 12 + j)))
    (hz5 : Zmm32 s 5 (fun j => invL2 f (16 * 13 + j)))
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    ∃ s', ExecTo 56 s s' (invNttLayer1B1Trace F) ∧
      s'.rip = BitVec.ofNat 64 (baseInvNtt + 3201) ∧ s'.regs = s.regs ∧
      FrameOnlyMod m0 s'.mem F ∧
      MemArray32 s'.mem F (invL1 f) ∧
      ZmmHi32Mask s' 0 ∧ Zmm32 s' 1 (fun _ => negQ32) := by
  have hArrHi : ∀ c, 8 ≤ c → c < 16 → c ≠ 12 → c ≠ 13 → MemChunk32 s.mem F c (fun j => invL2 f (16 * c + j)) :=
    fun c hge hlt h12 h13 => by have h := hArr c hlt h12 h13; simp only [show ¬(c < 8) by omega, ↓reduceIte] at h; exact h
  -- Pair (8, 12) (400..414): load c=8 into z2, use z4=c12
  obtain ⟨s1, ht400, hrip1, hm1, hr1, hC8_1, hz1_ne⟩ := exec_frame_load (by decide) (by decide) hrip (fetch_windowInvNtt 2817) decodeInvNtt_400 (c := 8) (by decide) hF_hi hF_al hF_r hr4 hfom (hArrHi 8 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s13, ht401_412, hrip13, hm13, hr13, hSum0, hDiff0, hZ2, hZB2, hz13_ne⟩ :=
    exec_inv_bfly_bc_after (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip1)
      (fetch_windowInvNtt 2825) decodeInvNtt_401 (fetch_windowInvNtt 2831) decodeInvNtt_402
      (fetch_windowInvNtt 2837) decodeInvNtt_403 (fetch_windowInvNtt 2847) decodeInvNtt_404
      (fetch_windowInvNtt 2853) decodeInvNtt_405 (fetch_windowInvNtt 2860) decodeInvNtt_406
      (fetch_windowInvNtt 2866) decodeInvNtt_407 (fetch_windowInvNtt 2873) decodeInvNtt_408
      (fetch_windowInvNtt 2880) decodeInvNtt_409 (fetch_windowInvNtt 2890) decodeInvNtt_410
      (fetch_windowInvNtt 2896) decodeInvNtt_411 (fetch_windowInvNtt 2902) decodeInvNtt_412
      (offZB := 912) (offZ := 64) (by decide) (by decide) (by decide) (by decide) ro_nzb2 ro_nz2
      (by rw [hm1]; exact hfom.rodata hro0 hF_ro) (by decide)
      hC8_1 (hz4.of_zmm_eq (hz1_ne 4 (by decide)))
      (by show s1.zmm 0 = _; rw [hz1_ne 0 (by decide)]; exact hz0)
      (hz1.of_zmm_eq (hz1_ne 1 (by decide)))
  obtain ⟨s14, ht413, hrip14, hr14, hfom14, hM8_14, hP14, hz14⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip13) (fetch_windowInvNtt 2908) decodeInvNtt_413 (c := 8) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr13, hr1, hr4]) (by rw [hm13, hm1]; exact hfom)
    (hSum0.congr (fun j hj => invL1_chunk_lo f (b := 1) (r := 0) (by decide) hj))
  obtain ⟨s15, ht414, hrip15, hr15, hfom15, hM12_15, hP15, hz15⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip14) (fetch_windowInvNtt 2916) decodeInvNtt_414 (c := 12) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr14, hr13, hr1, hr4]) hfom14
    ((hDiff0.of_zmm_eq (hz14 2)).congr (fun j hj => invL1_chunk_hi f (b := 1) (r := 0) (by decide) hj))
  have hs15_regs : s15.regs = s.regs := by rw [hr15, hr14, hr13, hr1]
  have hs15_keep : ∀ m, m = 0 ∨ m = 1 ∨ m = 5 → s15.zmm m = s.zmm m := fun m hm => by
    rw [hz15, hz14, hz13_ne m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hz1_ne m (by omega)]
  have hM15_hi : ∀ c, 8 ≤ c → c < 16 → c ≠ 8 → c ≠ 12 → c ≠ 13 → MemChunk32 s15.mem F c (fun j => invL2 f (16 * c + j)) :=
    fun c hge hlt h8 h12 h13 => hP15 c h12 _ (hP14 c h8 _ (by rw [hm13, hm1]; exact hArrHi c hge hlt h12 h13))
  -- Pair (9, 13) (415..427): load c=9 into z2, use z5=c13
  obtain ⟨s16, ht415, hrip16, hm16, hr16, hC9_16, hz16_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip15) (fetch_windowInvNtt 2924) decodeInvNtt_415 (c := 9) (by decide) hF_hi hF_al hF_r (by rw [hs15_regs, hr4]) hfom15 (hM15_hi 9 (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s26, ht416_425, hrip26, hm26, hr26, hSum1, hDiff1, hz26_ne⟩ :=
    exec_inv_bfly_rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip16)
      (fetch_windowInvNtt 2932) decodeInvNtt_416 (fetch_windowInvNtt 2938) decodeInvNtt_417
      (fetch_windowInvNtt 2944) decodeInvNtt_418 (fetch_windowInvNtt 2950) decodeInvNtt_419
      (fetch_windowInvNtt 2957) decodeInvNtt_420 (fetch_windowInvNtt 2963) decodeInvNtt_421
      (fetch_windowInvNtt 2970) decodeInvNtt_422 (fetch_windowInvNtt 2977) decodeInvNtt_423
      (fetch_windowInvNtt 2983) decodeInvNtt_424 (fetch_windowInvNtt 2989) decodeInvNtt_425
      (by decide) hC9_16 (hz5.of_zmm_eq (by rw [hz16_ne 5 (by decide), hs15_keep 5 (by omega)]))
      (hZ2.of_zmm_eq (by rw [hz16_ne 7 (by decide), hz15, hz14]))
      (hZB2.of_zmm_eq (by rw [hz16_ne 4 (by decide), hz15, hz14]))
      (by show s16.zmm 0 = _; rw [hz16_ne 0 (by decide), hs15_keep 0 (by omega)]; exact hz0)
      (hz1.of_zmm_eq (by rw [hz16_ne 1 (by decide), hs15_keep 1 (by omega)]))
  obtain ⟨s27, ht426, hrip27, hr27, hfom27, hM9_27, hP27, hz27⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip26) (fetch_windowInvNtt 2995) decodeInvNtt_426 (c := 9) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr26, hr16, hs15_regs, hr4]) (by rw [hm26, hm16]; exact hfom15)
    (hSum1.congr (fun j hj => invL1_chunk_lo f (b := 1) (r := 1) (by decide) hj))
  obtain ⟨s28, ht427, hrip28, hr28, hfom28, hM13_28, hP28, hz28⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip27) (fetch_windowInvNtt 3003) decodeInvNtt_427 (c := 13) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr27, hr26, hr16, hs15_regs, hr4]) hfom27
    ((hDiff1.of_zmm_eq (hz27 2)).congr (fun j hj => invL1_chunk_hi f (b := 1) (r := 1) (by decide) hj))
  have hs28_regs : s28.regs = s.regs := by rw [hr28, hr27, hr26, hr16, hs15_regs]
  have hs28_k : ∀ m, m = 0 ∨ m = 1 ∨ m = 4 ∨ m = 7 → s28.zmm m = s15.zmm m := fun m hm => by
    rw [hz28, hz27, hz26_ne m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hz16_ne m (by omega)]
  have hM28_hi : ∀ c, 10 ≤ c → c < 16 → c ≠ 12 → c ≠ 13 → MemChunk32 s28.mem F c (fun j => invL2 f (16 * c + j)) :=
    fun c hge hlt h12 h13 => hP28 c h13 _ (hP27 c (by omega) _ (by rw [hm26, hm16]; exact hM15_hi c (by omega) hlt (by omega) h12 h13))
  -- Pair (10, 14) (428..441)
  obtain ⟨s29, ht428, hrip29, hm29, hr29, hC10_29, hz29_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip28) (fetch_windowInvNtt 3011) decodeInvNtt_428 (c := 10) (by decide) hF_hi hF_al hF_r (by rw [hs28_regs, hr4]) hfom28 (hM28_hi 10 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s30, ht429, hrip30, hm30, hr30, hC14_30, hz30_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip29) (fetch_windowInvNtt 3019) decodeInvNtt_429 (c := 14) (by decide) hF_hi hF_al hF_r (by rw [hr29, hs28_regs, hr4]) (by rw [hm29]; exact hfom28) (by rw [hm29]; exact hM28_hi 14 (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s40, ht430_439, hrip40, hm40, hr40, hSum2, hDiff2, hz40_ne⟩ :=
    exec_inv_bfly_rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip30)
      (fetch_windowInvNtt 3027) decodeInvNtt_430 (fetch_windowInvNtt 3033) decodeInvNtt_431
      (fetch_windowInvNtt 3039) decodeInvNtt_432 (fetch_windowInvNtt 3045) decodeInvNtt_433
      (fetch_windowInvNtt 3052) decodeInvNtt_434 (fetch_windowInvNtt 3058) decodeInvNtt_435
      (fetch_windowInvNtt 3065) decodeInvNtt_436 (fetch_windowInvNtt 3072) decodeInvNtt_437
      (fetch_windowInvNtt 3078) decodeInvNtt_438 (fetch_windowInvNtt 3084) decodeInvNtt_439
      (by decide) (hC10_29.of_zmm_eq (hz30_ne 2 (by decide))) hC14_30
      (hZ2.of_zmm_eq (by rw [hz30_ne 7 (by decide), hz29_ne 7 (by decide), hs28_k 7 (by omega), hz15, hz14]))
      (hZB2.of_zmm_eq (by rw [hz30_ne 4 (by decide), hz29_ne 4 (by decide), hs28_k 4 (by omega), hz15, hz14]))
      (by show s30.zmm 0 = _; rw [hz30_ne 0 (by decide), hz29_ne 0 (by decide), hs28_k 0 (by omega), hs15_keep 0 (by omega)]; exact hz0)
      (hz1.of_zmm_eq (by rw [hz30_ne 1 (by decide), hz29_ne 1 (by decide), hs28_k 1 (by omega), hs15_keep 1 (by omega)]))
  obtain ⟨s41, ht440, hrip41, hr41, hfom41, hM10_41, hP41, hz41⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip40) (fetch_windowInvNtt 3090) decodeInvNtt_440 (c := 10) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr40, hr30, hr29, hs28_regs, hr4]) (by rw [hm40, hm30, hm29]; exact hfom28)
    (hSum2.congr (fun j hj => invL1_chunk_lo f (b := 1) (r := 2) (by decide) hj))
  obtain ⟨s42, ht441, hrip42, hr42, hfom42, hM14_42, hP42, hz42⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip41) (fetch_windowInvNtt 3098) decodeInvNtt_441 (c := 14) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr41, hr40, hr30, hr29, hs28_regs, hr4]) hfom41
    ((hDiff2.of_zmm_eq (hz41 2)).congr (fun j hj => invL1_chunk_hi f (b := 1) (r := 2) (by decide) hj))
  have hs42_regs : s42.regs = s.regs := by rw [hr42, hr41, hr40, hr30, hr29, hs28_regs]
  have hs42_k : ∀ m, m = 0 ∨ m = 1 ∨ m = 4 ∨ m = 7 → s42.zmm m = s15.zmm m := fun m hm => by
    rw [hz42, hz41, hz40_ne m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hz30_ne m (by omega), hz29_ne m (by omega), hs28_k m hm]
  have hM42_hi : ∀ c, 11 ≤ c → c < 16 → c ≠ 12 → c ≠ 13 → c ≠ 14 → MemChunk32 s42.mem F c (fun j => invL2 f (16 * c + j)) :=
    fun c hge hlt h12 h13 h14 => hP42 c h14 _ (hP41 c (by omega) _ (by rw [hm40, hm30, hm29]; exact hM28_hi c (by omega) hlt h12 h13))
  -- Pair (11, 15) (442..455)
  obtain ⟨s43, ht442, hrip43, hm43, hr43, hC11_43, hz43_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip42) (fetch_windowInvNtt 3106) decodeInvNtt_442 (c := 11) (by decide) hF_hi hF_al hF_r (by rw [hs42_regs, hr4]) hfom42 (hM42_hi 11 (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s44, ht443, hrip44, hm44, hr44, hC15_44, hz44_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip43) (fetch_windowInvNtt 3114) decodeInvNtt_443 (c := 15) (by decide) hF_hi hF_al hF_r (by rw [hr43, hs42_regs, hr4]) (by rw [hm43]; exact hfom42) (by rw [hm43]; exact hM42_hi 15 (by decide) (by decide) (by decide) (by decide) (by decide))
  obtain ⟨s54, ht444_453, hrip54, hm54, hr54, hSum3, hDiff3, hz54_ne⟩ :=
    exec_inv_bfly_rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip44)
      (fetch_windowInvNtt 3122) decodeInvNtt_444 (fetch_windowInvNtt 3128) decodeInvNtt_445
      (fetch_windowInvNtt 3134) decodeInvNtt_446 (fetch_windowInvNtt 3140) decodeInvNtt_447
      (fetch_windowInvNtt 3147) decodeInvNtt_448 (fetch_windowInvNtt 3153) decodeInvNtt_449
      (fetch_windowInvNtt 3160) decodeInvNtt_450 (fetch_windowInvNtt 3167) decodeInvNtt_451
      (fetch_windowInvNtt 3173) decodeInvNtt_452 (fetch_windowInvNtt 3179) decodeInvNtt_453
      (by decide) (hC11_43.of_zmm_eq (hz44_ne 2 (by decide))) hC15_44
      (hZ2.of_zmm_eq (by rw [hz44_ne 7 (by decide), hz43_ne 7 (by decide), hs42_k 7 (by omega), hz15, hz14]))
      (hZB2.of_zmm_eq (by rw [hz44_ne 4 (by decide), hz43_ne 4 (by decide), hs42_k 4 (by omega), hz15, hz14]))
      (by show s44.zmm 0 = _; rw [hz44_ne 0 (by decide), hz43_ne 0 (by decide), hs42_k 0 (by omega), hs15_keep 0 (by omega)]; exact hz0)
      (hz1.of_zmm_eq (by rw [hz44_ne 1 (by decide), hz43_ne 1 (by decide), hs42_k 1 (by omega), hs15_keep 1 (by omega)]))
  obtain ⟨s55, ht454, hrip55, hr55, hfom55, hM11_55, hP55, hz55⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip54) (fetch_windowInvNtt 3185) decodeInvNtt_454 (c := 11) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr54, hr44, hr43, hs42_regs, hr4]) (by rw [hm54, hm44, hm43]; exact hfom42)
    (hSum3.congr (fun j hj => invL1_chunk_lo f (b := 1) (r := 3) (by decide) hj))
  obtain ⟨s56, ht455, hrip56, hr56, hfom56, hM15_56, hP56, hz56⟩ := exec_frame_store (by decide) (by decide)
    (rip_norm hrip55) (fetch_windowInvNtt 3193) decodeInvNtt_455 (c := 15) (by decide) hF_hi hF_al hF_r hF_w
    (by rw [hr55, hr54, hr44, hr43, hs42_regs, hr4]) hfom55
    ((hDiff3.of_zmm_eq (hz55 2)).congr (fun j hj => invL1_chunk_hi f (b := 1) (r := 3) (by decide) hj))
  have hs56_k : ∀ m, m = 0 ∨ m = 1 → s56.zmm m = s.zmm m := fun m hm => by
    rw [hz56, hz55, hz54_ne m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hz44_ne m (by omega), hz43_ne m (by omega), hs42_k m (by omega), hs15_keep m (by omega)]
  refine ⟨s56, ?_, rip_norm hrip56, by rw [hr56, hr55, hr54, hr44, hr43, hs42_regs], hfom56, ?_,
    by show s56.zmm 0 = _; rw [hs56_k 0 (by omega)]; exact hz0,
    hz1.of_zmm_eq (hs56_k 1 (by omega))⟩
  · have hA := ht400.trans ht401_412 |>.trans ht413 |>.trans ht414 |>.trans ht415 |>.trans ht416_425 |>.trans ht426 |>.trans ht427
    have hB := ht428.trans ht429 |>.trans ht430_439 |>.trans ht440 |>.trans ht441 |>.trans ht442 |>.trans ht443 |>.trans ht444_453 |>.trans ht454 |>.trans ht455
    have hAll := hA.trans hB
    simpa only [invNttLayer1B1Trace, List.cons_append, List.nil_append] using hAll
  · intro c hc
    by_cases hlt : c < 8
    · have h0 := hArr c hc (by omega) (by omega); simp only [hlt, ↓reduceIte] at h0
      exact hP56 c (by omega) _ (hP55 c (by omega) _ (by rw [hm54, hm44, hm43]; exact hP42 c (by omega) _ (hP41 c (by omega) _ (by rw [hm40, hm30, hm29]; exact hP28 c (by omega) _ (hP27 c (by omega) _ (by rw [hm26, hm16]; exact hP15 c (by omega) _ (hP14 c (by omega) _ (by rw [hm13, hm1]; exact h0))))))))
    · rcases (show c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hP56 8 (by decide) _ (hP55 8 (by decide) _ (by rw [hm54, hm44, hm43]; exact hP42 8 (by decide) _ (hP41 8 (by decide) _ (by rw [hm40, hm30, hm29]; exact hP28 8 (by decide) _ (hP27 8 (by decide) _ (by rw [hm26, hm16]; exact hP15 8 (by decide) _ hM8_14))))))
      · exact hP56 9 (by decide) _ (hP55 9 (by decide) _ (by rw [hm54, hm44, hm43]; exact hP42 9 (by decide) _ (hP41 9 (by decide) _ (by rw [hm40, hm30, hm29]; exact hP28 9 (by decide) _ hM9_27))))
      · exact hP56 10 (by decide) _ (hP55 10 (by decide) _ (by rw [hm54, hm44, hm43]; exact hP42 10 (by decide) _ hM10_41))
      · exact hP56 11 (by decide) _ hM11_55
      · exact hP56 12 (by decide) _ (hP55 12 (by decide) _ (by rw [hm54, hm44, hm43]; exact hP42 12 (by decide) _ (hP41 12 (by decide) _ (by rw [hm40, hm30, hm29]; exact hP28 12 (by decide) _ (hP27 12 (by decide) _ (by rw [hm26, hm16]; exact hM12_15))))))
      · exact hP56 13 (by decide) _ (hP55 13 (by decide) _ (by rw [hm54, hm44, hm43]; exact hP42 13 (by decide) _ (hP41 13 (by decide) _ (by rw [hm40, hm30, hm29]; exact hM13_28))))
      · exact hP56 14 (by decide) _ (hP55 14 (by decide) _ (by rw [hm54, hm44, hm43]; exact hM14_42))
      · exact hM15_56

private theorem invNtt_layer1
    (s : State) (m0 : Memory) (F : Nat) (f : Nat → BitVec 32)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true) (hF_w : m0.accessible F 1024 true = true)
    (hro0 : RodataLoaded m0) (hF_ro : F + 1024 ≤ roBase ∨ roBase + roLen ≤ F)
    (hrip : s.rip = BitVec.ofNat 64 (baseInvNtt + 2435))
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hfom : FrameOnlyMod m0 s.mem F)
    (hArr : ∀ c < 16, c ≠ 4 → c ≠ 5 → c ≠ 12 → c ≠ 13 → MemChunk32 s.mem F c (fun j => invL2 f (16 * c + j)))
    (hz2 : Zmm32 s 2 (fun j => invL2 f (16 * 4 + j)))
    (hz3 : Zmm32 s 3 (fun j => invL2 f (16 * 5 + j)))
    (hz4 : Zmm32 s 4 (fun j => invL2 f (16 * 12 + j)))
    (hz5 : Zmm32 s 5 (fun j => invL2 f (16 * 13 + j)))
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    ∃ s', ExecTo 112 s s' (invNttLayer1Trace F) ∧
      s'.rip = BitVec.ofNat 64 (baseInvNtt + 3201) ∧ s'.regs = s.regs ∧
      FrameOnlyMod m0 s'.mem F ∧
      MemArray32 s'.mem F (invL1 f) ∧
      ZmmHi32Mask s' 0 ∧ Zmm32 s' 1 (fun _ => negQ32) := by
  obtain ⟨sM, ht0, hripM, hrM, hfomM, hArrM, hzM4, hzM5, hzM0, hzM1⟩ :=
    invNtt_layer1_b0 s m0 F f hF_hi hF_al hF_r hF_w hro0 hF_ro hrip hr4 hfom hArr hz2 hz3 hz4 hz5 hz0 hz1
  obtain ⟨s', ht1, hrip', hr', hfom', hArr', hz'0, hz'1⟩ :=
    invNtt_layer1_b1 sM m0 F f hF_hi hF_al hF_r hF_w hro0 hF_ro hripM (by rw [hrM, hr4]) hfomM hArrM hzM4 hzM5 hzM0 hzM1
  exact ⟨s', ht0.trans ht1, hrip', hr'.trans hrM, hfom', hArr', hz'0, hz'1⟩

/-! ## Section 6: Layer 0 setup (8 steps: 456..463) and Loop 2 (264 steps: 8 × 33, 464..496) -/

def invNttLayer0SetupTrace : List StepObs := [
  { rip := baseInvNtt + 3201, mem := [.read (roBase + 824) 8] },
  { rip := baseInvNtt + 3211, mem := [.read (roBase + 32) 4] },
  { rip := baseInvNtt + 3221, mem := [.read (roBase + 832) 8] },
  { rip := baseInvNtt + 3231, mem := [.read (roBase + 68) 4] },
  { rip := baseInvNtt + 3241, mem := [] },
  { rip := baseInvNtt + 3246, mem := [] },
  { rip := baseInvNtt + 3250, mem := [.read (roBase + 80) 4] },
  { rip := baseInvNtt + 3260, mem := [] }
]

private theorem invNtt_layer0_setup
    (s : State) (m0 : Memory) (F : Nat)
    (hro0 : RodataLoaded m0) (hF_ro : F + 1024 ≤ roBase ∨ roBase + roLen ≤ F)
    (hrip : s.rip = BitVec.ofNat 64 (baseInvNtt + 3201))
    (hfom : FrameOnlyMod m0 s.mem F)
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32)) :
    ∃ s', ExecTo 8 s s' invNttLayer0SetupTrace ∧
      s'.rip = BitVec.ofNat 64 (baseInvNtt + 3264) ∧ s'.mem = s.mem ∧
      s'.regs 0 = BitVec.ofNat 64 512 ∧
      (∀ r, r ≠ 0 → s'.regs r = s.regs r) ∧
      ZmmHi32Mask s' 0 ∧
      Zmm32 s' 1 (fun _ => negQ32) ∧
      ZmmEven32 s' 2 (fun _ => mlDsaScalingLastBar) ∧
      Zmm32 s' 3 (fun _ => mlDsaScalingLast) ∧
      ZmmEven32 s' 4 (fun _ => mlDsaScalingScaleBar) ∧
      Zmm32 s' 5 (fun _ => mlDsaScalingScale) ∧
      s'.zmm 6 = 0 ∧
      Zmm32 s' 7 (fun _ => posQ32) := by
  have hro : RodataLoaded s.mem := hfom.rodata hro0 hF_ro
  obtain ⟨s1, ht0, hrip1, hm1, hr1, _, hz1_2, hz1_ne⟩ := exec_evex_bcast_mem (by decide) (by decide) hrip
    (fetch_windowInvNtt 3201) decodeInvNtt_456
    (eaNat_rip s _ 18446744073709533309 (roBase + 824) (by decide)) (by decide) (hro.accessible (by decide))
  obtain ⟨s2, ht1, hrip2, hm2, hr2, _, hz2_3, hz2_ne⟩ := exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip1)
    (fetch_windowInvNtt 3211) decodeInvNtt_457
    (eaNat_rip s1 _ 18446744073709532507 (roBase + 32) (by decide)) (by decide) (by rw [hm1]; exact hro.accessible (by decide))
  obtain ⟨s3, ht2, hrip3, hm3, hr3, _, hz3_4, hz3_ne⟩ := exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip2)
    (fetch_windowInvNtt 3221) decodeInvNtt_458
    (eaNat_rip s2 _ 18446744073709533297 (roBase + 832) (by decide)) (by decide) (by rw [hm2, hm1]; exact hro.accessible (by decide))
  obtain ⟨s4, ht3, hrip4, hm4, hr4, _, hz4_5, hz4_ne⟩ := exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip3)
    (fetch_windowInvNtt 3231) decodeInvNtt_459
    (eaNat_rip s3 _ 18446744073709532523 (roBase + 68) (by decide)) (by decide) (by rw [hm3, hm2, hm1]; exact hro.accessible (by decide))
  obtain ⟨s5, ht4, hrip5, hm5, _, hr5_0, hr5_ne, hz5⟩ := exec_mov32_imm (by decide) (by decide) (rip_norm hrip4)
    (fetch_windowInvNtt 3241) decodeInvNtt_460
  obtain ⟨s6, ht5, hrip6, hm6, hr6, _, hz6_6, hz6_ne⟩ := exec_vpxor_zero (by decide) (by decide) (rip_norm hrip5)
    (fetch_windowInvNtt 3246) decodeInvNtt_461
  obtain ⟨s7, ht6, hrip7, hm7, hr7, _, hz7_7, hz7_ne⟩ := exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip6)
    (fetch_windowInvNtt 3250) decodeInvNtt_462
    (eaNat_rip s6 _ 18446744073709532516 (roBase + 80) (by decide)) (by decide)
    (by rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hro.accessible (by decide))
  obtain ⟨s8, ht7, hrip8, hm8, hr8, _, hz8⟩ := exec_nop (by decide) (by decide) (rip_norm hrip7)
    (fetch_windowInvNtt 3260) decodeInvNtt_463
  have hm8_eq : s8.mem = s.mem := by rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  have hr8_0 : s8.regs 0 = BitVec.ofNat 64 512 := by
    rw [hr8, hr7, hr6, hr5_0]; decide
  have hr8_ne : ∀ r, r ≠ 0 → s8.regs r = s.regs r := fun r hr => by
    rw [hr8, hr7, hr6, hr5_ne r hr, hr4, hr3, hr2, hr1]
  refine ⟨s8, ?_, rip_norm hrip8, hm8_eq, hr8_0, hr8_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := ht0.trans ht1 |>.trans ht2 |>.trans ht3 |>.trans ht4 |>.trans ht5 |>.trans ht6 |>.trans ht7
    simpa only [invNttLayer0SetupTrace, List.cons_append, List.nil_append] using h
  · show s8.zmm 0 = _
    rw [hz8, hz7_ne 0 (by decide), hz6_ne 0 (by decide), hz5, hz4_ne 0 (by decide), hz3_ne 0 (by decide), hz2_ne 0 (by decide), hz1_ne 0 (by decide)]
    exact hz0
  · exact hz1.of_zmm_eq (by rw [hz8, hz7_ne 1 (by decide), hz6_ne 1 (by decide), hz5, hz4_ne 1 (by decide), hz3_ne 1 (by decide), hz2_ne 1 (by decide), hz1_ne 1 (by decide)])
  · intro k hk
    rw [hz8, hz7_ne 2 (by decide), hz6_ne 2 (by decide), hz5, hz4_ne 2 (by decide), hz3_ne 2 (by decide), hz2_ne 2 (by decide), hz1_2]
    exact rodata_bcast64_zmmEven32 hro (by decide) ro_scaling_last_b k hk
  · intro j hj
    rw [hz8, hz7_ne 3 (by decide), hz6_ne 3 (by decide), hz5, hz4_ne 3 (by decide), hz3_ne 3 (by decide), hz2_3, hm1]
    exact rodata_bcast32_zmm32 hro (by decide) ro_scaling_last j hj
  · intro k hk
    rw [hz8, hz7_ne 4 (by decide), hz6_ne 4 (by decide), hz5, hz4_ne 4 (by decide), hz3_4, hm2, hm1]
    exact rodata_bcast64_zmmEven32 hro (by decide) ro_scaling_scale_b k hk
  · intro j hj
    rw [hz8, hz7_ne 5 (by decide), hz6_ne 5 (by decide), hz5, hz4_5, hm3, hm2, hm1]
    exact rodata_bcast32_zmm32 hro (by decide) ro_scaling_scale j hj
  · rw [hz8, hz7_ne 6 (by decide), hz6_6]
  · intro j hj
    rw [hz8, hz7_7, hm6, hm5, hm4, hm3, hm2, hm1]
    exact rodata_bcast32_zmm32 hro (by decide) ro_posQ32 j hj

def invNttLoop2IterTrace (F c : Nat) : List StepObs := [
  { rip := baseInvNtt + 3264, mem := [.read (F + 64 * c) 64] },
  { rip := baseInvNtt + 3272, mem := [.read (F + 64 * (c + 8)) 64] },
  { rip := baseInvNtt + 3279, mem := [] }, { rip := baseInvNtt + 3285, mem := [] },
  { rip := baseInvNtt + 3291, mem := [] }, { rip := baseInvNtt + 3297, mem := [] },
  { rip := baseInvNtt + 3304, mem := [] }, { rip := baseInvNtt + 3310, mem := [] },
  { rip := baseInvNtt + 3317, mem := [] }, { rip := baseInvNtt + 3324, mem := [] },
  { rip := baseInvNtt + 3330, mem := [] }, { rip := baseInvNtt + 3336, mem := [] },
  { rip := baseInvNtt + 3342, mem := [] }, { rip := baseInvNtt + 3348, mem := [] },
  { rip := baseInvNtt + 3355, mem := [] }, { rip := baseInvNtt + 3361, mem := [] },
  { rip := baseInvNtt + 3368, mem := [] }, { rip := baseInvNtt + 3375, mem := [] },
  { rip := baseInvNtt + 3381, mem := [] }, { rip := baseInvNtt + 3387, mem := [] },
  { rip := baseInvNtt + 3393, mem := [] }, { rip := baseInvNtt + 3399, mem := [] },
  { rip := baseInvNtt + 3405, mem := [] }, { rip := baseInvNtt + 3411, mem := [] },
  { rip := baseInvNtt + 3417, mem := [.write (F + 64 * c) 64] },
  { rip := baseInvNtt + 3425, mem := [] }, { rip := baseInvNtt + 3431, mem := [] },
  { rip := baseInvNtt + 3437, mem := [] }, { rip := baseInvNtt + 3443, mem := [] },
  { rip := baseInvNtt + 3449, mem := [.write (F + 64 * (c + 8)) 64] },
  { rip := baseInvNtt + 3456, mem := [] },
  { rip := baseInvNtt + 3460, mem := [] }, { rip := baseInvNtt + 3466, mem := [] }
]

def invNttLoop2Trace (F : Nat) : List StepObs :=
  (List.range 8).flatMap (fun c => invNttLoop2IterTrace F c)

private theorem scalarInvNtt256_chunk_lo (f : Nat → BitVec 32) {c j : Nat} (hc : c < 8) (hj : j < 16) :
    canonicalLane (shoupMul (invL0 f (16 * c + j)) mlDsaScalingScale mlDsaScalingScaleBar) =
      scalarInvNtt256 f (16 * c + j) := by
  unfold scalarInvNtt256
  simp only [show 16 * c + j < 128 by omega, ↓reduceIte]
  rfl

private theorem scalarInvNtt256_chunk_hi (f : Nat → BitVec 32) {c j : Nat} (hc : c < 8) (hj : j < 16) :
    canonicalLane (invL0 f (16 * (c + 8) + j)) =
      scalarInvNtt256 f (16 * (c + 8) + j) := by
  unfold scalarInvNtt256
  simp only [show ¬(16 * (c + 8) + j < 128) by omega, ↓reduceIte]
  rfl

private theorem loop2_bounds {m0 : Memory} {F c : Nat} (hc : c < 8)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true) (hF_w : m0.accessible F 1024 true = true) :
    (F + 64 * c) % 64 = 0 ∧ F + 64 * c + 64 ≤ 2 ^ 47 ∧
    m0.accessible (F + 64 * c) 64 false = true ∧ m0.accessible (F + 64 * c) 64 true = true ∧
    (F + 64 * (c + 8)) % 64 = 0 ∧ F + 64 * (c + 8) + 64 ≤ 2 ^ 47 ∧
    m0.accessible (F + 64 * (c + 8)) 64 false = true ∧ m0.accessible (F + 64 * (c + 8)) 64 true = true ∧
    512 ≤ F + (512 + 64 * c) ∧ F + (512 + 64 * c) < 2 ^ 64 ∧
    F + (512 + 64 * c) * 2 ^ 0 + 0 < 2 ^ 64 ∧
    F + (512 + 64 * c) - 512 = F + 64 * c ∧
    F + (512 + 64 * c) * 2 ^ 0 + 0 = F + 64 * (c + 8) :=
by
  have hle0 : 64 * c + 64 ≤ 1024 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 64 (Nat.le_pred_of_lt hc)) 64) (by decide)
  have hFc1024 : F + 64 * c + 64 ≤ F + 1024 := by
    rw [Nat.add_assoc]; exact Nat.add_le_add_left hle0 F
  have hFc47 : F + 64 * c + 64 ≤ 2 ^ 47 := Nat.le_trans hFc1024 hF_hi
  have hle1 : 64 * (c + 8) + 64 ≤ 1024 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 64 (Nat.add_le_add_right (Nat.le_pred_of_lt hc) 8)) 64) (by decide)
  have hF1024 : F + 64 * (c + 8) + 64 ≤ F + 1024 := by
    rw [Nat.add_assoc]; exact Nat.add_le_add_left hle1 F
  have hF47 : F + 64 * (c + 8) + 64 ≤ 2 ^ 47 := Nat.le_trans hF1024 hF_hi
  have h512_eq : F + (512 + 64 * c) = F + 64 * (c + 8) := by
    rw [Nat.mul_add, Nat.add_comm 512 (64 * c)]
  have hsub_lt : F + (512 + 64 * c) < 2 ^ 64 := by
    rw [h512_eq]
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 64) hF47) (by decide)
  have hsc_eq : F + (512 + 64 * c) * 2 ^ 0 + 0 = F + 64 * (c + 8) := by
    rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero, h512_eq]
  have hsc_lt : F + (512 + 64 * c) * 2 ^ 0 + 0 < 2 ^ 64 := by
    rw [Nat.pow_zero, Nat.mul_one, Nat.add_zero]; exact hsub_lt
  exact ⟨by rw [Nat.add_mod, hF_al, Nat.mul_mod_right], hFc47,
    accessible_sub m0 hF_r (Nat.le_add_right _ _) hFc1024, accessible_sub m0 hF_w (Nat.le_add_right _ _) hFc1024,
    by rw [Nat.add_mod, hF_al, Nat.mul_mod_right], hF47,
    accessible_sub m0 hF_r (Nat.le_add_right _ _) hF1024, accessible_sub m0 hF_w (Nat.le_add_right _ _) hF1024,
    Nat.le_trans (Nat.le_add_right 512 (64 * c)) (Nat.le_add_left _ F), hsub_lt, hsc_lt,
    by rw [Nat.add_comm 512 (64 * c), ← Nat.add_assoc, Nat.add_sub_cancel], hsc_eq⟩

private theorem invNtt_loop2_iter
    (s : State) (m0 : Memory) (F c : Nat) (f : Nat → BitVec 32)
    (hc : c < 8)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true) (hF_w : m0.accessible F 1024 true = true)
    (hrip : s.rip = BitVec.ofNat 64 (baseInvNtt + 3264))
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hr0 : s.regs 0 = BitVec.ofNat 64 (512 + 64 * c))
    (hfom : FrameOnlyMod m0 s.mem F)
    (hArr : ∀ k < 16, MemChunk32 s.mem F k
      (fun j => (if k < c ∨ (8 ≤ k ∧ k < c + 8) then scalarInvNtt256 f else invL1 f) (16 * k + j)))
    (hz0 : ZmmHi32Mask s 0)
    (hz1 : Zmm32 s 1 (fun _ => negQ32))
    (hz2 : ZmmEven32 s 2 (fun _ => mlDsaScalingLastBar))
    (hz3 : Zmm32 s 3 (fun _ => mlDsaScalingLast))
    (hz4 : ZmmEven32 s 4 (fun _ => mlDsaScalingScaleBar))
    (hz5 : Zmm32 s 5 (fun _ => mlDsaScalingScale))
    (hz6 : s.zmm 6 = 0)
    (hz7 : Zmm32 s 7 (fun _ => posQ32)) :
    ∃ s', ExecTo 33 s s' (invNttLoop2IterTrace F c) ∧
      s'.rip = BitVec.ofNat 64 (if c + 1 < 8 then baseInvNtt + 3264 else baseInvNtt + 3472) ∧
      s'.regs 0 = BitVec.ofNat 64 (512 + 64 * (c + 1)) ∧
      (∀ r, r ≠ 0 → s'.regs r = s.regs r) ∧
      FrameOnlyMod m0 s'.mem F ∧
      (∀ k < 16, MemChunk32 s'.mem F k
        (fun j => (if k < c + 1 ∨ (8 ≤ k ∧ k < c + 1 + 8) then scalarInvNtt256 f else invL1 f) (16 * k + j))) ∧
      (∀ m < 8, s'.zmm m = s.zmm m) := by
  obtain ⟨hFc_al, hFc_hi, hFc_r, hFc_w, hFhi_al, hFhi_hi, hFhi_r, hFhi_w,
          hsub_le, hsub_lt, hsc_lt, hsub_eq, hsc_eq⟩ := loop2_bounds hc hF_hi hF_al hF_r hF_w
  have hmc : MemChunk32 s.mem F c (fun j => invL1 f (16 * c + j)) := by
    have h := hArr c (by omega); simp only [show ¬(c < c ∨ (8 ≤ c ∧ c < c + 8)) by omega, ↓reduceIte] at h; exact h
  have hmhi : MemChunk32 s.mem F (c + 8) (fun j => invL1 f (16 * (c + 8) + j)) := by
    have h := hArr (c + 8) (by omega); simp only [show ¬(c + 8 < c ∨ (8 ≤ c + 8 ∧ c + 8 < c + 8)) by omega, ↓reduceIte] at h; exact h
  -- 464: load z8 <- [rsp + rax - 512] (= F + 64 * c)
  have hea0 : eaNat s (BitVec.ofNat 64 (baseInvNtt + 3264 + 8))
      { base := some 4, index := some 0, scale := 0, disp := 18446744073709551104, rip := false, fs := false } = F + 64 * c := by
    have h := eaNat_reg_idx_sub s (BitVec.ofNat 64 (baseInvNtt + 3264 + 8)) 4 0 F (512 + 64 * c) 512 hr4 hr0 hsub_le hsub_lt
    rw [show (2 ^ 64 - 512 : Nat) = 18446744073709551104 from rfl, hsub_eq] at h
    exact h
  obtain ⟨s1, ht464, hrip1, hm1, hr1, _, hz1_8, hz1_ne⟩ := exec_evex_load64 (by decide) (by decide) hrip
    (fetch_windowInvNtt 3264) decodeInvNtt_464 hea0 (fun _ => hFc_al) hFc_hi (by rw [hfom.1]; exact hFc_r)
  have hLo1 : Zmm32 s1 8 (fun j => invL1 f (16 * c + j)) := fun j hj => by rw [hz1_8]; exact zmm32_of_load64 hmc j hj
  -- 465: load z9 <- [rsp + rax + 0] (= F + 64 * (c + 8))
  have hea1 : eaNat s1 (BitVec.ofNat 64 (baseInvNtt + 3272 + 7))
      { base := some 4, index := some 0, scale := 0, disp := 0, rip := false, fs := false } = F + 64 * (c + 8) := by
    have h := eaNat_reg_idx_scale_disp s1 (BitVec.ofNat 64 (baseInvNtt + 3272 + 7)) 4 0 F (512 + 64 * c) 0 0
      (by rw [hr1, hr4]) (by rw [hr1, hr0]) (by decide) hsc_lt
    rw [hsc_eq] at h
    exact h
  obtain ⟨s2, ht465, hrip2, hm2, hr2, _, hz2_9, hz2_ne⟩ := exec_evex_load64 (by decide) (by decide) (rip_norm hrip1)
    (fetch_windowInvNtt 3272) decodeInvNtt_465 hea1 (fun _ => hFhi_al) hFhi_hi (by rw [hm1, hfom.1]; exact hFhi_r)
  have hHi2 : Zmm32 s2 9 (fun j => invL1 f (16 * (c + 8) + j)) := fun j hj => by
    rw [hz2_9, hm1]; exact zmm32_of_load64 hmhi j hj
  have hs2_z07 : ∀ m < 8, s2.zmm m = s.zmm m := fun m hm => by rw [hz2_ne m (by omega), hz1_ne m (by omega)]
  -- 466..475: inv_bfly_rr -> z10 = invL0 chunk c, z8 = invL0 chunk (c + 8)
  obtain ⟨s12, ht466_475, hrip12, hm12, hr12, hSum12, hDiff12, hz12_ne⟩ :=
    exec_inv_bfly_rr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip2)
      (fetch_windowInvNtt 3279) decodeInvNtt_466 (fetch_windowInvNtt 3285) decodeInvNtt_467
      (fetch_windowInvNtt 3291) decodeInvNtt_468 (fetch_windowInvNtt 3297) decodeInvNtt_469
      (fetch_windowInvNtt 3304) decodeInvNtt_470 (fetch_windowInvNtt 3310) decodeInvNtt_471
      (fetch_windowInvNtt 3317) decodeInvNtt_472 (fetch_windowInvNtt 3324) decodeInvNtt_473
      (fetch_windowInvNtt 3330) decodeInvNtt_474 (fetch_windowInvNtt 3336) decodeInvNtt_475
      (by decide) (hLo1.of_zmm_eq (hz2_ne 8 (by decide))) hHi2
      (hz3.of_zmm_eq (hs2_z07 3 (by decide)))
      (hz2.of_zmm_eq (hs2_z07 2 (by decide)))
      (by show s2.zmm 0 = _; rw [hs2_z07 0 (by decide)]; exact hz0)
      (hz1.of_zmm_eq (hs2_z07 1 (by decide)))
  have hL0Lo12 : Zmm32 s12 10 (fun j => invL0 f (16 * c + j)) :=
    hSum12.congr (fun j hj => invL0_chunk_lo f hc hj)
  have hL0Hi12 : Zmm32 s12 8 (fun j => invL0 f (16 * (c + 8) + j)) :=
    hDiff12.congr (fun j hj => invL0_chunk_hi f hc hj)
  have hs12_z07 : ∀ m < 8, s12.zmm m = s.zmm m := fun m hm => by
    rw [hz12_ne m (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hs2_z07 m hm]
  -- 476..480: shoup_qhat5 on z10 with z4=mlDsaScalingScaleBar -> z9
  obtain ⟨s17, ht476_480, hrip17, hm17, hr17, _, hQ17, hz17_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => mlDsaScalingScaleBar) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip12)
      (fetch_windowInvNtt 3342) decodeInvNtt_476 (fetch_windowInvNtt 3348) decodeInvNtt_477
      (fetch_windowInvNtt 3355) decodeInvNtt_478 (fetch_windowInvNtt 3361) decodeInvNtt_479
      (fetch_windowInvNtt 3368) decodeInvNtt_480
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hL0Lo12 (hz4.of_zmm_eq (hs12_z07 4 (by decide))) (fun _ _ => rfl)
      (by show s12.zmm 0 = _; rw [hs12_z07 0 (by decide)]; exact hz0)
  -- 481..483: shoup_tail3_rr on z10 with z5=mlDsaScalingScale, z9=qhat -> z9
  obtain ⟨s20, ht481_483, hrip20, hm20, hr20, _, hSc20, hz20_ne⟩ :=
    exec_shoup_tail3_rr (fz := fun _ => mlDsaScalingScale) (fzb := fun _ => mlDsaScalingScaleBar)
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip17)
      (fetch_windowInvNtt 3375) decodeInvNtt_481 (fetch_windowInvNtt 3381) decodeInvNtt_482
      (fetch_windowInvNtt 3387) decodeInvNtt_483
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (hL0Lo12.of_zmm_eq (hz17_ne 10 (by decide) (by decide) (by decide)))
      (hz5.of_zmm_eq (by rw [hz17_ne 5 (by decide) (by decide) (by decide), hs12_z07 5 (by decide)]))
      hQ17
      (hz1.of_zmm_eq (by rw [hz17_ne 1 (by decide) (by decide) (by decide), hs12_z07 1 (by decide)]))
  have hs20_z07 : ∀ m < 8, s20.zmm m = s.zmm m := fun m hm => by
    rw [hz20_ne m (by omega) (by omega) (by omega), hz17_ne m (by omega) (by omega) (by omega), hs12_z07 m hm]
  -- 484..487: canonical_block on z9 (rTmp=10, rZero=6, rPosQ=7, rNegQ=1)
  obtain ⟨s24, ht484_487, hrip24, hm24, hr24, hCanLo24, hz24_ne⟩ :=
    exec_canonical_block (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip20)
      (fetch_windowInvNtt 3393) decodeInvNtt_484 (fetch_windowInvNtt 3399) decodeInvNtt_485
      (fetch_windowInvNtt 3405) decodeInvNtt_486 (fetch_windowInvNtt 3411) decodeInvNtt_487
      (by decide) (by decide) (by decide)
      hSc20 (by rw [hs20_z07 6 (by decide)]; exact hz6)
      (hz7.of_zmm_eq (hs20_z07 7 (by decide)))
      (hz1.of_zmm_eq (hs20_z07 1 (by decide)))
  have hs24_mem : s24.mem = s.mem := by rw [hm24, hm20, hm17, hm12, hm2, hm1]
  have hs24_regs : s24.regs = s.regs := by rw [hr24, hr20, hr17, hr12, hr2, hr1]
  have hs24_z07 : ∀ m < 8, s24.zmm m = s.zmm m := fun m hm => by
    rw [hz24_ne m (by omega) (by omega), hs20_z07 m hm]
  -- 488: store [rsp + rax - 512] <- z9 (chunk c)
  have hea24 : eaNat s24 (BitVec.ofNat 64 (baseInvNtt + 3417 + 8))
      { base := some 4, index := some 0, scale := 0, disp := 18446744073709551104, rip := false, fs := false } = F + 64 * c := by
    have h := eaNat_reg_idx_sub s24 (BitVec.ofNat 64 (baseInvNtt + 3417 + 8)) 4 0 F (512 + 64 * c) 512
      (by rw [hs24_regs, hr4]) (by rw [hs24_regs, hr0]) hsub_le hsub_lt
    rw [show (2 ^ 64 - 512 : Nat) = 18446744073709551104 from rfl, hsub_eq] at h
    exact h
  obtain ⟨s25, ht488, hrip25, hm25, hr25, _, hz25⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip24)
    (fetch_windowInvNtt 3417) decodeInvNtt_488 hea24 (fun _ => hFc_al) hFc_hi
    (by rw [hs24_mem, hfom.1]; exact hFc_r) (by rw [hs24_mem, hfom.1]; exact hFc_w)
  have hfom25 : FrameOnlyMod m0 s25.mem F := by rw [hm25, hs24_mem]; exact hfom.writeChunk (by omega)
  have hMc25 : MemChunk32 s25.mem F c (fun j => scalarInvNtt256 f (16 * c + j)) := by
    rw [hm25]
    exact memChunk32_of_write64 (zmm_lt s24 9) (hCanLo24.congr (fun j hj => scalarInvNtt256_chunk_lo f hc hj))
  -- 489..492: canonical_block on z8 (rTmp=9, rZero=6, rPosQ=7, rNegQ=1)
  have hL0Hi25 : Zmm32 s25 8 (fun j => invL0 f (16 * (c + 8) + j)) :=
    hL0Hi12.of_zmm_eq (by rw [hz25, hz24_ne 8 (by decide) (by decide), hz20_ne 8 (by decide) (by decide) (by decide), hz17_ne 8 (by decide) (by decide) (by decide)])
  obtain ⟨s29, ht489_492, hrip29, hm29, hr29, hCanHi29, hz29_ne⟩ :=
    exec_canonical_block (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip25)
      (fetch_windowInvNtt 3425) decodeInvNtt_489 (fetch_windowInvNtt 3431) decodeInvNtt_490
      (fetch_windowInvNtt 3437) decodeInvNtt_491 (fetch_windowInvNtt 3443) decodeInvNtt_492
      (by decide) (by decide) (by decide)
      hL0Hi25 (by rw [hz25, hs24_z07 6 (by decide)]; exact hz6)
      (hz7.of_zmm_eq (by rw [hz25, hs24_z07 7 (by decide)]))
      (hz1.of_zmm_eq (by rw [hz25, hs24_z07 1 (by decide)]))
  have hs29_regs : s29.regs = s.regs := by rw [hr29, hr25, hs24_regs]
  -- 493: store [rsp + rax + 0] <- z8 (chunk c + 8)
  have hea29 : eaNat s29 (BitVec.ofNat 64 (baseInvNtt + 3449 + 7))
      { base := some 4, index := some 0, scale := 0, disp := 0, rip := false, fs := false } = F + 64 * (c + 8) := by
    have h := eaNat_reg_idx_scale_disp s29 (BitVec.ofNat 64 (baseInvNtt + 3449 + 7)) 4 0 F (512 + 64 * c) 0 0
      (by rw [hs29_regs, hr4]) (by rw [hs29_regs, hr0]) (by decide) hsc_lt
    rw [hsc_eq] at h
    exact h
  obtain ⟨s30, ht493, hrip30, hm30, hr30, _, hz30⟩ := exec_evex_store64 (by decide) (by decide) (rip_norm hrip29)
    (fetch_windowInvNtt 3449) decodeInvNtt_493 hea29 (fun _ => hFhi_al) hFhi_hi
    (by rw [hm29, hfom25.1]; exact hFhi_r) (by rw [hm29, hfom25.1]; exact hFhi_w)
  have hfom30 : FrameOnlyMod m0 s30.mem F := by rw [hm30, hm29]; exact hfom25.writeChunk (by omega)
  have hMhi30 : MemChunk32 s30.mem F (c + 8) (fun j => scalarInvNtt256 f (16 * (c + 8) + j)) := by
    rw [hm30]
    exact memChunk32_of_write64 (zmm_lt s29 8) (hCanHi29.congr (fun j hj => scalarInvNtt256_chunk_hi f hc hj))
  -- 494: add rax, 64
  obtain ⟨s31, ht494, hrip31, hm31, _, hr31_0, hr31_ne, hz31⟩ := exec_add64_imm (by decide) (by decide)
    (rip_norm hrip30) (fetch_windowInvNtt 3456) decodeInvNtt_494
  have hs31_r0 : s31.regs 0 = BitVec.ofNat 64 (512 + 64 * (c + 1)) := by
    rw [hr31_0, hr30, hs29_regs, hr0]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  -- 495..496: cmp rax, 1024; jne 3264
  obtain ⟨s33, ht495_496, hrip33, hm33, hr33, _, hz33⟩ := exec_cmp64_jne (by decide) (by decide) (by decide)
    (rip_norm hrip31) (fetch_windowInvNtt 3460) decodeInvNtt_495
    (fetch_windowInvNtt 3466) decodeInvNtt_496 (target := baseInvNtt + 3264) (by decide)
  have htaken : (s31.regs 0 != BitVec.ofNat 64 1024) = decide (c + 1 < 8) := by
    rw [hs31_r0]
    by_cases hlt : c + 1 < 8
    · have hne : BitVec.ofNat 64 (512 + 64 * (c + 1)) ≠ BitVec.ofNat 64 1024 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
      simp [hlt, bne, beq_false_of_ne hne]
    · have heq : 512 + 64 * (c + 1) = 1024 := by omega
      simp [hlt, heq]
  have hrip33' : s33.rip = BitVec.ofNat 64 (if c + 1 < 8 then baseInvNtt + 3264 else baseInvNtt + 3472) := by
    rw [hrip33, htaken]
    by_cases hlt : c + 1 < 8 <;> simp only [hlt, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true] <;> rfl
  refine ⟨s33, ?_, hrip33', by rw [hr33, hs31_r0],
    fun r hr => by rw [hr33, hr31_ne r hr, hr30, hs29_regs],
    by rw [hm33, hm31]; exact hfom30, ?_, ?_⟩
  · have hA := ht464.trans ht465 |>.trans ht466_475 |>.trans ht476_480 |>.trans ht481_483
    have hB := ht484_487.trans ht488 |>.trans ht489_492 |>.trans ht493 |>.trans ht494 |>.trans ht495_496
    have hAll := hA.trans hB
    simpa only [invNttLoop2IterTrace, List.cons_append, List.nil_append] using hAll
  · intro k hk
    rw [hm33, hm31]
    by_cases hkc : k = c
    · rw [hkc]
      simp only [show c < c + 1 ∨ (8 ≤ c ∧ c < c + 1 + 8) by omega, ↓reduceIte]
      rw [hm30, hm29]
      exact memChunk32_of_write_disjoint (by omega) hMc25
    · by_cases hkhi : k = c + 8
      · rw [hkhi]
        simp only [show c + 8 < c + 1 ∨ (8 ≤ c + 8 ∧ c + 8 < c + 1 + 8) by omega, ↓reduceIte]
        exact hMhi30
      · have hiff : (k < c + 1 ∨ (8 ≤ k ∧ k < c + 1 + 8)) ↔ (k < c ∨ (8 ≤ k ∧ k < c + 8)) := by omega
        simp only [hiff]
        rw [hm30, hm29, hm25, hs24_mem]
        exact memChunk32_of_write_disjoint (by omega) (memChunk32_of_write_disjoint (by omega) (hArr k hk))
  · intro m hm
    rw [hz33, hz31, hz30, hz29_ne m (by omega) (by omega), hz25, hs24_z07 m hm]

private theorem invNtt_loop2_go
    (k : Nat) (hk : k ≤ 8)
    (s : State) (m0 : Memory) (F : Nat) (f : Nat → BitVec 32)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true) (hF_w : m0.accessible F 1024 true = true)
    (hrip : s.rip = BitVec.ofNat 64 (if k < 8 then baseInvNtt + 3264 else baseInvNtt + 3472))
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hr0 : s.regs 0 = BitVec.ofNat 64 (512 + 64 * k))
    (hfom : FrameOnlyMod m0 s.mem F)
    (hArr : ∀ c < 16, MemChunk32 s.mem F c
      (fun j => (if c < k ∨ (8 ≤ c ∧ c < k + 8) then scalarInvNtt256 f else invL1 f) (16 * c + j)))
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32))
    (hz2 : ZmmEven32 s 2 (fun _ => mlDsaScalingLastBar)) (hz3 : Zmm32 s 3 (fun _ => mlDsaScalingLast))
    (hz4 : ZmmEven32 s 4 (fun _ => mlDsaScalingScaleBar)) (hz5 : Zmm32 s 5 (fun _ => mlDsaScalingScale))
    (hz6 : s.zmm 6 = 0) (hz7 : Zmm32 s 7 (fun _ => posQ32)) :
    ∃ s', ExecTo (33 * (8 - k)) s s'
        ((List.range (8 - k)).flatMap (fun i => invNttLoop2IterTrace F (k + i))) ∧
      s'.rip = BitVec.ofNat 64 (baseInvNtt + 3472) ∧
      (∀ r, r ≠ 0 → s'.regs r = s.regs r) ∧
      FrameOnlyMod m0 s'.mem F ∧
      MemArray32 s'.mem F (scalarInvNtt256 f) := by
  suffices h : ∀ rem k (hk : k ≤ 8) (s : State),
      s.rip = BitVec.ofNat 64 (if k < 8 then baseInvNtt + 3264 else baseInvNtt + 3472) →
      s.regs 4 = BitVec.ofNat 64 F →
      s.regs 0 = BitVec.ofNat 64 (512 + 64 * k) →
      FrameOnlyMod m0 s.mem F →
      (∀ c < 16, MemChunk32 s.mem F c
        (fun j => (if c < k ∨ (8 ≤ c ∧ c < k + 8) then scalarInvNtt256 f else invL1 f) (16 * c + j))) →
      ZmmHi32Mask s 0 → Zmm32 s 1 (fun _ => negQ32) →
      ZmmEven32 s 2 (fun _ => mlDsaScalingLastBar) → Zmm32 s 3 (fun _ => mlDsaScalingLast) →
      ZmmEven32 s 4 (fun _ => mlDsaScalingScaleBar) → Zmm32 s 5 (fun _ => mlDsaScalingScale) →
      s.zmm 6 = 0 → Zmm32 s 7 (fun _ => posQ32) →
      rem = 8 - k →
      ∃ s', ExecTo (33 * rem) s s'
          ((List.range rem).flatMap (fun i => invNttLoop2IterTrace F (k + i))) ∧
        s'.rip = BitVec.ofNat 64 (baseInvNtt + 3472) ∧
        (∀ r, r ≠ 0 → s'.regs r = s.regs r) ∧
        FrameOnlyMod m0 s'.mem F ∧
        MemArray32 s'.mem F (scalarInvNtt256 f) by
    exact h (8 - k) k hk s hrip hr4 hr0 hfom hArr hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 rfl
  intro rem
  induction rem with
  | zero =>
    intro k hk s hrip _ _ hfom hArr _ _ _ _ _ _ _ _ hrem
    have hk8 : k = 8 := by omega
    subst hk8
    simp only [Nat.lt_irrefl, ↓reduceIte] at hrip
    refine ⟨s, ExecTo.refl s, hrip, fun _ _ => rfl, hfom, fun c hc => ?_⟩
    have hc' := hArr c hc
    simp only [show c < 8 ∨ (8 ≤ c ∧ c < 8 + 8) by omega, ↓reduceIte] at hc'
    exact hc'
  | succ m ih =>
    intro k hk s hrip hr4 hr0 hfom hArr hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 hrem
    have hklt : k < 8 := by omega
    simp only [hklt, ↓reduceIte] at hrip
    obtain ⟨s1, ht1, hrip1, hr1_0, hr1_ne, hfom1, hArr1, hz1_07⟩ :=
      invNtt_loop2_iter s m0 F k f hklt hF_hi hF_al hF_r hF_w hrip hr4 hr0 hfom hArr
        hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
    obtain ⟨s2, ht2, hrip2, hr2_ne, hfom2, hArr2⟩ :=
      ih (k + 1) (by omega) s1 hrip1 (by rw [hr1_ne 4 (by decide), hr4]) hr1_0 hfom1 hArr1
        (by show s1.zmm 0 = _; rw [hz1_07 0 (by decide)]; exact hz0)
        (hz1.of_zmm_eq (hz1_07 1 (by decide)))
        (hz2.of_zmm_eq (hz1_07 2 (by decide)))
        (hz3.of_zmm_eq (hz1_07 3 (by decide)))
        (hz4.of_zmm_eq (hz1_07 4 (by decide)))
        (hz5.of_zmm_eq (hz1_07 5 (by decide)))
        (by rw [hz1_07 6 (by decide)]; exact hz6)
        (hz7.of_zmm_eq (hz1_07 7 (by decide))) (by omega)
    refine ⟨s2, ?_, hrip2, fun r hr => by rw [hr2_ne r hr, hr1_ne r hr], hfom2, hArr2⟩
    have htr : (List.range (m + 1)).flatMap (fun i => invNttLoop2IterTrace F (k + i)) =
        invNttLoop2IterTrace F k ++ (List.range m).flatMap (fun i => invNttLoop2IterTrace F (k + 1 + i)) := by
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp [Nat.add_assoc, Nat.add_comm 1]
    rw [show 33 * (m + 1) = 33 + 33 * m by omega, htr]
    exact ht1.trans ht2

private theorem invNtt_loop2
    (s : State) (m0 : Memory) (F : Nat) (f : Nat → BitVec 32)
    (hF_hi : F + 1024 ≤ 2 ^ 47) (hF_al : F % 64 = 0)
    (hF_r : m0.accessible F 1024 false = true) (hF_w : m0.accessible F 1024 true = true)
    (hrip : s.rip = BitVec.ofNat 64 (baseInvNtt + 3264))
    (hr4 : s.regs 4 = BitVec.ofNat 64 F)
    (hr0 : s.regs 0 = BitVec.ofNat 64 512)
    (hfom : FrameOnlyMod m0 s.mem F)
    (hArr : MemArray32 s.mem F (invL1 f))
    (hz0 : ZmmHi32Mask s 0) (hz1 : Zmm32 s 1 (fun _ => negQ32))
    (hz2 : ZmmEven32 s 2 (fun _ => mlDsaScalingLastBar)) (hz3 : Zmm32 s 3 (fun _ => mlDsaScalingLast))
    (hz4 : ZmmEven32 s 4 (fun _ => mlDsaScalingScaleBar)) (hz5 : Zmm32 s 5 (fun _ => mlDsaScalingScale))
    (hz6 : s.zmm 6 = 0) (hz7 : Zmm32 s 7 (fun _ => posQ32)) :
    ∃ s', ExecTo 264 s s' (invNttLoop2Trace F) ∧
      s'.rip = BitVec.ofNat 64 (baseInvNtt + 3472) ∧
      (∀ r, r ≠ 0 → s'.regs r = s.regs r) ∧
      FrameOnlyMod m0 s'.mem F ∧
      MemArray32 s'.mem F (scalarInvNtt256 f) := by
  have h := invNtt_loop2_go 0 (by decide) s m0 F f hF_hi hF_al hF_r hF_w
    (by simpa using hrip) hr4 hr0 hfom
    (fun c hc => by have h0 := hArr c hc; simp only [show ¬(c < 0 ∨ (8 ≤ c ∧ c < 0 + 8)) by omega, ↓reduceIte]; exact h0)
    hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7
  simpa [invNttLoop2Trace] using h

/-! ## Section 7: Copy-out and Epilogue (36 steps: instructions 497..532) -/

def invNttEpilogueTrace (Pout SP : Nat) : List StepObs :=
  let F := invNttFrame SP
  [
    { rip := baseInvNtt + 3472, mem := [.read (F + 0) 64] },
    { rip := baseInvNtt + 3479, mem := [.read (F + 64) 64] },
    { rip := baseInvNtt + 3487, mem := [.read (F + 128) 64] },
    { rip := baseInvNtt + 3495, mem := [.read (F + 192) 64] },
    { rip := baseInvNtt + 3503, mem := [.read (F + 256) 64] },
    { rip := baseInvNtt + 3511, mem := [.read (F + 320) 64] },
    { rip := baseInvNtt + 3519, mem := [.read (F + 384) 64] },
    { rip := baseInvNtt + 3527, mem := [.read (F + 448) 64] },
    { rip := baseInvNtt + 3535, mem := [.read (F + 512) 64] },
    { rip := baseInvNtt + 3543, mem := [.read (F + 576) 64] },
    { rip := baseInvNtt + 3551, mem := [.read (F + 640) 64] },
    { rip := baseInvNtt + 3559, mem := [.read (F + 704) 64] },
    { rip := baseInvNtt + 3567, mem := [.read (F + 768) 64] },
    { rip := baseInvNtt + 3575, mem := [.read (F + 832) 64] },
    { rip := baseInvNtt + 3583, mem := [.read (F + 896) 64] },
    { rip := baseInvNtt + 3591, mem := [.read (F + 960) 64] },
    { rip := baseInvNtt + 3599, mem := [.write (Pout + 0) 64] },
    { rip := baseInvNtt + 3605, mem := [.write (Pout + 64) 64] },
    { rip := baseInvNtt + 3612, mem := [.write (Pout + 128) 64] },
    { rip := baseInvNtt + 3619, mem := [.write (Pout + 192) 64] },
    { rip := baseInvNtt + 3626, mem := [.write (Pout + 256) 64] },
    { rip := baseInvNtt + 3633, mem := [.write (Pout + 320) 64] },
    { rip := baseInvNtt + 3640, mem := [.write (Pout + 384) 64] },
    { rip := baseInvNtt + 3647, mem := [.write (Pout + 448) 64] },
    { rip := baseInvNtt + 3654, mem := [.write (Pout + 512) 64] },
    { rip := baseInvNtt + 3661, mem := [.write (Pout + 576) 64] },
    { rip := baseInvNtt + 3668, mem := [.write (Pout + 640) 64] },
    { rip := baseInvNtt + 3675, mem := [.write (Pout + 704) 64] },
    { rip := baseInvNtt + 3682, mem := [.write (Pout + 768) 64] },
    { rip := baseInvNtt + 3689, mem := [.write (Pout + 832) 64] },
    { rip := baseInvNtt + 3696, mem := [.write (Pout + 896) 64] },
    { rip := baseInvNtt + 3703, mem := [.write (Pout + 960) 64] },
    { rip := baseInvNtt + 3710, mem := [] },
    { rip := baseInvNtt + 3713, mem := [.read (SP - 8) 8] },
    { rip := baseInvNtt + 3714, mem := [] },
    { rip := baseInvNtt + 3717, mem := [.read SP 8] }
  ]

private theorem exec_pout_store {s : State} {m_base : Memory} {w : List Nat}
    {pc len e r Pout c : Nat} {g : Nat → BitVec 32}
    (hpc_pos : 0 < pc) (hpc_lt : pc + len < 2 ^ 64)
    (hrip : s.rip = BitVec.ofNat 64 pc)
    (hfetch : program.fetch pc = some w)
    (hdec : decode w = some (.evex (.mov e 512 false
      (.mem { base := some 6, index := none, scale := 0, disp := 64 * c, rip := false, fs := false }) (.xmm r) 0 false), len))
    (hc : c < 16) (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hPout_r : m_base.accessible Pout 1024 false = true)
    (hPout_w : m_base.accessible Pout 1024 true = true)
    (hr6 : s.regs 6 = BitVec.ofNat 64 Pout)
    (hfom : FrameOnlyMod m_base s.mem Pout)
    (hz : Zmm32 s r g) :
    ∃ s', ExecTo 1 s s' [{ rip := pc, mem := [.write (Pout + 64 * c) 64] }] ∧
      s'.rip = BitVec.ofNat 64 (pc + len) ∧ s'.regs = s.regs ∧
      FrameOnlyMod m_base s'.mem Pout ∧
      MemChunk32 s'.mem Pout c g ∧
      (∀ c' ≠ c, ∀ g', MemChunk32 s.mem Pout c' g' → MemChunk32 s'.mem Pout c' g') ∧
      (∀ m, s'.zmm m = s.zmm m) := by
  obtain ⟨s', ht, hrip', hm', hr', _, hz'⟩ := exec_evex_store64 hpc_pos hpc_lt hrip hfetch hdec
    (eaNat_reg_disp' s _ 6 Pout (64 * c) hr6 (by omega)) (by intro h; cases h) (by omega)
    (by rw [hfom.1]; exact accessible_sub m_base hPout_r (by omega) (by omega))
    (by rw [hfom.1]; exact accessible_sub m_base hPout_w (by omega) (by omega))
  refine ⟨s', ht, hrip', hr', by rw [hm']; exact hfom.writeChunk hc,
    by rw [hm']; exact memChunk32_of_write64 (zmm_lt s r) hz,
    fun c' hne g' hm => by rw [hm']; exact memChunk32_of_write_disjoint (by omega) hm, hz'⟩

private theorem invNtt_epilogue
    (s : State) (m0 : Memory) (Pout SP : Nat) (g : Nat → BitVec 32) (savedRbp : BitVec 64)
    (hSP_lo : 1160 ≤ SP) (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hPout_r : m0.accessible Pout 1024 false = true)
    (hPout_w : m0.accessible Pout 1024 true = true)
    (hStk_r : m0.accessible (SP - 1160) 1168 false = true)
    (hStk_Pout : SP + 8 ≤ Pout ∨ Pout + 1024 ≤ SP - 8)
    (hra : m0.readLE SP 8 = 0)
    (hrip : s.rip = BitVec.ofNat 64 (baseInvNtt + 3472))
    (hr4 : s.regs 4 = BitVec.ofNat 64 (invNttFrame SP))
    (hr5 : s.regs 5 = BitVec.ofNat 64 (SP - 8))
    (hr6 : s.regs 6 = BitVec.ofNat 64 Pout)
    (hfom : FrameOnlyMod (m0.writeLE (SP - 8) 8 savedRbp.toNat) s.mem (invNttFrame SP))
    (hArr : MemArray32 s.mem (invNttFrame SP) g) :
    ∃ sF, ExecTo 36 s sF (invNttEpilogueTrace Pout SP) ∧
      sF.rip = BitVec.ofNat 64 0 ∧
      MemArray32 sF.mem Pout g ∧
      sF.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      sF.regs 5 = savedRbp ∧
      (∀ r, r ≠ 4 → r ≠ 5 → sF.regs r = s.regs r) ∧
      (∀ addr, (addr < Pout ∨ Pout + 1024 ≤ addr) → (addr < SP - 1160 ∨ SP ≤ addr) →
        sF.mem.bytes addr = m0.bytes addr) := by
  let F := invNttFrame SP
  let m1 := m0.writeLE (SP - 8) 8 savedRbp.toNat
  obtain ⟨hF_lo, hF_hi, hF_al⟩ := invNttFrame_bounds SP hSP_lo
  have hF_r1 : m1.accessible F 1024 false = true := by
    rw [accessible_writeLE]; exact accessible_sub m0 hStk_r (by omega) (by omega)
  have hF_hi' : F + 1024 ≤ 2 ^ 47 := by omega
  -- 497..512: 16 aligned loads from [F + 64 * c] into z0..z15
  obtain ⟨s1,  ht0,  hrip1,  hm1,  hr1,  hz1,  hz1_ne⟩  := exec_frame_load (by decide) (by decide) hrip (fetch_windowInvNtt 3472) decodeInvNtt_497 (c := 0) (by decide) hF_hi' hF_al hF_r1 hr4 hfom (hArr 0 (by decide))
  obtain ⟨s2,  ht1,  hrip2,  hm2,  hr2,  hz2,  hz2_ne⟩  := exec_frame_load (by decide) (by decide) (rip_norm hrip1) (fetch_windowInvNtt 3479) decodeInvNtt_498 (c := 1) (by decide) hF_hi' hF_al hF_r1 (by rw [hr1, hr4]) (by rw [hm1]; exact hfom) (by rw [hm1]; exact hArr 1 (by decide))
  obtain ⟨s3,  ht2,  hrip3,  hm3,  hr3,  hz3,  hz3_ne⟩  := exec_frame_load (by decide) (by decide) (rip_norm hrip2) (fetch_windowInvNtt 3487) decodeInvNtt_499 (c := 2) (by decide) hF_hi' hF_al hF_r1 (by rw [hr2, hr1, hr4]) (by rw [hm2, hm1]; exact hfom) (by rw [hm2, hm1]; exact hArr 2 (by decide))
  obtain ⟨s4,  ht3,  hrip4,  hm4,  hr4', hz4,  hz4_ne⟩  := exec_frame_load (by decide) (by decide) (rip_norm hrip3) (fetch_windowInvNtt 3495) decodeInvNtt_500 (c := 3) (by decide) hF_hi' hF_al hF_r1 (by rw [hr3, hr2, hr1, hr4]) (by rw [hm3, hm2, hm1]; exact hfom) (by rw [hm3, hm2, hm1]; exact hArr 3 (by decide))
  obtain ⟨s5,  ht4,  hrip5,  hm5,  hr5', hz5,  hz5_ne⟩  := exec_frame_load (by decide) (by decide) (rip_norm hrip4) (fetch_windowInvNtt 3503) decodeInvNtt_501 (c := 4) (by decide) hF_hi' hF_al hF_r1 (by rw [hr4', hr3, hr2, hr1, hr4]) (by rw [hm4, hm3, hm2, hm1]; exact hfom) (by rw [hm4, hm3, hm2, hm1]; exact hArr 4 (by decide))
  obtain ⟨s6,  ht5,  hrip6,  hm6,  hr6', hz6,  hz6_ne⟩  := exec_frame_load (by decide) (by decide) (rip_norm hrip5) (fetch_windowInvNtt 3511) decodeInvNtt_502 (c := 5) (by decide) hF_hi' hF_al hF_r1 (by rw [hr5', hr4', hr3, hr2, hr1, hr4]) (by rw [hm5, hm4, hm3, hm2, hm1]; exact hfom) (by rw [hm5, hm4, hm3, hm2, hm1]; exact hArr 5 (by decide))
  obtain ⟨s7,  ht6,  hrip7,  hm7,  hr7,  hz7,  hz7_ne⟩  := exec_frame_load (by decide) (by decide) (rip_norm hrip6) (fetch_windowInvNtt 3519) decodeInvNtt_503 (c := 6) (by decide) hF_hi' hF_al hF_r1 (by rw [hr6', hr5', hr4', hr3, hr2, hr1, hr4]) (by rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hfom) (by rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hArr 6 (by decide))
  obtain ⟨s8,  ht7,  hrip8,  hm8,  hr8,  hz8,  hz8_ne⟩  := exec_frame_load (by decide) (by decide) (rip_norm hrip7) (fetch_windowInvNtt 3527) decodeInvNtt_504 (c := 7) (by decide) hF_hi' hF_al hF_r1 (by rw [hr7, hr6', hr5', hr4', hr3, hr2, hr1, hr4]) (by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hfom) (by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hArr 7 (by decide))
  have hs8_mem : s8.mem = s.mem := by rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  have hs8_regs : s8.regs = s.regs := by rw [hr8, hr7, hr6', hr5', hr4', hr3, hr2, hr1]
  obtain ⟨s9,  ht8,  hrip9,  hm9,  hr9,  hz9,  hz9_ne⟩  := exec_frame_load (by decide) (by decide) (rip_norm hrip8) (fetch_windowInvNtt 3535) decodeInvNtt_505 (c := 8) (by decide) hF_hi' hF_al hF_r1 (by rw [hs8_regs, hr4]) (by rw [hs8_mem]; exact hfom) (by rw [hs8_mem]; exact hArr 8 (by decide))
  obtain ⟨s10, ht9,  hrip10, hm10, hr10, hz10, hz10_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip9) (fetch_windowInvNtt 3543) decodeInvNtt_506 (c := 9) (by decide) hF_hi' hF_al hF_r1 (by rw [hr9, hs8_regs, hr4]) (by rw [hm9, hs8_mem]; exact hfom) (by rw [hm9, hs8_mem]; exact hArr 9 (by decide))
  obtain ⟨s11, ht10, hrip11, hm11, hr11, hz11, hz11_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip10) (fetch_windowInvNtt 3551) decodeInvNtt_507 (c := 10) (by decide) hF_hi' hF_al hF_r1 (by rw [hr10, hr9, hs8_regs, hr4]) (by rw [hm10, hm9, hs8_mem]; exact hfom) (by rw [hm10, hm9, hs8_mem]; exact hArr 10 (by decide))
  obtain ⟨s12, ht11, hrip12, hm12, hr12, hz12, hz12_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip11) (fetch_windowInvNtt 3559) decodeInvNtt_508 (c := 11) (by decide) hF_hi' hF_al hF_r1 (by rw [hr11, hr10, hr9, hs8_regs, hr4]) (by rw [hm11, hm10, hm9, hs8_mem]; exact hfom) (by rw [hm11, hm10, hm9, hs8_mem]; exact hArr 11 (by decide))
  obtain ⟨s13, ht12, hrip13, hm13, hr13, hz13, hz13_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip12) (fetch_windowInvNtt 3567) decodeInvNtt_509 (c := 12) (by decide) hF_hi' hF_al hF_r1 (by rw [hr12, hr11, hr10, hr9, hs8_regs, hr4]) (by rw [hm12, hm11, hm10, hm9, hs8_mem]; exact hfom) (by rw [hm12, hm11, hm10, hm9, hs8_mem]; exact hArr 12 (by decide))
  obtain ⟨s14, ht13, hrip14, hm14, hr14, hz14, hz14_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip13) (fetch_windowInvNtt 3575) decodeInvNtt_510 (c := 13) (by decide) hF_hi' hF_al hF_r1 (by rw [hr13, hr12, hr11, hr10, hr9, hs8_regs, hr4]) (by rw [hm13, hm12, hm11, hm10, hm9, hs8_mem]; exact hfom) (by rw [hm13, hm12, hm11, hm10, hm9, hs8_mem]; exact hArr 13 (by decide))
  obtain ⟨s15, ht14, hrip15, hm15, hr15, hz15, hz15_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip14) (fetch_windowInvNtt 3583) decodeInvNtt_511 (c := 14) (by decide) hF_hi' hF_al hF_r1 (by rw [hr14, hr13, hr12, hr11, hr10, hr9, hs8_regs, hr4]) (by rw [hm14, hm13, hm12, hm11, hm10, hm9, hs8_mem]; exact hfom) (by rw [hm14, hm13, hm12, hm11, hm10, hm9, hs8_mem]; exact hArr 14 (by decide))
  obtain ⟨s16, ht15, hrip16, hm16, hr16, hz16, hz16_ne⟩ := exec_frame_load (by decide) (by decide) (rip_norm hrip15) (fetch_windowInvNtt 3591) decodeInvNtt_512 (c := 15) (by decide) hF_hi' hF_al hF_r1 (by rw [hr15, hr14, hr13, hr12, hr11, hr10, hr9, hs8_regs, hr4]) (by rw [hm15, hm14, hm13, hm12, hm11, hm10, hm9, hs8_mem]; exact hfom) (by rw [hm15, hm14, hm13, hm12, hm11, hm10, hm9, hs8_mem]; exact hArr 15 (by decide))
  have hs16_mem : s16.mem = s.mem := by rw [hm16, hm15, hm14, hm13, hm12, hm11, hm10, hm9, hs8_mem]
  have hs16_regs : s16.regs = s.regs := by rw [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hs8_regs]
  have hs16_hi : ∀ c < 8, s16.zmm c = s8.zmm c := fun c hc => by
    rw [hz16_ne c (by omega), hz15_ne c (by omega), hz14_ne c (by omega), hz13_ne c (by omega),
        hz12_ne c (by omega), hz11_ne c (by omega), hz10_ne c (by omega), hz9_ne c (by omega)]
  have hz16_all : ∀ c < 16, Zmm32 s16 c (fun j => g (16 * c + j)) := by
    intro c hc
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
                 c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hz1.of_zmm_eq (by rw [hs16_hi 0 (by decide), hz8_ne 0 (by decide), hz7_ne 0 (by decide), hz6_ne 0 (by decide), hz5_ne 0 (by decide), hz4_ne 0 (by decide), hz3_ne 0 (by decide), hz2_ne 0 (by decide)])
    · exact hz2.of_zmm_eq (by rw [hs16_hi 1 (by decide), hz8_ne 1 (by decide), hz7_ne 1 (by decide), hz6_ne 1 (by decide), hz5_ne 1 (by decide), hz4_ne 1 (by decide), hz3_ne 1 (by decide)])
    · exact hz3.of_zmm_eq (by rw [hs16_hi 2 (by decide), hz8_ne 2 (by decide), hz7_ne 2 (by decide), hz6_ne 2 (by decide), hz5_ne 2 (by decide), hz4_ne 2 (by decide)])
    · exact hz4.of_zmm_eq (by rw [hs16_hi 3 (by decide), hz8_ne 3 (by decide), hz7_ne 3 (by decide), hz6_ne 3 (by decide), hz5_ne 3 (by decide)])
    · exact hz5.of_zmm_eq (by rw [hs16_hi 4 (by decide), hz8_ne 4 (by decide), hz7_ne 4 (by decide), hz6_ne 4 (by decide)])
    · exact hz6.of_zmm_eq (by rw [hs16_hi 5 (by decide), hz8_ne 5 (by decide), hz7_ne 5 (by decide)])
    · exact hz7.of_zmm_eq (by rw [hs16_hi 6 (by decide), hz8_ne 6 (by decide)])
    · exact hz8.of_zmm_eq (hs16_hi 7 (by decide))
    · exact hz9.of_zmm_eq (by rw [hz16_ne 8 (by decide), hz15_ne 8 (by decide), hz14_ne 8 (by decide), hz13_ne 8 (by decide), hz12_ne 8 (by decide), hz11_ne 8 (by decide), hz10_ne 8 (by decide)])
    · exact hz10.of_zmm_eq (by rw [hz16_ne 9 (by decide), hz15_ne 9 (by decide), hz14_ne 9 (by decide), hz13_ne 9 (by decide), hz12_ne 9 (by decide), hz11_ne 9 (by decide)])
    · exact hz11.of_zmm_eq (by rw [hz16_ne 10 (by decide), hz15_ne 10 (by decide), hz14_ne 10 (by decide), hz13_ne 10 (by decide), hz12_ne 10 (by decide)])
    · exact hz12.of_zmm_eq (by rw [hz16_ne 11 (by decide), hz15_ne 11 (by decide), hz14_ne 11 (by decide), hz13_ne 11 (by decide)])
    · exact hz13.of_zmm_eq (by rw [hz16_ne 12 (by decide), hz15_ne 12 (by decide), hz14_ne 12 (by decide)])
    · exact hz14.of_zmm_eq (by rw [hz16_ne 13 (by decide), hz15_ne 13 (by decide)])
    · exact hz15.of_zmm_eq (hz16_ne 14 (by decide))
    · exact hz16
  -- 513..528: 16 unaligned stores from z0..z15 to [Pout + 64 * c]
  have hPout_r_s : s.mem.accessible Pout 1024 false = true := by rw [hfom.1, accessible_writeLE]; exact hPout_r
  have hPout_w_s : s.mem.accessible Pout 1024 true = true := by rw [hfom.1, accessible_writeLE]; exact hPout_w
  obtain ⟨s17, ht16, hrip17, hr17, hfom17, hM0,  hP17, hz17⟩ := exec_pout_store (by decide) (by decide) (rip_norm hrip16) (fetch_windowInvNtt 3599) decodeInvNtt_513 (c := 0) (by decide) hPout_hi hPout_r_s hPout_w_s (by rw [hs16_regs, hr6]) (by rw [hs16_mem]; exact FrameOnlyMod.refl s.mem Pout) (hz16_all 0 (by decide))
  obtain ⟨s18, ht17, hrip18, hr18, hfom18, hM1,  hP18, hz18⟩ := exec_pout_store (by decide) (by decide) (rip_norm hrip17) (fetch_windowInvNtt 3605) decodeInvNtt_514 (c := 1) (by decide) hPout_hi hPout_r_s hPout_w_s (by rw [hr17, hs16_regs, hr6]) hfom17 ((hz16_all 1 (by decide)).of_zmm_eq (hz17 1))
  obtain ⟨s19, ht18, hrip19, hr19, hfom19, hM2,  hP19, hz19⟩ := exec_pout_store (by decide) (by decide) (rip_norm hrip18) (fetch_windowInvNtt 3612) decodeInvNtt_515 (c := 2) (by decide) hPout_hi hPout_r_s hPout_w_s (by rw [hr18, hr17, hs16_regs, hr6]) hfom18 ((hz16_all 2 (by decide)).of_zmm_eq (by rw [hz18, hz17]))
  obtain ⟨s20, ht19, hrip20, hr20, hfom20, hM3,  hP20, hz20⟩ := exec_pout_store (by decide) (by decide) (rip_norm hrip19) (fetch_windowInvNtt 3619) decodeInvNtt_516 (c := 3) (by decide) hPout_hi hPout_r_s hPout_w_s (by rw [hr19, hr18, hr17, hs16_regs, hr6]) hfom19 ((hz16_all 3 (by decide)).of_zmm_eq (by rw [hz19, hz18, hz17]))
  obtain ⟨s21, ht20, hrip21, hr21, hfom21, hM4,  hP21, hz21⟩ := exec_pout_store (by decide) (by decide) (rip_norm hrip20) (fetch_windowInvNtt 3626) decodeInvNtt_517 (c := 4) (by decide) hPout_hi hPout_r_s hPout_w_s (by rw [hr20, hr19, hr18, hr17, hs16_regs, hr6]) hfom20 ((hz16_all 4 (by decide)).of_zmm_eq (by rw [hz20, hz19, hz18, hz17]))
  obtain ⟨s22, ht21, hrip22, hr22, hfom22, hM5,  hP22, hz22⟩ := exec_pout_store (by decide) (by decide) (rip_norm hrip21) (fetch_windowInvNtt 3633) decodeInvNtt_518 (c := 5) (by decide) hPout_hi hPout_r_s hPout_w_s (by rw [hr21, hr20, hr19, hr18, hr17, hs16_regs, hr6]) hfom21 ((hz16_all 5 (by decide)).of_zmm_eq (by rw [hz21, hz20, hz19, hz18, hz17]))
  obtain ⟨s23, ht22, hrip23, hr23, hfom23, hM6,  hP23, hz23⟩ := exec_pout_store (by decide) (by decide) (rip_norm hrip22) (fetch_windowInvNtt 3640) decodeInvNtt_519 (c := 6) (by decide) hPout_hi hPout_r_s hPout_w_s (by rw [hr22, hr21, hr20, hr19, hr18, hr17, hs16_regs, hr6]) hfom22 ((hz16_all 6 (by decide)).of_zmm_eq (by rw [hz22, hz21, hz20, hz19, hz18, hz17]))
  obtain ⟨s24, ht23, hrip24, hr24, hfom24, hM7,  hP24, hz24⟩ := exec_pout_store (by decide) (by decide) (rip_norm hrip23) (fetch_windowInvNtt 3647) decodeInvNtt_520 (c := 7) (by decide) hPout_hi hPout_r_s hPout_w_s (by rw [hr23, hr22, hr21, hr20, hr19, hr18, hr17, hs16_regs, hr6]) hfom23 ((hz16_all 7 (by decide)).of_zmm_eq (by rw [hz23, hz22, hz21, hz20, hz19, hz18, hz17]))
  have hs24_regs : s24.regs = s.regs := by rw [hr24, hr23, hr22, hr21, hr20, hr19, hr18, hr17, hs16_regs]
  have hs24_zmm : ∀ m, s24.zmm m = s16.zmm m := fun m => by rw [hz24, hz23, hz22, hz21, hz20, hz19, hz18, hz17]
  have hM24_lo : ∀ c < 8, MemChunk32 s24.mem Pout c (fun j => g (16 * c + j)) := by
    intro c hc
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hP24 0 (by decide) _ (hP23 0 (by decide) _ (hP22 0 (by decide) _ (hP21 0 (by decide) _ (hP20 0 (by decide) _ (hP19 0 (by decide) _ (hP18 0 (by decide) _ hM0))))))
    · exact hP24 1 (by decide) _ (hP23 1 (by decide) _ (hP22 1 (by decide) _ (hP21 1 (by decide) _ (hP20 1 (by decide) _ (hP19 1 (by decide) _ hM1)))))
    · exact hP24 2 (by decide) _ (hP23 2 (by decide) _ (hP22 2 (by decide) _ (hP21 2 (by decide) _ (hP20 2 (by decide) _ hM2))))
    · exact hP24 3 (by decide) _ (hP23 3 (by decide) _ (hP22 3 (by decide) _ (hP21 3 (by decide) _ hM3)))
    · exact hP24 4 (by decide) _ (hP23 4 (by decide) _ (hP22 4 (by decide) _ hM4))
    · exact hP24 5 (by decide) _ (hP23 5 (by decide) _ hM5)
    · exact hP24 6 (by decide) _ hM6
    · exact hM7
  obtain ⟨s25, ht24, hrip25, hr25, hfom25, hM8,  hP25, hz25⟩ := exec_pout_store (by decide) (by decide) (rip_norm hrip24) (fetch_windowInvNtt 3654) decodeInvNtt_521 (c := 8) (by decide) hPout_hi hPout_r_s hPout_w_s (by rw [hs24_regs, hr6]) hfom24 ((hz16_all 8 (by decide)).of_zmm_eq (hs24_zmm 8))
  obtain ⟨s26, ht25, hrip26, hr26, hfom26, hM9,  hP26, hz26⟩ := exec_pout_store (by decide) (by decide) (rip_norm hrip25) (fetch_windowInvNtt 3661) decodeInvNtt_522 (c := 9) (by decide) hPout_hi hPout_r_s hPout_w_s (by rw [hr25, hs24_regs, hr6]) hfom25 ((hz16_all 9 (by decide)).of_zmm_eq (by rw [hz25, hs24_zmm]))
  obtain ⟨s27, ht26, hrip27, hr27, hfom27, hM10, hP27, hz27⟩ := exec_pout_store (by decide) (by decide) (rip_norm hrip26) (fetch_windowInvNtt 3668) decodeInvNtt_523 (c := 10) (by decide) hPout_hi hPout_r_s hPout_w_s (by rw [hr26, hr25, hs24_regs, hr6]) hfom26 ((hz16_all 10 (by decide)).of_zmm_eq (by rw [hz26, hz25, hs24_zmm]))
  obtain ⟨s28, ht27, hrip28, hr28, hfom28, hM11, hP28, hz28⟩ := exec_pout_store (by decide) (by decide) (rip_norm hrip27) (fetch_windowInvNtt 3675) decodeInvNtt_524 (c := 11) (by decide) hPout_hi hPout_r_s hPout_w_s (by rw [hr27, hr26, hr25, hs24_regs, hr6]) hfom27 ((hz16_all 11 (by decide)).of_zmm_eq (by rw [hz27, hz26, hz25, hs24_zmm]))
  obtain ⟨s29, ht28, hrip29, hr29, hfom29, hM12, hP29, hz29⟩ := exec_pout_store (by decide) (by decide) (rip_norm hrip28) (fetch_windowInvNtt 3682) decodeInvNtt_525 (c := 12) (by decide) hPout_hi hPout_r_s hPout_w_s (by rw [hr28, hr27, hr26, hr25, hs24_regs, hr6]) hfom28 ((hz16_all 12 (by decide)).of_zmm_eq (by rw [hz28, hz27, hz26, hz25, hs24_zmm]))
  obtain ⟨s30, ht29, hrip30, hr30, hfom30, hM13, hP30, hz30⟩ := exec_pout_store (by decide) (by decide) (rip_norm hrip29) (fetch_windowInvNtt 3689) decodeInvNtt_526 (c := 13) (by decide) hPout_hi hPout_r_s hPout_w_s (by rw [hr29, hr28, hr27, hr26, hr25, hs24_regs, hr6]) hfom29 ((hz16_all 13 (by decide)).of_zmm_eq (by rw [hz29, hz28, hz27, hz26, hz25, hs24_zmm]))
  obtain ⟨s31, ht30, hrip31, hr31, hfom31, hM14, hP31, hz31⟩ := exec_pout_store (by decide) (by decide) (rip_norm hrip30) (fetch_windowInvNtt 3696) decodeInvNtt_527 (c := 14) (by decide) hPout_hi hPout_r_s hPout_w_s (by rw [hr30, hr29, hr28, hr27, hr26, hr25, hs24_regs, hr6]) hfom30 ((hz16_all 14 (by decide)).of_zmm_eq (by rw [hz30, hz29, hz28, hz27, hz26, hz25, hs24_zmm]))
  obtain ⟨s32, ht31, hrip32, hr32, hfom32, hM15, hP32, hz32⟩ := exec_pout_store (by decide) (by decide) (rip_norm hrip31) (fetch_windowInvNtt 3703) decodeInvNtt_528 (c := 15) (by decide) hPout_hi hPout_r_s hPout_w_s (by rw [hr31, hr30, hr29, hr28, hr27, hr26, hr25, hs24_regs, hr6]) hfom31 ((hz16_all 15 (by decide)).of_zmm_eq (by rw [hz31, hz30, hz29, hz28, hz27, hz26, hz25, hs24_zmm]))
  have hs32_regs : s32.regs = s.regs := by rw [hr32, hr31, hr30, hr29, hr28, hr27, hr26, hr25, hs24_regs]
  have hArr32 : MemArray32 s32.mem Pout g := by
    intro c hc
    by_cases hlt : c < 8
    · exact hP32 c (by omega) _ (hP31 c (by omega) _ (hP30 c (by omega) _ (hP29 c (by omega) _ (hP28 c (by omega) _ (hP27 c (by omega) _ (hP26 c (by omega) _ (hP25 c (by omega) _ (hM24_lo c hlt))))))))
    · rcases (show c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hP32 8 (by decide) _ (hP31 8 (by decide) _ (hP30 8 (by decide) _ (hP29 8 (by decide) _ (hP28 8 (by decide) _ (hP27 8 (by decide) _ (hP26 8 (by decide) _ hM8))))))
      · exact hP32 9 (by decide) _ (hP31 9 (by decide) _ (hP30 9 (by decide) _ (hP29 9 (by decide) _ (hP28 9 (by decide) _ (hP27 9 (by decide) _ hM9)))))
      · exact hP32 10 (by decide) _ (hP31 10 (by decide) _ (hP30 10 (by decide) _ (hP29 10 (by decide) _ (hP28 10 (by decide) _ hM10))))
      · exact hP32 11 (by decide) _ (hP31 11 (by decide) _ (hP30 11 (by decide) _ (hP29 11 (by decide) _ hM11)))
      · exact hP32 12 (by decide) _ (hP31 12 (by decide) _ (hP30 12 (by decide) _ hM12))
      · exact hP32 13 (by decide) _ (hP31 13 (by decide) _ hM13)
      · exact hP32 14 (by decide) _ hM14
      · exact hM15
  -- 529..532: mov rsp, rbp; pop rbp; vzeroupper; ret 0
  obtain ⟨s33, ht32, hrip33, hm33, _, hr33_4, hr33_ne, _⟩ := exec_mov64_rr (by decide) (by decide)
    (rip_norm hrip32) (fetch_windowInvNtt 3710) decodeInvNtt_529
  have hs33_r4 : s33.regs 4 = BitVec.ofNat 64 (SP - 8) := by rw [hr33_4, hs32_regs, hr5]
  have hs33_rbp_acc : s33.mem.accessible (SP - 8) 8 false = true := by
    rw [hm33, hfom32.1, hfom.1, accessible_writeLE]
    exact accessible_sub m0 hStk_r (by omega) (by omega)
  obtain ⟨s34, ht33, hrip34, hm34, _, hr34_4, hr34_5, hr34_ne, _⟩ := exec_pop_reg (by decide) (by decide)
    (rip_norm hrip33) (fetch_windowInvNtt 3713) decodeInvNtt_530 (by decide) hs33_r4 (by omega) hs33_rbp_acc
  have hs34_r4 : s34.regs 4 = BitVec.ofNat 64 SP := by rw [hr34_4, show SP - 8 + 8 = SP by omega]
  have hs34_r5 : s34.regs 5 = savedRbp := by
    rw [hr34_5, hm33, hfom32.readLE_outside (by omega), hfom.readLE_outside (by omega)]
    rw [readLE_writeLE_self, pow256_8', Nat.mod_eq_of_lt savedRbp.isLt]
    exact bv64_ofNat_toNat' savedRbp
  obtain ⟨s35, ht34, hrip35, hm35, hr35⟩ := exec_vzeroupper (by decide) (by decide)
    (rip_norm hrip34) (fetch_windowInvNtt 3714) decodeInvNtt_531
  have hs35_sp_r : s35.mem.accessible SP 8 false = true := by
    rw [hm35, hm34, hm33, hfom32.1, hfom.1, accessible_writeLE]
    exact accessible_sub m0 hStk_r (by omega) (by omega)
  have hs35_ra : s35.mem.readLE SP 8 = 0 := by
    rw [hm35, hm34, hm33, hfom32.readLE_outside (by omega), hfom.readLE_outside (by omega),
        readLE_writeLE_of_disjoint _ _ (by omega)]
    exact hra
  have ht35 := exec_ret0 (by decide) (by decide) (rip_norm hrip35) (fetch_windowInvNtt 3717) decodeInvNtt_532
    (by rw [hr35, hs34_r4]) hSP_hi hs35_sp_r hs35_ra
  let sF := (s35.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip (BitVec.ofNat 64 0)
  have hsF_mem : sF.mem = s32.mem := by
    show s35.mem = s32.mem; rw [hm35, hm34, hm33]
  refine ⟨sF, ?_, rfl, by rw [hsF_mem]; exact hArr32,
    by simp [sF, State.setRip, State.setReg],
    by
      change (if (5 : Nat) = 4 then BitVec.ofNat 64 (SP + 8) else s35.regs 5) = savedRbp
      simp only [show (5 : Nat) ≠ 4 by decide, ↓reduceIte, hr35, hs34_r5],
    fun r hr4' hr5' => by
      change (if r = 4 then BitVec.ofNat 64 (SP + 8) else s35.regs r) = s.regs r
      simp only [hr4', ↓reduceIte, hr35, hr34_ne r hr4' hr5', hr33_ne r hr4', hs32_regs],
    fun addr houtP houtS => by
      rw [hsF_mem, hfom32.2 addr houtP, hfom.2 addr (by omega), bytes_writeLE_outside _ (by omega)]⟩
  have hL1 := ht0.trans ht1 |>.trans ht2 |>.trans ht3 |>.trans ht4 |>.trans ht5 |>.trans ht6 |>.trans ht7
  have hL2 := ht8.trans ht9 |>.trans ht10 |>.trans ht11 |>.trans ht12 |>.trans ht13 |>.trans ht14 |>.trans ht15
  have hS1 := ht16.trans ht17 |>.trans ht18 |>.trans ht19 |>.trans ht20 |>.trans ht21 |>.trans ht22 |>.trans ht23
  have hS2 := ht24.trans ht25 |>.trans ht26 |>.trans ht27 |>.trans ht28 |>.trans ht29 |>.trans ht30 |>.trans ht31
  have hE  := ht32.trans ht33 |>.trans ht34 |>.trans ht35
  have hAll := hL1.trans hL2 |>.trans hS1 |>.trans hS2 |>.trans hE
  simpa only [invNttEpilogueTrace, List.cons_append, List.nil_append] using hAll

/-! ## Section 8: Headline Functional Correctness & Coupled Constant-Time Trace Theorems -/

/-- Exact 1,212-step architectural PC + memory-address observation trace of live-linked
    `mldsa_ntt_inverse_avx512`, determined purely by `(Pin, Pout, SP)` with zero dependence
    on any of the 256 input polynomial coefficients. -/
def invNttExpectedTrace (Pin Pout SP : Nat) : List StepObs :=
  let F := invNttFrame SP
  invNttPrologueTrace Pin SP ++
  invNttLoop1Trace F ++
  invNttLayer3Trace F ++
  invNttLayer2Trace F ++
  invNttLayer1Trace F ++
  invNttLayer0SetupTrace ++
  invNttLoop2Trace F ++
  invNttEpilogueTrace Pout SP

private theorem memArray32_of_coeff_eq {m : Memory} {P : Nat} {f : Nat → BitVec 32}
    (hf : ∀ i < 256, BitVec.ofNat 32 (m.readLE (P + 4 * i) 4) = f i) :
    MemArray32 m P f := by
  intro c hc j hj
  have h := congrArg BitVec.toNat (hf (16 * c + j) (by omega))
  have hlt : m.readLE (P + 4 * (16 * c + j)) 4 < 2 ^ 32 := by rw [← pow256_4']; exact readLE_lt _ _ _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, show P + 4 * (16 * c + j) = P + 64 * c + 4 * j by omega] at h
  exact h

private theorem coeff_eq_of_memArray32 {m : Memory} {P : Nat} {f : Nat → BitVec 32}
    (h : MemArray32 m P f) :
    ∀ i < 256, BitVec.ofNat 32 (m.readLE (P + 4 * i) 4) = f i := by
  intro i hi
  have hc := h (i / 16) (by omega) (i % 16) (by omega)
  dsimp only at hc
  rw [show P + 64 * (i / 16) + 4 * (i % 16) = P + 4 * i by omega,
      show 16 * (i / 16) + i % 16 = i by omega] at hc
  rw [hc]
  exact bv32_ofNat_toNat' (f i)

private theorem mldsa_ntt_inverse_avx512_exec
    (s0 : State) (Pin Pout SP : Nat) (f : Nat → BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 baseInvNtt)
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPin_hi : Pin + 1024 ≤ 2 ^ 47)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hSP_lo : 1160 ≤ SP)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPin_r : s0.mem.accessible Pin 1024 false = true)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hStk_r : s0.mem.accessible (SP - 1160) 1168 false = true)
    (hStk_w : s0.mem.accessible (SP - 1160) 1160 true = true)
    (hro : RodataLoaded s0.mem)
    (hStk_ro : SP ≤ roBase ∨ roBase + roLen ≤ SP - 1160)
    (hStk_Pin : SP ≤ Pin ∨ Pin + 1024 ≤ SP - 8)
    (hStk_Pout : SP + 8 ≤ Pout ∨ Pout + 1024 ≤ SP - 8)
    (hf : MemArray32 s0.mem Pin f)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ sF, ExecTo 1212 s0 sF (invNttExpectedTrace Pin Pout SP) ∧
      sF.rip = BitVec.ofNat 64 0 ∧
      MemArray32 sF.mem Pout (scalarInvNtt256 f) ∧
      sF.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ addr, (addr < Pout ∨ Pout + 1024 ≤ addr) → (addr < SP - 1160 ∨ SP ≤ addr) →
        sF.mem.bytes addr = s0.mem.bytes addr) ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), sF.regs r = s0.regs r) := by
  let F := invNttFrame SP
  let m1 := s0.mem.writeLE (SP - 8) 8 (s0.regs 5).toNat
  obtain ⟨hF_lo, hF_hi_sp, hF_al⟩ := invNttFrame_bounds SP hSP_lo
  have hF_hi : F + 1024 ≤ 2 ^ 47 := by omega
  have hF_r1 : m1.accessible F 1024 false = true := by
    rw [accessible_writeLE]; exact accessible_sub s0.mem hStk_r (by omega) (by omega)
  have hF_w1 : m1.accessible F 1024 true = true := by
    rw [accessible_writeLE]; exact accessible_sub s0.mem hStk_w (by omega) (by omega)
  have hro1 : RodataLoaded m1 := hro.of_write_disjoint (by omega)
  have hF_ro : F + 1024 ≤ roBase ∨ roBase + roLen ≤ F := by omega
  -- Stage 1: Prologue (44 steps)
  obtain ⟨sP, htP, hripP, hrP4, hrP5, hrP6, hrP0, hrPcs, hfomP, hArrP, hzP0, hzP1, hzP2, hzP3, hzP4, hzP5⟩ :=
    invNtt_prologue s0 Pin Pout SP f hrip hrdi hrsi hrsp hPin_hi hSP_lo hSP_hi hPin_r hStk_r hStk_w hro hStk_ro hStk_Pin hf
  -- Stage 2: Loop 1 (512 steps: layers 7, 6, 5, 4)
  obtain ⟨s1, ht1, hrip1, hr1_ne, hfom1, hArr1, hz1_0, hz1_1⟩ :=
    invNtt_loop1 sP m1 F f hF_hi hF_al hF_r1 hF_w1 hro1 hF_ro hripP hrP4 hrP0 hfomP hArrP hzP0 hzP1 hzP2 hzP3 hzP4 hzP5
  -- Stage 3: Layer 3 (120 steps)
  obtain ⟨s2, ht2, hrip2, hr2, hfom2, hArr2, hz2_0, hz2_1⟩ :=
    invNtt_layer3 s1 m1 F f hF_hi hF_al hF_r1 hF_w1 hro1 hF_ro hrip1 (by rw [hr1_ne 4 (by decide), hrP4]) hfom1 hArr1 hz1_0 hz1_1
  -- Stage 4: Layer 2 (116 steps)
  obtain ⟨s3, ht3, hrip3, hr3, hfom3, hArr3, hz3_2, hz3_3, hz3_4, hz3_5, hz3_0, hz3_1⟩ :=
    invNtt_layer2 s2 m1 F f hF_hi hF_al hF_r1 hF_w1 hro1 hF_ro hrip2 (by rw [hr2, hr1_ne 4 (by decide), hrP4]) hfom2 hArr2 hz2_0 hz2_1
  -- Stage 5: Layer 1 (112 steps)
  obtain ⟨s4, ht4, hrip4, hr4, hfom4, hArr4, hz4_0, hz4_1⟩ :=
    invNtt_layer1 s3 m1 F f hF_hi hF_al hF_r1 hF_w1 hro1 hF_ro hrip3 (by rw [hr3, hr2, hr1_ne 4 (by decide), hrP4]) hfom3 hArr3 hz3_2 hz3_3 hz3_4 hz3_5 hz3_0 hz3_1
  -- Stage 6a: Layer 0 setup (8 steps)
  obtain ⟨s5, ht5, hrip5, hm5, hr5_0, hr5_ne, hz5_0, hz5_1, hz5_2, hz5_3, hz5_4, hz5_5, hz5_6, hz5_7⟩ :=
    invNtt_layer0_setup s4 m1 F hro1 hF_ro hrip4 hfom4 hz4_0 hz4_1
  -- Stage 6b: Loop 2 (264 steps: layer 0 + scaling + canonicalization)
  obtain ⟨s6, ht6, hrip6, hr6_ne, hfom6, hArr6⟩ :=
    invNtt_loop2 s5 m1 F f hF_hi hF_al hF_r1 hF_w1 hrip5
      (by rw [hr5_ne 4 (by decide), hr4, hr3, hr2, hr1_ne 4 (by decide), hrP4])
      hr5_0 (by rw [hm5]; exact hfom4) (by rw [hm5]; exact hArr4)
      hz5_0 hz5_1 hz5_2 hz5_3 hz5_4 hz5_5 hz5_6 hz5_7
  have hs6_ne0 : ∀ r, r ≠ 0 → s6.regs r = sP.regs r := fun r hr => by
    rw [hr6_ne r hr, hr5_ne r hr, hr4, hr3, hr2, hr1_ne r hr]
  -- Stage 7: Copy-out + Epilogue (36 steps)
  obtain ⟨sF, ht7, hripF, hArrF, hrF4, hrF5, hrF_ne, hMemF⟩ :=
    invNtt_epilogue s6 s0.mem Pout SP (scalarInvNtt256 f) (s0.regs 5)
      hSP_lo hSP_hi hPout_hi hPout_r hPout_w hStk_r hStk_Pout hra
      hrip6 (by rw [hs6_ne0 4 (by decide), hrP4]) (by rw [hs6_ne0 5 (by decide), hrP5])
      (by rw [hs6_ne0 6 (by decide), hrP6]) hfom6 hArr6
  refine ⟨sF, ?_, hripF, hArrF, hrF4, hMemF, ?_⟩
  · have hAll := htP.trans ht1 |>.trans ht2 |>.trans ht3 |>.trans ht4 |>.trans ht5 |>.trans ht6 |>.trans ht7
    simpa only [invNttExpectedTrace, List.append_assoc] using hAll
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hrF_ne 3 (by decide) (by decide), hs6_ne0 3 (by decide)]; exact hrPcs 3 (by decide)
    · exact hrF5
    · rw [hrF_ne 12 (by decide) (by decide), hs6_ne0 12 (by decide)]; exact hrPcs 12 (by decide)
    · rw [hrF_ne 13 (by decide) (by decide), hs6_ne0 13 (by decide)]; exact hrPcs 13 (by decide)
    · rw [hrF_ne 14 (by decide) (by decide), hs6_ne0 14 (by decide)]; exact hrPcs 14 (by decide)
    · rw [hrF_ne 15 (by decide) (by decide), hs6_ne0 15 (by decide)]; exact hrPcs 15 (by decide)

/-- **Headline binary correctness theorem for live-linked `mldsa_ntt_inverse_avx512`
    (3,718 bytes at `0x203fb0`, 533 static instructions, 1,212 dynamic instructions):**
    for any 256-coefficient polynomial `f` at `Pin` (including in-place `Pin = Pout`),
    running `program.run 1213 s0` returns cleanly with `Pout` holding the exact
    8-layer inverse ML-DSA NTT `scalarInvNtt256 f`, preserving all callee-saved registers
    and all memory outside `[Pout, Pout + 1024)` and the local stack frame `[SP - 1160, SP)`. -/
theorem mldsa_ntt_inverse_avx512_correct
    (s0 : State) (Pin Pout SP : Nat) (f : Nat → BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 baseInvNtt)
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPin_hi : Pin + 1024 ≤ 2 ^ 47)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hSP_lo : 1160 ≤ SP)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPin_r : s0.mem.accessible Pin 1024 false = true)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hStk_r : s0.mem.accessible (SP - 1160) 1168 false = true)
    (hStk_w : s0.mem.accessible (SP - 1160) 1160 true = true)
    (hro : RodataLoaded s0.mem)
    (hStk_ro : SP ≤ roBase ∨ roBase + roLen ≤ SP - 1160)
    (hStk_Pin : SP ≤ Pin ∨ Pin + 1024 ≤ SP - 8)
    (hStk_Pout : SP + 8 ≤ Pout ∨ Pout + 1024 ≤ SP - 8)
    (hf : ∀ i < 256, BitVec.ofNat 32 (s0.mem.readLE (Pin + 4 * i) 4) = f i)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ sF, program.run 1213 s0 = .ok (.returned sF) ∧
      (∀ i < 256, BitVec.ofNat 32 (sF.mem.readLE (Pout + 4 * i) 4) = scalarInvNtt256 f i) ∧
      sF.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ addr, (addr < Pout ∨ Pout + 1024 ≤ addr) → (addr < SP - 1160 ∨ SP ≤ addr) →
        sF.mem.bytes addr = s0.mem.bytes addr) ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), sF.regs r = s0.regs r) := by
  obtain ⟨sF, hex, hripF, hArrF, hrF4, hMemF, hcs⟩ :=
    mldsa_ntt_inverse_avx512_exec s0 Pin Pout SP f hrip hrdi hrsi hrsp
      hPin_hi hPout_hi hSP_lo hSP_hi hPin_r hPout_r hPout_w hStk_r hStk_w
      hro hStk_ro hStk_Pin hStk_Pout (memArray32_of_coeff_eq hf) hra
  exact ⟨sF, hex.finish_run hripF, coeff_eq_of_memArray32 hArrF, hrF4, hMemF, hcs⟩

/-- **Headline constant-time trace theorem for live-linked `mldsa_ntt_inverse_avx512`:**
    coupled directly with live `Janus.Amd64.exec` / `execTrace` and `eaNat`, the full
    1,212-step PC + memory-address observation trace equals `invNttExpectedTrace Pin Pout SP`,
    independent of all 256 input polynomial coefficients. -/
theorem mldsa_ntt_inverse_avx512_ct_trace
    (s0 : State) (Pin Pout SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 baseInvNtt)
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPin_hi : Pin + 1024 ≤ 2 ^ 47)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hSP_lo : 1160 ≤ SP)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPin_r : s0.mem.accessible Pin 1024 false = true)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hStk_r : s0.mem.accessible (SP - 1160) 1168 false = true)
    (hStk_w : s0.mem.accessible (SP - 1160) 1160 true = true)
    (hro : RodataLoaded s0.mem)
    (hStk_ro : SP ≤ roBase ∨ roBase + roLen ≤ SP - 1160)
    (hStk_Pin : SP ≤ Pin ∨ Pin + 1024 ≤ SP - 8)
    (hStk_Pout : SP + 8 ≤ Pout ∨ Pout + 1024 ≤ SP - 8)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ sF, execTrace 1212 s0 = some (sF, invNttExpectedTrace Pin Pout SP) := by
  let f : Nat → BitVec 32 := fun i => BitVec.ofNat 32 (s0.mem.readLE (Pin + 4 * i) 4)
  obtain ⟨sF, hex, _⟩ :=
    mldsa_ntt_inverse_avx512_exec s0 Pin Pout SP f hrip hrdi hrsi hrsp
      hPin_hi hPout_hi hSP_lo hSP_hi hPin_r hPout_r hPout_w hStk_r hStk_w
      hro hStk_ro hStk_Pin hStk_Pout (memArray32_of_coeff_eq (fun _ _ => rfl)) hra
  exact ⟨sF, hex.finish_trace⟩

end MldsaAvx512X86



