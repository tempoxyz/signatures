/-
Byte-exact verification of the ELF `.rodata` section (`0x200180..0x202d80`, 11,264 bytes)
against the pure FIPS 204 ML-DSA twiddle definitions in `MldsaAvx512X86.Spec`.

Every constant read by both forward NTT variants and `mldsa_ntt_inverse_avx512`
is proved to match its mathematical specification directly from the 22 byte-verified
`.rodata` chunks `roBytes_0 .. roBytes_21` in `Code.lean` via `decide +kernel`.
-/
import MldsaAvx512X86.Code
import MldsaAvx512X86.Spec
import MldsaAvx512X86.Lanes
import MldsaAvx512X86.EvexStep
import Janus.Arm64.MemoryLemmas

namespace MldsaAvx512X86
open Janus.Amd64
open Janus.Arm64 (elem)
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1024

/-- Index into the 22 × 512-byte `.rodata` chunks from `Code.lean`. -/
def roChunk : Nat → List Nat
  | 0  => roBytes_0  | 1  => roBytes_1  | 2  => roBytes_2  | 3  => roBytes_3
  | 4  => roBytes_4  | 5  => roBytes_5  | 6  => roBytes_6  | 7  => roBytes_7
  | 8  => roBytes_8  | 9  => roBytes_9  | 10 => roBytes_10 | 11 => roBytes_11
  | 12 => roBytes_12 | 13 => roBytes_13 | 14 => roBytes_14 | 15 => roBytes_15
  | 16 => roBytes_16 | 17 => roBytes_17 | 18 => roBytes_18 | 19 => roBytes_19
  | 20 => roBytes_20 | 21 => roBytes_21
  | _  => []

/-- Byte `i` of the ELF `.rodata` section (`0 ≤ i < roLen = 11264`). -/
def roByteAt (i : Nat) : Nat := (roChunk (i / 512)).getD (i % 512) 0

/-- 4-byte little-endian read from `.rodata` at byte offset `off`. -/
def roReadLE4 (off : Nat) : Nat :=
  roByteAt off + 256 * (roByteAt (off + 1) + 256 * (roByteAt (off + 2) + 256 * roByteAt (off + 3)))

/-- 8-byte little-endian read from `.rodata` at byte offset `off`. -/
def roReadLE8 (off : Nat) : Nat :=
  roReadLE4 off + 2 ^ 32 * roReadLE4 (off + 4)

/-- Hypothesis that the ELF `.rodata` section (`0x200180..0x202d80`) is loaded
    byte-for-byte into `m` with read permission. -/
def RodataLoaded (m : Memory) : Prop :=
  m.accessible roBase roLen false = true ∧
  ∀ i < roLen, (m.bytes (roBase + i)).toNat = roByteAt i

theorem RodataLoaded.of_write_disjoint {m : Memory} {a n v : Nat}
    (hro : RodataLoaded m) (hdisj : a + n ≤ roBase ∨ roBase + roLen ≤ a) :
    RodataLoaded (m.writeLE a n v) := by
  refine ⟨?_, ?_⟩
  · rw [accessible_writeLE]; exact hro.1
  · intro i hi
    rw [bytes_writeLE_outside _ (by omega)]
    exact hro.2 i hi

theorem accessible_sub (m : Memory) {base len addr n : Nat} {w : Bool}
    (h : m.accessible base len w = true) (hlo : base ≤ addr) (hhi : addr + n ≤ base + len) :
    m.accessible addr n w = true := by
  unfold Janus.Arm64.Memory.accessible at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨?_, ?_⟩
  · obtain ⟨r, hr, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := h.1
    exact ⟨r, hr, ⟨⟨by omega, by omega⟩, h3⟩, h4⟩
  · rcases h.2 with hw | hall
    · exact Or.inl hw
    · refine Or.inr (fun r hr => ?_)
      rcases hall r hr with (hw | h1) | h2
      · exact Or.inl (Or.inl hw)
      · exact Or.inl (Or.inr (by omega))
      · exact Or.inr (by omega)

theorem RodataLoaded.accessible {m : Memory} (hro : RodataLoaded m) {off n : Nat}
    (h : off + n ≤ roLen) :
    m.accessible (roBase + off) n false = true :=
  accessible_sub m hro.1 (Nat.le_add_right _ _) (by omega)

theorem RodataLoaded.readLE4 {m : Memory} (hro : RodataLoaded m) {off : Nat}
    (h : off + 4 ≤ roLen) :
    m.readLE (roBase + off) 4 = roReadLE4 off := by
  simp only [readLE_succ, readLE_zero, Nat.mul_zero, Nat.add_zero, roReadLE4]
  have h0 := hro.2 off (by omega)
  have h1 := hro.2 (off + 1) (by omega)
  have h2 := hro.2 (off + 2) (by omega)
  have h3 := hro.2 (off + 3) (by omega)
  rw [show roBase + off + 1 = roBase + (off + 1) by omega,
      show roBase + (off + 1) + 1 = roBase + (off + 2) by omega,
      show roBase + (off + 2) + 1 = roBase + (off + 3) by omega]
  rw [h0, h1, h2, h3]

theorem RodataLoaded.readLE8 {m : Memory} (hro : RodataLoaded m) {off : Nat}
    (h : off + 8 ≤ roLen) :
    m.readLE (roBase + off) 8 = roReadLE8 off := by
  rw [readLE_eight, show roBase + off + 4 = roBase + (off + 4) by omega,
      hro.readLE4 (by omega), hro.readLE4 (by omega), roReadLE8]

theorem RodataLoaded.readLE64_elem32 {m : Memory} (hro : RodataLoaded m) {off j : Nat}
    (h : off + 64 ≤ roLen) (hj : j < 16) :
    elem (m.readLE (roBase + off) 64 % 2 ^ 512) 32 j = roReadLE4 (off + 4 * j) := by
  have hlt64 : m.readLE (roBase + off) 64 < 2 ^ 512 := by
    rw [← pow256_64']; exact readLE_lt _ _ _
  rw [Nat.mod_eq_of_lt hlt64, elem32_readLE64 _ _ hj,
      show roBase + off + 4 * j = roBase + (off + 4 * j) by omega]
  exact hro.readLE4 (by omega)

theorem RodataLoaded.readLE64_elem64 {m : Memory} (hro : RodataLoaded m) {off k : Nat}
    (h : off + 64 ≤ roLen) (hk : k < 8) :
    elem (m.readLE (roBase + off) 64 % 2 ^ 512) 64 k = roReadLE8 (off + 8 * k) := by
  have hlt64 : m.readLE (roBase + off) 64 < 2 ^ 512 := by
    rw [← pow256_64']; exact readLE_lt _ _ _
  rw [Nat.mod_eq_of_lt hlt64, elem64_readLE64 _ _ hk,
      show roBase + off + 8 * k = roBase + (off + 8 * k) by omega]
  exact hro.readLE8 (by omega)

theorem RodataLoaded.bcast32_zmm32 {m : Memory} (hro : RodataLoaded m) {off : Nat}
    (h : off + 4 ≤ roLen) {v : BitVec 32}
    (hv : BitVec.ofNat 32 (roReadLE4 off) = v) :
    ∀ j < 16, elem (ExecEVEX.repl 32 512 (m.readLE (roBase + off) 4 % 2 ^ 32) % 2 ^ 512) 32 j = v.toNat := by
  intro j hj
  have hlt : m.readLE (roBase + off) 4 < 2 ^ 32 := by rw [← pow256_4']; exact readLE_lt _ _ _
  rw [Nat.mod_eq_of_lt hlt, hro.readLE4 h]
  have hmod : roReadLE4 off % 2 ^ 32 = v.toNat := by
    have := congrArg BitVec.toNat hv
    simpa [BitVec.toNat_ofNat] using this
  have hlt' : roReadLE4 off < 2 ^ 32 := by rw [← hro.readLE4 h]; exact hlt
  rw [Nat.mod_eq_of_lt hlt'] at hmod
  rw [elem32_mod512 _ hj]
  dsimp only [ExecEVEX.repl]
  rw [elem_ofElems (by decide) hj (fun _ => roReadLE4 off), Nat.mod_eq_of_lt hlt', hmod]

theorem RodataLoaded.bcast64_zmmEven32 {m : Memory} (hro : RodataLoaded m) {off : Nat}
    (h : off + 8 ≤ roLen) {v : BitVec 32}
    (hv : BitVec.ofNat 32 (roReadLE4 off) = v) :
    ∀ k < 8, elem (ExecEVEX.repl 64 512 (m.readLE (roBase + off) 8 % 2 ^ 64) % 2 ^ 512) 32 (2 * k) = v.toNat := by
  intro k hk
  have hlt8 : m.readLE (roBase + off) 8 < 2 ^ 64 := by rw [← pow256_8']; exact readLE_lt _ _ _
  have hlt4 : m.readLE (roBase + off) 4 < 2 ^ 32 := by rw [← pow256_4']; exact readLE_lt _ _ _
  rw [Nat.mod_eq_of_lt hlt8, elem32_mod512 _ (by omega),
      elem32_even_repl64 _ hk, hro.readLE8 h, roReadLE8,
      Nat.add_mul_mod_self_left, ← hro.readLE4 (by omega), Nat.mod_eq_of_lt hlt4, hro.readLE4 (by omega)]
  have := congrArg BitVec.toNat hv
  simp only [BitVec.toNat_ofNat] at this
  rw [← hro.readLE4 (by omega), Nat.mod_eq_of_lt hlt4, hro.readLE4 (by omega)] at this
  exact this

theorem RodataLoaded.bcast64_hi32mask {m : Memory} (hro : RodataLoaded m) {off : Nat}
    (h : off + 8 ≤ roLen)
    (hv : roReadLE8 off = 0xFFFFFFFF00000000) :
    ∀ j < 16, elem (ExecEVEX.repl 64 512 (m.readLE (roBase + off) 8 % 2 ^ 64) % 2 ^ 512) 32 j =
      if j % 2 = 0 then 0 else 0xFFFFFFFF := by
  intro j hj
  have hlt8 : m.readLE (roBase + off) 8 < 2 ^ 64 := by rw [← pow256_8']; exact readLE_lt _ _ _
  rw [Nat.mod_eq_of_lt hlt8, hro.readLE8 h, hv, elem32_mod512 _ hj]
  have hj2 : 2 * (j / 2) + j % 2 = j := by omega
  have h1 := elem32_elem64 (ExecEVEX.repl 64 512 0xFFFFFFFF00000000) (j / 2) (j % 2) (by omega)
  rw [hj2] at h1
  rw [← h1, elem64_repl64 _ (by omega)]
  rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with h0 | h1
  · simp [h0, elem]
  · simp [h1, elem]

/-! ## Short-table lane-to-block mappings (matching `ml-dsa/src/ntt/avx512.rs`) -/

def fwdZ4Blk (l : Nat) : Nat := if l < 8 then 0 else 1
def fwdZ5Blk (l : Nat) : Nat := match l / 4 with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
def fwdZ6Blk (l : Nat) : Nat :=
  match l / 2 with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 6 | _ => 7
def fwdZ7Blk (l : Nat) : Nat :=
  match l with
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
  | 4 => 8 | 5 => 10 | 6 => 9 | 7 => 11
  | 8 => 4 | 9 => 6 | 10 => 5 | 11 => 7
  | 12 => 12 | 13 => 14 | 14 => 13 | _ => 15

def invZ4Blk (l : Nat) : Nat := if (l / 4) % 2 = 0 then 0 else 1
def invZ5Blk (l : Nat) : Nat := l / 4
def invZ6Blk (l : Nat) : Nat :=
  match l / 2 with | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 5 | 4 => 2 | 5 => 6 | 6 => 3 | _ => 7
def invZ7Blk (l : Nat) : Nat :=
  match l with
  | 0 => 0 | 1 => 1 | 2 => 8 | 3 => 9
  | 4 => 2 | 5 => 3 | 6 => 10 | 7 => 11
  | 8 => 4 | 9 => 5 | 10 => 12 | 11 => 13
  | 12 => 6 | 13 => 7 | 14 => 14 | _ => 15

/-- Forward unshuffle `vpermt2d` index tables (`0x200400`, `0x200440`). -/
def fwdPermt2dLo (j : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ([0,16,2,18,1,17,3,19,8,24,10,26,9,25,11,27].getD j 0)

def fwdPermt2dHi (j : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ([4,20,6,22,5,21,7,23,12,28,14,30,13,29,15,31].getD j 0)

/-- Inverse short-pair `vpermt2d` / `vpermt2q` index tables (`0x200240..0x200300`). -/
def invPermt2dLo (j : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ([0,16,2,18,4,20,6,22,8,24,10,26,12,28,14,30].getD j 0)

def invPermt2dHi (j : Nat) : BitVec 32 :=
  BitVec.ofNat 32 ([1,17,3,19,5,21,7,23,9,25,11,27,13,29,15,31].getD j 0)

def invPermt2qLo (k : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ([0,8,4,12,1,9,5,13].getD k 0)

def invPermt2qHi (k : Nat) : BitVec 64 :=
  BitVec.ofNat 64 ([2,10,6,14,3,11,7,15].getD k 0)

/-! ## `decide +kernel` byte-exact `.rodata` verification theorems -/

theorem ro_half23 : BitVec.ofNat 32 (roReadLE4 8) = half23 := by decide +kernel
theorem ro_negQ32 : BitVec.ofNat 32 (roReadLE4 60) = negQ32 := by decide +kernel
theorem ro_posQ32 : BitVec.ofNat 32 (roReadLE4 80) = posQ32 := by decide +kernel
theorem ro_hi32mask : roReadLE8 880 = 0xFFFFFFFF00000000 := by decide +kernel

-- Forward scalar zetas 1..3 and their bars
theorem ro_z1  : BitVec.ofNat 32 (roReadLE4 4) = mlDsaZetaStd 1 := by decide +kernel
theorem ro_z2  : BitVec.ofNat 32 (roReadLE4 36) = mlDsaZetaStd 2 := by decide +kernel
theorem ro_z3  : BitVec.ofNat 32 (roReadLE4 24) = mlDsaZetaStd 3 := by decide +kernel
theorem ro_zb1 : BitVec.ofNat 32 (roReadLE4 784) = mlDsaZetaBar 1 := by decide +kernel
theorem ro_zb2 : BitVec.ofNat 32 (roReadLE4 792) = mlDsaZetaBar 2 := by decide +kernel
theorem ro_zb3 : BitVec.ofNat 32 (roReadLE4 864) = mlDsaZetaBar 3 := by decide +kernel

-- Inverse scaling constants
theorem ro_scaling_last     : BitVec.ofNat 32 (roReadLE4 32) = mlDsaScalingLast := by decide +kernel
theorem ro_scaling_last_b   : BitVec.ofNat 32 (roReadLE4 824) = mlDsaScalingLastBar := by decide +kernel
theorem ro_scaling_scale    : BitVec.ofNat 32 (roReadLE4 68) = mlDsaScalingScale := by decide +kernel
theorem ro_scaling_scale_b  : BitVec.ofNat 32 (roReadLE4 832) = mlDsaScalingScaleBar := by decide +kernel

-- Inverse negative scalar zetas 2..15 and their bars
theorem ro_nz2  : BitVec.ofNat 32 (roReadLE4 64) = mlDsaNegZetaStd 2 := by decide +kernel
theorem ro_nz3  : BitVec.ofNat 32 (roReadLE4 20) = mlDsaNegZetaStd 3 := by decide +kernel
theorem ro_nz4  : BitVec.ofNat 32 (roReadLE4 44) = mlDsaNegZetaStd 4 := by decide +kernel
theorem ro_nz5  : BitVec.ofNat 32 (roReadLE4 76) = mlDsaNegZetaStd 5 := by decide +kernel
theorem ro_nz6  : BitVec.ofNat 32 (roReadLE4 28) = mlDsaNegZetaStd 6 := by decide +kernel
theorem ro_nz7  : BitVec.ofNat 32 (roReadLE4 84) = mlDsaNegZetaStd 7 := by decide +kernel
theorem ro_nz8  : BitVec.ofNat 32 (roReadLE4 72) = mlDsaNegZetaStd 8 := by decide +kernel
theorem ro_nz9  : BitVec.ofNat 32 (roReadLE4 52) = mlDsaNegZetaStd 9 := by decide +kernel
theorem ro_nz10 : BitVec.ofNat 32 (roReadLE4 16) = mlDsaNegZetaStd 10 := by decide +kernel
theorem ro_nz11 : BitVec.ofNat 32 (roReadLE4 40) = mlDsaNegZetaStd 11 := by decide +kernel
theorem ro_nz12 : BitVec.ofNat 32 (roReadLE4 12) = mlDsaNegZetaStd 12 := by decide +kernel
theorem ro_nz13 : BitVec.ofNat 32 (roReadLE4 56) = mlDsaNegZetaStd 13 := by decide +kernel
theorem ro_nz14 : BitVec.ofNat 32 (roReadLE4 0)  = mlDsaNegZetaStd 14 := by decide +kernel
theorem ro_nz15 : BitVec.ofNat 32 (roReadLE4 48) = mlDsaNegZetaStd 15 := by decide +kernel

theorem ro_nzb2  : BitVec.ofNat 32 (roReadLE4 912) = mlDsaNegZetaBar 2 := by decide +kernel
theorem ro_nzb3  : BitVec.ofNat 32 (roReadLE4 840) = mlDsaNegZetaBar 3 := by decide +kernel
theorem ro_nzb4  : BitVec.ofNat 32 (roReadLE4 896) = mlDsaNegZetaBar 4 := by decide +kernel
theorem ro_nzb5  : BitVec.ofNat 32 (roReadLE4 808) = mlDsaNegZetaBar 5 := by decide +kernel
theorem ro_nzb6  : BitVec.ofNat 32 (roReadLE4 856) = mlDsaNegZetaBar 6 := by decide +kernel
theorem ro_nzb7  : BitVec.ofNat 32 (roReadLE4 888) = mlDsaNegZetaBar 7 := by decide +kernel
theorem ro_nzb8  : BitVec.ofNat 32 (roReadLE4 848) = mlDsaNegZetaBar 8 := by decide +kernel
theorem ro_nzb9  : BitVec.ofNat 32 (roReadLE4 800) = mlDsaNegZetaBar 9 := by decide +kernel
theorem ro_nzb10 : BitVec.ofNat 32 (roReadLE4 768) = mlDsaNegZetaBar 10 := by decide +kernel
theorem ro_nzb11 : BitVec.ofNat 32 (roReadLE4 776) = mlDsaNegZetaBar 11 := by decide +kernel
theorem ro_nzb12 : BitVec.ofNat 32 (roReadLE4 872) = mlDsaNegZetaBar 12 := by decide +kernel
theorem ro_nzb13 : BitVec.ofNat 32 (roReadLE4 920) = mlDsaNegZetaBar 13 := by decide +kernel
theorem ro_nzb14 : BitVec.ofNat 32 (roReadLE4 816) = mlDsaNegZetaBar 14 := by decide +kernel
theorem ro_nzb15 : BitVec.ofNat 32 (roReadLE4 904) = mlDsaNegZetaBar 15 := by decide +kernel

-- Permute index tables
theorem ro_fwdPermt2dLo : ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (640 + 4 * j)) = fwdPermt2dLo j := by decide +kernel
theorem ro_fwdPermt2dHi : ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (704 + 4 * j)) = fwdPermt2dHi j := by decide +kernel
theorem ro_unredPermt2dLo : ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (512 + 4 * j)) = fwdPermt2dLo j := by decide +kernel
theorem ro_unredPermt2dHi : ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (576 + 4 * j)) = fwdPermt2dHi j := by decide +kernel
theorem ro_invPermt2dLo : ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (192 + 4 * j)) = invPermt2dLo j := by decide +kernel
theorem ro_invPermt2dHi : ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (256 + 4 * j)) = invPermt2dHi j := by decide +kernel
theorem ro_invPermt2qLo : ∀ k < 8, BitVec.ofNat 64 (roReadLE8 (320 + 8 * k)) = invPermt2qLo k := by decide +kernel
theorem ro_invPermt2qHi : ∀ k < 8, BitVec.ofNat 64 (roReadLE8 (384 + 8 * k)) = invPermt2qHi k := by decide +kernel

-- ZETAS_STD[4..15] and ZETAS_BAR[4..15] used in forward NTT Pass 2
theorem ro_zetas_std_4_15 :
    ∀ k < 12, BitVec.ofNat 32 (roReadLE4 (1008 + 4 * k)) = mlDsaZetaStd (4 + k) := by decide +kernel

theorem ro_zetas_bar_4_15 :
    ∀ k < 12, BitVec.ofNat 32 (roReadLE4 (2032 + 4 * k)) = mlDsaZetaBar (4 + k) := by decide +kernel

-- FWD_SHORT 8 tables (each 8 pairs × 16 lanes = 128 entries)
theorem ro_fwd_z4 :
    ∀ p < 8, ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (3040 + 64 * p + 4 * j)) =
      mlDsaZetaStd (16 + 2 * p + fwdZ4Blk j) := by decide +kernel

theorem ro_fwd_z4q :
    ∀ p < 8, ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (3552 + 64 * p + 4 * j)) =
      mlDsaZetaBar (16 + 2 * p + fwdZ4Blk j) := by decide +kernel

theorem ro_fwd_z5 :
    ∀ p < 8, ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (4064 + 64 * p + 4 * j)) =
      mlDsaZetaStd (32 + 4 * p + fwdZ5Blk j) := by decide +kernel

theorem ro_fwd_z5q :
    ∀ p < 8, ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (4576 + 64 * p + 4 * j)) =
      mlDsaZetaBar (32 + 4 * p + fwdZ5Blk j) := by decide +kernel

theorem ro_fwd_z6 :
    ∀ p < 8, ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (5088 + 64 * p + 4 * j)) =
      mlDsaZetaStd (64 + 8 * p + fwdZ6Blk j) := by decide +kernel

theorem ro_fwd_z6q :
    ∀ p < 8, ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (5600 + 64 * p + 4 * j)) =
      mlDsaZetaBar (64 + 8 * p + fwdZ6Blk j) := by decide +kernel

theorem ro_fwd_z7 :
    ∀ p < 8, ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (6112 + 64 * p + 4 * j)) =
      mlDsaZetaStd (128 + 16 * p + fwdZ7Blk j) := by decide +kernel

theorem ro_fwd_z7q :
    ∀ p < 8, ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (6624 + 64 * p + 4 * j)) =
      mlDsaZetaBar (128 + 16 * p + fwdZ7Blk j) := by decide +kernel

-- INV_SHORT 8 tables (each 8 pairs × 16 lanes = 128 entries)
theorem ro_inv_z4 :
    ∀ p < 8, ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (7168 + 64 * p + 4 * j)) =
      mlDsaNegZetaStd (31 - (2 * p + invZ4Blk j)) := by decide +kernel

theorem ro_inv_z4q :
    ∀ p < 8, ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (7680 + 64 * p + 4 * j)) =
      mlDsaNegZetaBar (31 - (2 * p + invZ4Blk j)) := by decide +kernel

theorem ro_inv_z5 :
    ∀ p < 8, ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (8192 + 64 * p + 4 * j)) =
      mlDsaNegZetaStd (63 - (4 * p + invZ5Blk j)) := by decide +kernel

theorem ro_inv_z5q :
    ∀ p < 8, ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (8704 + 64 * p + 4 * j)) =
      mlDsaNegZetaBar (63 - (4 * p + invZ5Blk j)) := by decide +kernel

theorem ro_inv_z6 :
    ∀ p < 8, ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (9216 + 64 * p + 4 * j)) =
      mlDsaNegZetaStd (127 - (8 * p + invZ6Blk j)) := by decide +kernel

theorem ro_inv_z6q :
    ∀ p < 8, ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (9728 + 64 * p + 4 * j)) =
      mlDsaNegZetaBar (127 - (8 * p + invZ6Blk j)) := by decide +kernel

theorem ro_inv_z7 :
    ∀ p < 8, ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (10240 + 64 * p + 4 * j)) =
      mlDsaNegZetaStd (255 - (16 * p + invZ7Blk j)) := by decide +kernel

theorem ro_inv_z7q :
    ∀ p < 8, ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (10752 + 64 * p + 4 * j)) =
      mlDsaNegZetaBar (255 - (16 * p + invZ7Blk j)) := by decide +kernel

end MldsaAvx512X86
