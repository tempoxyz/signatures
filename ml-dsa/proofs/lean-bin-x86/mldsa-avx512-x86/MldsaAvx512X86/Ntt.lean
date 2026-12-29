/-
Binary-level functional correctness and coupled live `execTrace` constant-time non-interference
proofs for live-linked `mldsa_ntt_avx512` (full 8-layer 256-coefficient AVX-512F forward
NTT ELF binary: 5-byte JMP trampoline at `0x203ef0` to `ntt_ptr` at `0x204f60`, 1,838 bytes,
270 static instructions, 1,021 dynamic instructions).
-/
import MldsaAvx512X86.Code
import MldsaAvx512X86.DecodesNtt
import MldsaAvx512X86.Decodes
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

/-! ## Named scalar forward-NTT layers and slice/chunk algebra -/

def fwdL0 (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarFwdLayer 128 (fun b => mlDsaZetaStd (1 + b))   (fun b => mlDsaZetaBar (1 + b))   f
def fwdL1 (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarFwdLayer 64  (fun b => mlDsaZetaStd (2 + b))   (fun b => mlDsaZetaBar (2 + b))   (fwdL0 f)
def fwdL2 (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarFwdLayer 32  (fun b => mlDsaZetaStd (4 + b))   (fun b => mlDsaZetaBar (4 + b))   (fwdL1 f)
def fwdL3 (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarFwdLayer 16  (fun b => mlDsaZetaStd (8 + b))   (fun b => mlDsaZetaBar (8 + b))   (fwdL2 f)
def fwdL4 (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarFwdLayer 8   (fun b => mlDsaZetaStd (16 + b))  (fun b => mlDsaZetaBar (16 + b))  (fwdL3 f)
def fwdL5 (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarFwdLayer 4   (fun b => mlDsaZetaStd (32 + b))  (fun b => mlDsaZetaBar (32 + b))  (fwdL4 f)
def fwdL6 (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarFwdLayer 2   (fun b => mlDsaZetaStd (64 + b))  (fun b => mlDsaZetaBar (64 + b))  (fwdL5 f)
def fwdL7 (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarFwdLayer 1   (fun b => mlDsaZetaStd (128 + b)) (fun b => mlDsaZetaBar (128 + b)) (fwdL6 f)

private theorem scalarFwdLayer_shift32 {len S : Nat} (hS : 2 * len * S = 32)
    (z zb g : Nat → BitVec 32) (p i : Nat) (hi : i < 32) :
    scalarFwdLayer len z zb g (32 * p + i) =
      scalarFwdLayer len (fun b => z (S * p + b)) (fun b => zb (S * p + b))
        (fun k => g (32 * p + k)) i := by
  unfold scalarFwdLayer
  have hpos : 0 < 2 * len := by
    cases h : 2 * len with
    | zero => rw [h, Nat.zero_mul] at hS; cases hS
    | succ _ => exact Nat.succ_pos _
  have hmul : 32 * p = (2 * len) * (S * p) := by rw [← hS, Nat.mul_assoc]
  have hdiv : (32 * p + i) / (2 * len) = S * p + i / (2 * len) := by
    rw [hmul, Nat.mul_add_div hpos]
  have hmod : (32 * p + i) % (2 * len) = i % (2 * len) := by
    rw [hmul, Nat.mul_add_mod]
  dsimp only
  simp only [hdiv, hmod]
  split
  · have hadd : 32 * p + i + len = 32 * p + (i + len) := by omega
    rw [hadd]
  · next h =>
    have hge : len ≤ i := by have := Nat.mod_le i (2 * len); omega
    have hsub : 32 * p + i - len = 32 * p + (i - len) := by omega
    rw [hsub]

private theorem scalarFwdLayer_congr_slice {len : Nat} (hlen : 0 < len) (h32 : 2 * len ∣ 32)
    (z zb g1 g2 : Nat → BitVec 32) (hg : ∀ k < 32, g1 k = g2 k) (i : Nat) (hi : i < 32) :
    scalarFwdLayer len z zb g1 i = scalarFwdLayer len z zb g2 i := by
  unfold scalarFwdLayer
  rcases h32 with ⟨S, hS⟩
  have hpos : 0 < 2 * len := by omega
  have hdiv_lt : i / (2 * len) < S := by
    rw [Nat.div_lt_iff_lt_mul hpos]; rw [Nat.mul_comm]; omega
  dsimp only
  split
  · next h =>
    have hlt : i + len < 32 := by
      have h1 := Nat.div_add_mod i (2 * len)
      have h2 : (i / (2 * len) + 1) * (2 * len) ≤ S * (2 * len) :=
        Nat.mul_le_mul_right _ hdiv_lt
      have h3 : (i / (2 * len) + 1) * (2 * len) = (2 * len) * (i / (2 * len)) + 2 * len := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      have h4 : S * (2 * len) = 32 := by rw [Nat.mul_comm]; exact hS.symm
      omega
    rw [hg i hi, hg (i + len) hlt]
  · next h =>
    have hge : len ≤ i := by
      have := Nat.div_add_mod i (2 * len); omega
    rw [hg (i - len) (by omega), hg i hi]

private theorem fwdL3_slice32 (f : Nat → BitVec 32) (p : Nat) (i : Nat) (hi : i < 32) :
    fwdL7 f (32 * p + i) =
      scalarFwdLayer 1 (fun b => mlDsaZetaStd (128 + 16 * p + b)) (fun b => mlDsaZetaBar (128 + 16 * p + b))
        (scalarFwdLayer 2 (fun b => mlDsaZetaStd (64 + 8 * p + b)) (fun b => mlDsaZetaBar (64 + 8 * p + b))
          (scalarFwdLayer 4 (fun b => mlDsaZetaStd (32 + 4 * p + b)) (fun b => mlDsaZetaBar (32 + 4 * p + b))
            (scalarFwdLayer 8 (fun b => mlDsaZetaStd (16 + 2 * p + b)) (fun b => mlDsaZetaBar (16 + 2 * p + b))
              (fun k => fwdL3 f (32 * p + k))))) i := by
  have h4 : ∀ k < 32, fwdL4 f (32 * p + k) =
      scalarFwdLayer 8 (fun b => mlDsaZetaStd (16 + 2 * p + b)) (fun b => mlDsaZetaBar (16 + 2 * p + b))
        (fun j => fwdL3 f (32 * p + j)) k := fun k hk => by
    unfold fwdL4
    rw [scalarFwdLayer_shift32 (S := 2) (by decide) _ _ _ p k hk]
    have ha : (fun b => mlDsaZetaStd (16 + (2 * p + b))) = (fun b => mlDsaZetaStd (16 + 2 * p + b)) := by funext b; rw [Nat.add_assoc]
    have hb : (fun b => mlDsaZetaBar (16 + (2 * p + b))) = (fun b => mlDsaZetaBar (16 + 2 * p + b)) := by funext b; rw [Nat.add_assoc]
    rw [ha, hb]
  have h5 : ∀ k < 32, fwdL5 f (32 * p + k) =
      scalarFwdLayer 4 (fun b => mlDsaZetaStd (32 + 4 * p + b)) (fun b => mlDsaZetaBar (32 + 4 * p + b))
        (scalarFwdLayer 8 (fun b => mlDsaZetaStd (16 + 2 * p + b)) (fun b => mlDsaZetaBar (16 + 2 * p + b))
          (fun j => fwdL3 f (32 * p + j))) k := fun k hk => by
    unfold fwdL5
    rw [scalarFwdLayer_shift32 (S := 4) (by decide) _ _ _ p k hk]
    have ha : (fun b => mlDsaZetaStd (32 + (4 * p + b))) = (fun b => mlDsaZetaStd (32 + 4 * p + b)) := by funext b; rw [Nat.add_assoc]
    have hb : (fun b => mlDsaZetaBar (32 + (4 * p + b))) = (fun b => mlDsaZetaBar (32 + 4 * p + b)) := by funext b; rw [Nat.add_assoc]
    rw [ha, hb]
    exact scalarFwdLayer_congr_slice (by decide) ⟨4, rfl⟩ _ _ _ _ h4 k hk
  have h6 : ∀ k < 32, fwdL6 f (32 * p + k) =
      scalarFwdLayer 2 (fun b => mlDsaZetaStd (64 + 8 * p + b)) (fun b => mlDsaZetaBar (64 + 8 * p + b))
        (scalarFwdLayer 4 (fun b => mlDsaZetaStd (32 + 4 * p + b)) (fun b => mlDsaZetaBar (32 + 4 * p + b))
          (scalarFwdLayer 8 (fun b => mlDsaZetaStd (16 + 2 * p + b)) (fun b => mlDsaZetaBar (16 + 2 * p + b))
            (fun j => fwdL3 f (32 * p + j)))) k := fun k hk => by
    unfold fwdL6
    rw [scalarFwdLayer_shift32 (S := 8) (by decide) _ _ _ p k hk]
    have ha : (fun b => mlDsaZetaStd (64 + (8 * p + b))) = (fun b => mlDsaZetaStd (64 + 8 * p + b)) := by funext b; rw [Nat.add_assoc]
    have hb : (fun b => mlDsaZetaBar (64 + (8 * p + b))) = (fun b => mlDsaZetaBar (64 + 8 * p + b)) := by funext b; rw [Nat.add_assoc]
    rw [ha, hb]
    exact scalarFwdLayer_congr_slice (by decide) ⟨8, rfl⟩ _ _ _ _ h5 k hk
  unfold fwdL7
  rw [scalarFwdLayer_shift32 (S := 16) (by decide) _ _ _ p i hi]
  have ha : (fun b => mlDsaZetaStd (128 + (16 * p + b))) = (fun b => mlDsaZetaStd (128 + 16 * p + b)) := by funext b; rw [Nat.add_assoc]
  have hb : (fun b => mlDsaZetaBar (128 + (16 * p + b))) = (fun b => mlDsaZetaBar (128 + 16 * p + b)) := by funext b; rw [Nat.add_assoc]
  rw [ha, hb]
  exact scalarFwdLayer_congr_slice (by decide) ⟨16, rfl⟩ _ _ _ _ h6 i hi

theorem scalarFwdNtt256_eq_layers (f : Nat → BitVec 32) (i : Nat) :
    scalarFwdNtt256 f i = canonicalLane (reduceLane (fwdL7 f i)) := rfl

/-! ## Output-buffer memory-preservation and arithmetic helpers -/

/-- Memory `m` differs from `m0` only within `[Pout, Pout + 1024)`, preserving accessibility everywhere. -/
def OutOnlyMod (m0 m : Memory) (Pout : Nat) : Prop :=
  (∀ a n w, m.accessible a n w = m0.accessible a n w) ∧
  (∀ addr, (addr < Pout ∨ Pout + 1024 ≤ addr) → m.bytes addr = m0.bytes addr)

private theorem OutOnlyMod.refl (m : Memory) (Pout : Nat) : OutOnlyMod m m Pout :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

private theorem OutOnlyMod.trans {m0 m1 m2 : Memory} {Pout : Nat}
    (h1 : OutOnlyMod m0 m1 Pout) (h2 : OutOnlyMod m1 m2 Pout) : OutOnlyMod m0 m2 Pout :=
  ⟨fun a n w => (h2.1 a n w).trans (h1.1 a n w),
   fun addr h => (h2.2 addr h).trans (h1.2 addr h)⟩

private theorem OutOnlyMod.of_write64 {m0 m : Memory} {Pout c v : Nat} (hc : c < 16)
    (h : OutOnlyMod m0 m Pout) :
    OutOnlyMod m0 (m.writeLE (Pout + 64 * c) 64 v) Pout := by
  refine ⟨fun a n w => by rw [accessible_writeLE]; exact h.1 a n w, fun addr haddr => ?_⟩
  rw [bytes_writeLE_outside _ (by omega)]
  exact h.2 addr haddr

private theorem OutOnlyMod.rodata {m0 m : Memory} {Pout : Nat}
    (h : OutOnlyMod m0 m Pout) (hro : RodataLoaded m0)
    (hdisj : Pout + 1024 ≤ roBase ∨ roBase + roLen ≤ Pout) : RodataLoaded m := by
  refine ⟨by rw [h.1]; exact hro.1, fun i hi => ?_⟩
  rw [h.2 (roBase + i) (by omega)]
  exact hro.2 i hi

private theorem OutOnlyMod.readLE_disjoint {m0 m : Memory} {Pout addr n : Nat}
    (h : OutOnlyMod m0 m Pout) (hdisj : addr + n ≤ Pout ∨ Pout + 1024 ≤ addr) :
    m.readLE addr n = m0.readLE addr n := by
  induction n generalizing addr with
  | zero => simp [readLE_zero]
  | succ k ih => rw [readLE_succ, readLE_succ, h.2 addr (by omega), ih (by omega)]

private theorem rodata_load64_zmm32 {m : Memory} (hro : RodataLoaded m) {off : Nat} {fz : Nat → BitVec 32}
    (hoff : off + 64 ≤ roLen) (hval : ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (off + 4 * j)) = fz j) :
    ∀ j < 16, elem (m.readLE (roBase + off) 64 % 2 ^ 512) 32 j = (fz j).toNat := by
  intro j hj
  rw [hro.readLE64_elem32 hoff hj, ← hval j hj, BitVec.toNat_ofNat]
  have hlt : roReadLE4 (off + 4 * j) < 2 ^ 32 := by
    rw [← hro.readLE4 (by omega), ← pow256_4']; exact readLE_lt _ _ _
  exact (Nat.mod_eq_of_lt hlt).symm

private theorem rodata_load64_elem {m : Memory} (hro : RodataLoaded m) {off : Nat} {fz : Nat → BitVec 32}
    (hoff : off + 64 ≤ roLen) (hval : ∀ j < 16, BitVec.ofNat 32 (roReadLE4 (off + 4 * j)) = fz j) :
    ∀ j < 16, elem (m.readLE (roBase + off) 64) 32 j = (fz j).toNat := by
  intro j hj
  have hlt : m.readLE (roBase + off) 64 < 2 ^ 512 := by
    rw [← pow256_64']; exact readLE_lt _ _ _
  simpa only [Nat.mod_eq_of_lt hlt] using rodata_load64_zmm32 hro hoff hval j hj

private theorem rodata_bcast32_zmm32 {m : Memory} (hro : RodataLoaded m) {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ roLen) (hval : BitVec.ofNat 32 (roReadLE4 off) = v) :
    ∀ j < 16, elem (ExecEVEX.repl 32 512 (m.readLE (roBase + off) 4) % 2 ^ 512) 32 j = v.toNat := by
  have hlt : m.readLE (roBase + off) 4 < 2 ^ 32 := by rw [← pow256_4']; exact readLE_lt _ _ _
  simpa only [Nat.mod_eq_of_lt hlt] using hro.bcast32_zmm32 hoff hval

private theorem elem_mod512 (x j : Nat) (hj : j < 16) : elem (x % 2 ^ 512) 32 j = elem x 32 j := by
  unfold elem
  have h1 : 2 ^ 512 = 2 ^ (32 * j) * (2 ^ 32 * 2 ^ (512 - 32 * j - 32)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  rw [h1, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

private theorem rodata_bcast32_elem {m : Memory} (hro : RodataLoaded m) {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ roLen) (hval : BitVec.ofNat 32 (roReadLE4 off) = v) :
    ∀ j < 16, elem (ExecEVEX.repl 32 512 (m.readLE (roBase + off) 4)) 32 j = v.toNat := fun j hj => by
  rw [← elem_mod512 _ j hj]
  exact rodata_bcast32_zmm32 hro hoff hval j hj

private theorem rodata_bcast64_zmmEven32 {m : Memory} (hro : RodataLoaded m) {off : Nat} {v : BitVec 32}
    (hoff : off + 8 ≤ roLen) (hval : BitVec.ofNat 32 (roReadLE4 off) = v) :
    ∀ k < 8, elem (ExecEVEX.repl 64 512 (m.readLE (roBase + off) 8) % 2 ^ 512) 32 (2 * k) = v.toNat := by
  have hlt : m.readLE (roBase + off) 8 < 2 ^ 64 := by rw [← pow256_8']; exact readLE_lt _ _ _
  simpa only [Nat.mod_eq_of_lt hlt] using hro.bcast64_zmmEven32 hoff hval

private theorem bv64_or_chunk (k d : Nat) (hk : k < 4) (hd : d = 256 ∨ d = 512 ∨ d = 768) :
    BitVec.ofNat 64 (64 * k) ||| BitVec.ofNat 64 d = BitVec.ofNat 64 (64 * k + d) := by
  rcases hd with rfl | rfl | rfl <;>
    (have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega;
     rcases this with rfl | rfl | rfl | rfl <;> decide)

private theorem bv64_sub_neg128 (k : Nat) (hk : k < 4) :
    BitVec.ofNat 64 (128 * k) - BitVec.ofNat 64 18446744073709551488 =
      BitVec.ofNat 64 (128 * (k + 1)) := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

private theorem eaNat_base_disp (s : State) (next : W64) (rb P disp : Nat)
    (hr : s.regs rb = BitVec.ofNat 64 P) (hhi : P + disp < 2 ^ 64) :
    eaNat s next { base := some rb, index := none, scale := 0, disp := disp, rip := false, fs := false } = P + disp :=
  eaNat_reg_disp' s next rb P disp hr hhi

private theorem eaNat_base_idx_scale0 (s : State) (next : W64) (rb ri P I : Nat)
    (hrb : s.regs rb = BitVec.ofNat 64 P) (hri : s.regs ri = BitVec.ofNat 64 I)
    (hhi : P + I < 2 ^ 64) :
    eaNat s next { base := some rb, index := some ri, scale := 0, disp := 0, rip := false, fs := false } = P + I := by
  have h := eaNat_reg_idx_scale_disp s next rb ri P I 0 0 hrb hri (by omega) (by omega)
  simpa using h

private theorem eaNat_base_idx_scale0_disp (s : State) (next : W64) (rb ri P I disp : Nat)
    (hrb : s.regs rb = BitVec.ofNat 64 P) (hri : s.regs ri = BitVec.ofNat 64 I)
    (hhi : P + I + disp < 2 ^ 64) :
    eaNat s next { base := some rb, index := some ri, scale := 0, disp := disp, rip := false, fs := false } = P + I + disp := by
  have h := eaNat_reg_idx_scale_disp s next rb ri P I 0 disp hrb hri (by omega) (by omega)
  simpa using h

private theorem eaNat_base_idx_scale1_disp (s : State) (next : W64) (rb ri P I disp : Nat)
    (hrb : s.regs rb = BitVec.ofNat 64 P) (hri : s.regs ri = BitVec.ofNat 64 I)
    (hhi : P + 2 * I + disp < 2 ^ 64) :
    eaNat s next { base := some rb, index := some ri, scale := 1, disp := disp, rip := false, fs := false } = P + 2 * I + disp := by
  have h := eaNat_reg_idx_scale_disp s next rb ri P I 1 disp hrb hri (by omega) (by omega)
  simpa only [Nat.mul_comm] using h

private theorem memChunk32_of_write64_zmm {m : Memory} {P c v : Nat} {f : Nat → BitVec 32}
    (h : ∀ j < 16, elem v 32 j = (f j).toNat) :
    MemChunk32 (m.writeLE (P + 64 * c) 64 v) P c f := by
  intro j hj
  rw [← elem32_readLE64 _ (P + 64 * c) hj, readLE_writeLE_self, pow256_64', elem_mod512 _ j hj]
  exact h j hj

private theorem memArray32_of_coeff_eq {m : Memory} {base : Nat} {f : Nat → BitVec 32}
    (hf : ∀ i < 256, BitVec.ofNat 32 (m.readLE (base + 4 * i) 4) = f i) :
    MemArray32 m base f :=
  MemArray32.of_coeffs fun i hi => by
    have hlt : m.readLE (base + 4 * i) 4 < 2 ^ 32 := by rw [← pow256_4']; exact readLE_lt _ _ _
    have h := congrArg BitVec.toNat (hf i hi)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h
    exact h

private theorem coeff_eq_of_memArray32 {m : Memory} {base : Nat} {f : Nat → BitVec 32}
    (h : MemArray32 m base f) :
    ∀ i < 256, BitVec.ofNat 32 (m.readLE (base + 4 * i) 4) = f i :=
  MemArray32.to_coeffs h

/-! ## Expected constant-time observation trace -/

def nttPrologueTrace : List StepObs :=
  [ { rip := baseNtt,          mem := [] },
    { rip := baseNttPtr,       mem := [] },
    { rip := baseNttPtr + 7,   mem := [.read (roBase + 656) 8] },
    { rip := baseNttPtr + 17,  mem := [.read (roBase + 752) 8] },
    { rip := baseNttPtr + 27,  mem := [.read (roBase + 4) 4] },
    { rip := baseNttPtr + 37,  mem := [.read (roBase + 60) 4] },
    { rip := baseNttPtr + 47,  mem := [.read (roBase + 664) 8] },
    { rip := baseNttPtr + 57,  mem := [.read (roBase + 36) 4] },
    { rip := baseNttPtr + 67,  mem := [.read (roBase + 736) 8] },
    { rip := baseNttPtr + 77,  mem := [.read (roBase + 24) 4] },
    { rip := baseNttPtr + 87,  mem := [] } ]

def nttPass1IterTrace (Pin Pout k : Nat) : List StepObs :=
  [ { rip := baseNttPtr + 96,  mem := [.read (Pin + 64 * k) 64] },
    { rip := baseNttPtr + 104, mem := [.read (Pin + 64 * k + 256) 64] },
    { rip := baseNttPtr + 112, mem := [.read (Pin + 64 * k + 512) 64] },
    { rip := baseNttPtr + 120, mem := [.read (Pin + 64 * k + 768) 64] },
    { rip := baseNttPtr + 128, mem := [] }, { rip := baseNttPtr + 134, mem := [] },
    { rip := baseNttPtr + 141, mem := [] }, { rip := baseNttPtr + 147, mem := [] },
    { rip := baseNttPtr + 154, mem := [] }, { rip := baseNttPtr + 161, mem := [] },
    { rip := baseNttPtr + 167, mem := [] }, { rip := baseNttPtr + 173, mem := [] },
    { rip := baseNttPtr + 179, mem := [] }, { rip := baseNttPtr + 185, mem := [] },
    { rip := baseNttPtr + 191, mem := [] }, { rip := baseNttPtr + 197, mem := [] },
    { rip := baseNttPtr + 204, mem := [] }, { rip := baseNttPtr + 210, mem := [] },
    { rip := baseNttPtr + 217, mem := [] }, { rip := baseNttPtr + 224, mem := [] },
    { rip := baseNttPtr + 230, mem := [] }, { rip := baseNttPtr + 236, mem := [] },
    { rip := baseNttPtr + 242, mem := [] }, { rip := baseNttPtr + 248, mem := [] },
    { rip := baseNttPtr + 254, mem := [] }, { rip := baseNttPtr + 260, mem := [] },
    { rip := baseNttPtr + 267, mem := [] }, { rip := baseNttPtr + 273, mem := [] },
    { rip := baseNttPtr + 280, mem := [] }, { rip := baseNttPtr + 287, mem := [] },
    { rip := baseNttPtr + 293, mem := [] }, { rip := baseNttPtr + 299, mem := [] },
    { rip := baseNttPtr + 305, mem := [] }, { rip := baseNttPtr + 311, mem := [] },
    { rip := baseNttPtr + 317, mem := [] }, { rip := baseNttPtr + 323, mem := [] },
    { rip := baseNttPtr + 330, mem := [] }, { rip := baseNttPtr + 336, mem := [] },
    { rip := baseNttPtr + 343, mem := [] }, { rip := baseNttPtr + 350, mem := [] },
    { rip := baseNttPtr + 356, mem := [] }, { rip := baseNttPtr + 362, mem := [] },
    { rip := baseNttPtr + 368, mem := [] }, { rip := baseNttPtr + 374, mem := [] },
    { rip := baseNttPtr + 380, mem := [.write (Pout + 64 * k) 64] },
    { rip := baseNttPtr + 388, mem := [.write (Pout + 64 * k + 256) 64] },
    { rip := baseNttPtr + 396, mem := [.write (Pout + 64 * k + 512) 64] },
    { rip := baseNttPtr + 404, mem := [.write (Pout + 64 * k + 768) 64] },
    { rip := baseNttPtr + 412, mem := [] },
    { rip := baseNttPtr + 416, mem := [] } ]

def nttPass2PrologueTrace : List StepObs :=
  [ { rip := baseNttPtr + 422, mem := [] },
    { rip := baseNttPtr + 424, mem := [.read (roBase + 512) 64] },
    { rip := baseNttPtr + 434, mem := [.read (roBase + 576) 64] },
    { rip := baseNttPtr + 444, mem := [.read (roBase + 8) 4] },
    { rip := baseNttPtr + 454, mem := [] },
    { rip := baseNttPtr + 458, mem := [.read (roBase + 80) 4] },
    { rip := baseNttPtr + 468, mem := [] },
    { rip := baseNttPtr + 470, mem := [] } ]

def nttPass2L2L3aTrace (Pout k : Nat) : List StepObs :=
  [ { rip := baseNttPtr + 480, mem := [.read (Pout + 256 * k) 64] },
    { rip := baseNttPtr + 487, mem := [.read (Pout + 256 * k + 64) 64] },
    { rip := baseNttPtr + 495, mem := [.read (Pout + 256 * k + 128) 64] },
    { rip := baseNttPtr + 503, mem := [.read (roBase + 872 + 4 * k) 4] },
    { rip := baseNttPtr + 513, mem := [.read (Pout + 256 * k + 192) 64] },
    { rip := baseNttPtr + 521, mem := [.read (roBase + 1896 + 4 * k) 4] },
    { rip := baseNttPtr + 531, mem := [] }, { rip := baseNttPtr + 537, mem := [] },
    { rip := baseNttPtr + 544, mem := [] }, { rip := baseNttPtr + 550, mem := [] },
    { rip := baseNttPtr + 557, mem := [] }, { rip := baseNttPtr + 564, mem := [] },
    { rip := baseNttPtr + 570, mem := [] }, { rip := baseNttPtr + 576, mem := [] },
    { rip := baseNttPtr + 582, mem := [] }, { rip := baseNttPtr + 588, mem := [] },
    { rip := baseNttPtr + 594, mem := [] }, { rip := baseNttPtr + 600, mem := [] },
    { rip := baseNttPtr + 607, mem := [] }, { rip := baseNttPtr + 613, mem := [] },
    { rip := baseNttPtr + 620, mem := [] }, { rip := baseNttPtr + 627, mem := [] },
    { rip := baseNttPtr + 633, mem := [] }, { rip := baseNttPtr + 639, mem := [] },
    { rip := baseNttPtr + 645, mem := [] },
    { rip := baseNttPtr + 651, mem := [.read (roBase + 1912 + 8 * k) 4] },
    { rip := baseNttPtr + 662, mem := [] }, { rip := baseNttPtr + 668, mem := [] },
    { rip := baseNttPtr + 674, mem := [] }, { rip := baseNttPtr + 681, mem := [] },
    { rip := baseNttPtr + 687, mem := [] }, { rip := baseNttPtr + 694, mem := [] },
    { rip := baseNttPtr + 701, mem := [.read (roBase + 888 + 8 * k) 4] },
    { rip := baseNttPtr + 712, mem := [] }, { rip := baseNttPtr + 718, mem := [] },
    { rip := baseNttPtr + 724, mem := [] }, { rip := baseNttPtr + 730, mem := [] } ]

def nttPass2Short0ATrace (k : Nat) : List StepObs :=
  [ { rip := baseNttPtr + 736,  mem := [.read (roBase + 3416 + 128 * k) 64] },
    { rip := baseNttPtr + 746,  mem := [.read (roBase + 4440 + 128 * k) 64] },
    { rip := baseNttPtr + 756,  mem := [.read (roBase + 5464 + 128 * k) 64] },
    { rip := baseNttPtr + 766,  mem := [.read (roBase + 6488 + 128 * k) 64] },
    { rip := baseNttPtr + 776,  mem := [] }, { rip := baseNttPtr + 783,  mem := [] },
    { rip := baseNttPtr + 790,  mem := [] }, { rip := baseNttPtr + 796,  mem := [] },
    { rip := baseNttPtr + 803,  mem := [] }, { rip := baseNttPtr + 809,  mem := [] },
    { rip := baseNttPtr + 816,  mem := [.read (roBase + 2904 + 128 * k) 64] },
    { rip := baseNttPtr + 826,  mem := [] }, { rip := baseNttPtr + 833,  mem := [] },
    { rip := baseNttPtr + 839,  mem := [] }, { rip := baseNttPtr + 845,  mem := [] },
    { rip := baseNttPtr + 851,  mem := [] }, { rip := baseNttPtr + 857,  mem := [] },
    { rip := baseNttPtr + 864,  mem := [] }, { rip := baseNttPtr + 871,  mem := [] },
    { rip := baseNttPtr + 877,  mem := [] }, { rip := baseNttPtr + 884,  mem := [] },
    { rip := baseNttPtr + 890,  mem := [] }, { rip := baseNttPtr + 897,  mem := [] },
    { rip := baseNttPtr + 904,  mem := [.read (roBase + 3928 + 128 * k) 64] },
    { rip := baseNttPtr + 914,  mem := [] }, { rip := baseNttPtr + 920,  mem := [] },
    { rip := baseNttPtr + 926,  mem := [] }, { rip := baseNttPtr + 932,  mem := [] } ]

def nttPass2Short0BTrace (k : Nat) : List StepObs :=
  [ { rip := baseNttPtr + 938,  mem := [] }, { rip := baseNttPtr + 944,  mem := [] },
    { rip := baseNttPtr + 950,  mem := [] }, { rip := baseNttPtr + 956,  mem := [] },
    { rip := baseNttPtr + 963,  mem := [] }, { rip := baseNttPtr + 969, mem := [] },
    { rip := baseNttPtr + 976, mem := [] },
    { rip := baseNttPtr + 983, mem := [.read (roBase + 4952 + 128 * k) 64] },
    { rip := baseNttPtr + 993, mem := [] }, { rip := baseNttPtr + 999, mem := [] },
    { rip := baseNttPtr + 1005, mem := [] }, { rip := baseNttPtr + 1011, mem := [] },
    { rip := baseNttPtr + 1017, mem := [] }, { rip := baseNttPtr + 1024, mem := [] },
    { rip := baseNttPtr + 1030, mem := [] }, { rip := baseNttPtr + 1037, mem := [] },
    { rip := baseNttPtr + 1044, mem := [] }, { rip := baseNttPtr + 1050, mem := [] },
    { rip := baseNttPtr + 1057, mem := [] },
    { rip := baseNttPtr + 1064, mem := [.read (roBase + 5976 + 128 * k) 64] },
    { rip := baseNttPtr + 1074, mem := [] }, { rip := baseNttPtr + 1080, mem := [] },
    { rip := baseNttPtr + 1086, mem := [] }, { rip := baseNttPtr + 1093, mem := [] },
    { rip := baseNttPtr + 1099, mem := [] }, { rip := baseNttPtr + 1105, mem := [] },
    { rip := baseNttPtr + 1111, mem := [] }, { rip := baseNttPtr + 1117, mem := [] },
    { rip := baseNttPtr + 1123, mem := [] }, { rip := baseNttPtr + 1129, mem := [] },
    { rip := baseNttPtr + 1136, mem := [] }, { rip := baseNttPtr + 1142, mem := [] },
    { rip := baseNttPtr + 1148, mem := [] }, { rip := baseNttPtr + 1154, mem := [] },
    { rip := baseNttPtr + 1160, mem := [] }, { rip := baseNttPtr + 1166, mem := [] },
    { rip := baseNttPtr + 1172, mem := [] }, { rip := baseNttPtr + 1178, mem := [] },
    { rip := baseNttPtr + 1185, mem := [] }, { rip := baseNttPtr + 1191, mem := [] },
    { rip := baseNttPtr + 1197, mem := [] }, { rip := baseNttPtr + 1203, mem := [] },
    { rip := baseNttPtr + 1209, mem := [] }, { rip := baseNttPtr + 1215, mem := [] } ]

def nttPass2Short0Trace (k : Nat) : List StepObs :=
  nttPass2Short0ATrace k ++ nttPass2Short0BTrace k

def nttPass2L3bTrace (k : Nat) : List StepObs :=
  [ { rip := baseNttPtr + 1221, mem := [.read (roBase + 1916 + 8 * k) 4] },
    { rip := baseNttPtr + 1232, mem := [] }, { rip := baseNttPtr + 1238, mem := [] },
    { rip := baseNttPtr + 1245, mem := [] }, { rip := baseNttPtr + 1251, mem := [] },
    { rip := baseNttPtr + 1258, mem := [.read (roBase + 892 + 8 * k) 4] },
    { rip := baseNttPtr + 1269, mem := [] }, { rip := baseNttPtr + 1276, mem := [] },
    { rip := baseNttPtr + 1282, mem := [] }, { rip := baseNttPtr + 1288, mem := [] },
    { rip := baseNttPtr + 1294, mem := [] } ]

def nttPass2Short1ATrace (k : Nat) : List StepObs :=
  [ { rip := baseNttPtr + 1300, mem := [.read (roBase + 3480 + 128 * k) 64] },
    { rip := baseNttPtr + 1310, mem := [.read (roBase + 4504 + 128 * k) 64] },
    { rip := baseNttPtr + 1320, mem := [.read (roBase + 5528 + 128 * k) 64] },
    { rip := baseNttPtr + 1330, mem := [.read (roBase + 6552 + 128 * k) 64] },
    { rip := baseNttPtr + 1340, mem := [] }, { rip := baseNttPtr + 1347, mem := [] },
    { rip := baseNttPtr + 1354, mem := [] }, { rip := baseNttPtr + 1360, mem := [] },
    { rip := baseNttPtr + 1367, mem := [] }, { rip := baseNttPtr + 1373, mem := [] },
    { rip := baseNttPtr + 1380, mem := [] },
    { rip := baseNttPtr + 1387, mem := [.read (roBase + 2968 + 128 * k) 64] },
    { rip := baseNttPtr + 1397, mem := [] }, { rip := baseNttPtr + 1403, mem := [] },
    { rip := baseNttPtr + 1409, mem := [] }, { rip := baseNttPtr + 1415, mem := [] },
    { rip := baseNttPtr + 1421, mem := [] }, { rip := baseNttPtr + 1428, mem := [] },
    { rip := baseNttPtr + 1435, mem := [] }, { rip := baseNttPtr + 1441, mem := [] },
    { rip := baseNttPtr + 1448, mem := [] }, { rip := baseNttPtr + 1454, mem := [] },
    { rip := baseNttPtr + 1461, mem := [] },
    { rip := baseNttPtr + 1468, mem := [.read (roBase + 3992 + 128 * k) 64] },
    { rip := baseNttPtr + 1478, mem := [] }, { rip := baseNttPtr + 1484, mem := [] },
    { rip := baseNttPtr + 1490, mem := [] }, { rip := baseNttPtr + 1496, mem := [] } ]

def nttPass2L3bShort1ATrace (k : Nat) : List StepObs :=
  nttPass2L3bTrace k ++ nttPass2Short1ATrace k

def nttPass2L3bShort1BTrace (k : Nat) : List StepObs :=
  [ { rip := baseNttPtr + 1502, mem := [] }, { rip := baseNttPtr + 1508, mem := [] },
    { rip := baseNttPtr + 1514, mem := [] }, { rip := baseNttPtr + 1520, mem := [] },
    { rip := baseNttPtr + 1527, mem := [] }, { rip := baseNttPtr + 1533, mem := [] },
    { rip := baseNttPtr + 1540, mem := [] },
    { rip := baseNttPtr + 1547, mem := [.read (roBase + 5016 + 128 * k) 64] },
    { rip := baseNttPtr + 1557, mem := [] }, { rip := baseNttPtr + 1563, mem := [] },
    { rip := baseNttPtr + 1569, mem := [] }, { rip := baseNttPtr + 1575, mem := [] },
    { rip := baseNttPtr + 1581, mem := [] }, { rip := baseNttPtr + 1588, mem := [] },
    { rip := baseNttPtr + 1594, mem := [] }, { rip := baseNttPtr + 1601, mem := [] },
    { rip := baseNttPtr + 1608, mem := [] }, { rip := baseNttPtr + 1614, mem := [] },
    { rip := baseNttPtr + 1621, mem := [.read (roBase + 6040 + 128 * k) 64] },
    { rip := baseNttPtr + 1631, mem := [] }, { rip := baseNttPtr + 1638, mem := [] },
    { rip := baseNttPtr + 1644, mem := [] }, { rip := baseNttPtr + 1650, mem := [] },
    { rip := baseNttPtr + 1657, mem := [] }, { rip := baseNttPtr + 1663, mem := [] },
    { rip := baseNttPtr + 1669, mem := [] }, { rip := baseNttPtr + 1675, mem := [] },
    { rip := baseNttPtr + 1681, mem := [] }, { rip := baseNttPtr + 1687, mem := [] },
    { rip := baseNttPtr + 1693, mem := [] }, { rip := baseNttPtr + 1700, mem := [] },
    { rip := baseNttPtr + 1706, mem := [] }, { rip := baseNttPtr + 1712, mem := [] },
    { rip := baseNttPtr + 1718, mem := [] }, { rip := baseNttPtr + 1724, mem := [] },
    { rip := baseNttPtr + 1730, mem := [] }, { rip := baseNttPtr + 1736, mem := [] },
    { rip := baseNttPtr + 1742, mem := [] }, { rip := baseNttPtr + 1749, mem := [] },
    { rip := baseNttPtr + 1755, mem := [] }, { rip := baseNttPtr + 1761, mem := [] },
    { rip := baseNttPtr + 1767, mem := [] }, { rip := baseNttPtr + 1773, mem := [] },
    { rip := baseNttPtr + 1779, mem := [] } ]

def nttPass2L3bShort1Trace (k : Nat) : List StepObs :=
  nttPass2L3bShort1ATrace k ++ nttPass2L3bShort1BTrace k

def nttPass2StoresBranchTrace (Pout k : Nat) : List StepObs :=
  [ { rip := baseNttPtr + 1785, mem := [.write (Pout + 256 * k) 64] },
    { rip := baseNttPtr + 1792, mem := [.write (Pout + 256 * k + 64) 64] },
    { rip := baseNttPtr + 1800, mem := [.write (Pout + 256 * k + 128) 64] },
    { rip := baseNttPtr + 1808, mem := [.write (Pout + 256 * k + 192) 64] },
    { rip := baseNttPtr + 1816, mem := [] },
    { rip := baseNttPtr + 1820, mem := [] },
    { rip := baseNttPtr + 1824, mem := [] },
    { rip := baseNttPtr + 1828, mem := [] } ]

def nttPass2IterTrace (Pout k : Nat) : List StepObs :=
  nttPass2L2L3aTrace Pout k ++ nttPass2Short0Trace k ++
    nttPass2L3bShort1Trace k ++ nttPass2StoresBranchTrace Pout k

def nttEpilogueTrace (SP : Nat) : List StepObs :=
  [ { rip := baseNttPtr + 1834, mem := [] },
    { rip := baseNttPtr + 1837, mem := [.read SP 8] } ]

/-- Full 1,021-step constant-time observation trace of `mldsa_ntt_avx512`,
    depending only on `Pin`, `Pout`, and `SP` (independent of all 256 input coefficients). -/
def fwdNttExpectedTrace (Pin Pout SP : Nat) : List StepObs :=
  nttPrologueTrace ++
  nttPass1IterTrace Pin Pout 0 ++ nttPass1IterTrace Pin Pout 1 ++
  nttPass1IterTrace Pin Pout 2 ++ nttPass1IterTrace Pin Pout 3 ++
  nttPass2PrologueTrace ++
  nttPass2IterTrace Pout 0 ++ nttPass2IterTrace Pout 1 ++
  nttPass2IterTrace Pout 2 ++ nttPass2IterTrace Pout 3 ++
  nttEpilogueTrace SP

/-! ## Trampoline JMP from `mldsa_ntt_avx512` to `ntt_ptr<true>` -/

private theorem ntt_trampoline
    (s0 : State)
    (hrip : s0.rip = BitVec.ofNat 64 baseNtt) :
    ∃ s1, ExecTo 1 s0 s1 [{ rip := baseNtt, mem := [] }] ∧
      s1.rip = BitVec.ofNat 64 baseNttPtr ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      s1.kreg = s0.kreg ∧ (∀ m, s1.zmm m = s0.zmm m) := by
  obtain ⟨s1, ht, hrip1, hm1, hr1, hk1, hz1⟩ :=
    exec_jmp_rel (target := baseNttPtr) (by decide) (by decide) (by decide)
      (show s0.rip = BitVec.ofNat 64 (baseNtt + 0) from by simpa using hrip)
      (fetch_windowNtt 0) decodeNtt_0 (by decide)
  exact ⟨s1, ht, hrip1, hm1, hr1, hk1, hz1⟩

/-! ## Pass-1 prologue: mov rax,-256 + 8 twiddle broadcasts + nop (10 steps) -/

private theorem eaNat_base_idx_neg256 (s : State) (next : W64) (rb ri P k disp : Nat)
    (hrb : s.regs rb = BitVec.ofNat 64 P)
    (hri : s.regs ri = BitVec.ofNat 64 (2 ^ 64 - 256 + 64 * k))
    (hk : k < 4) (hdisp : 256 ≤ disp) (hlt : P + 64 * k + disp < 2 ^ 64) :
    eaNat s next { base := some rb, index := some ri, scale := 0, disp := disp, rip := false, fs := false } =
      P + 64 * k + (disp - 256) := by
  unfold eaNat ea eaOff
  simp only [hrb, hri, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.shiftLeft_zero]
  omega

set_option maxHeartbeats 400000 in
private theorem ntt_pass1_prologue
    (s0 : State)
    (hrip : s0.rip = BitVec.ofNat 64 baseNttPtr)
    (hro : RodataLoaded s0.mem) :
    ∃ s1, ExecTo 10 s0 s1
      [ { rip := baseNttPtr,        mem := [] },
        { rip := baseNttPtr + 7,    mem := [.read (roBase + 656) 8] },
        { rip := baseNttPtr + 17,   mem := [.read (roBase + 752) 8] },
        { rip := baseNttPtr + 27,   mem := [.read (roBase + 4) 4] },
        { rip := baseNttPtr + 37,   mem := [.read (roBase + 60) 4] },
        { rip := baseNttPtr + 47,   mem := [.read (roBase + 664) 8] },
        { rip := baseNttPtr + 57,   mem := [.read (roBase + 36) 4] },
        { rip := baseNttPtr + 67,   mem := [.read (roBase + 736) 8] },
        { rip := baseNttPtr + 77,   mem := [.read (roBase + 24) 4] },
        { rip := baseNttPtr + 87,   mem := [] } ] ∧
      s1.rip = BitVec.ofNat 64 (baseNttPtr + 96) ∧ s1.mem = s0.mem ∧
      s1.regs 0 = BitVec.ofNat 64 (2 ^ 64 - 256 + 64 * 0) ∧ (∀ r, r ≠ 0 → s1.regs r = s0.regs r) ∧ s1.kreg = s0.kreg ∧
      ZmmHi32Mask s1 0 ∧
      Zmm32 s1 1 (fun _ => negQ32) ∧
      ZmmEven32 s1 2 (fun _ => mlDsaZetaBar 1) ∧
      Zmm32 s1 3 (fun _ => mlDsaZetaStd 1) ∧
      ZmmEven32 s1 4 (fun _ => mlDsaZetaBar 2) ∧
      Zmm32 s1 5 (fun _ => mlDsaZetaStd 2) ∧
      ZmmEven32 s1 6 (fun _ => mlDsaZetaBar 3) ∧
      Zmm32 s1 7 (fun _ => mlDsaZetaStd 3) := by
  obtain ⟨t0, ht0, hrip0, hm0, hk0, hr0_0, hr0_ne, hz0⟩ :=
    exec_mov64_imm (by decide) (by decide) hrip (fetch_windowNttPtr 0) decodeNttPtr_0
  obtain ⟨t1, ht1, hrip1, hm1, hr1, hk1, hz1_2, hz1_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) hrip0 (fetch_windowNttPtr 7) decodeNttPtr_1
      (eaNat_rip _ (baseNttPtr + 17) 18446744073709532319 (roBase + 656) (by decide))
      (by decide) (by rw [hm0]; exact hro.accessible (by decide))
  obtain ⟨t2, ht2, hrip2, hm2, hr2, hk2, hz2_0, hz2_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip1) (fetch_windowNttPtr 17) decodeNttPtr_2
      (eaNat_rip _ (baseNttPtr + 27) 18446744073709532405 (roBase + 752) (by decide))
      (by decide) (by rw [hm1, hm0]; exact hro.accessible (by decide))
  obtain ⟨t3, ht3, hrip3, hm3, hr3, hk3, hz3_3, hz3_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip2) (fetch_windowNttPtr 27) decodeNttPtr_3
      (eaNat_rip _ (baseNttPtr + 37) 18446744073709531647 (roBase + 4) (by decide))
      (by decide) (by rw [hm2, hm1, hm0]; exact hro.accessible (by decide))
  obtain ⟨t4, ht4, hrip4, hm4, hr4, hk4, hz4_1, hz4_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip3) (fetch_windowNttPtr 37) decodeNttPtr_4
      (eaNat_rip _ (baseNttPtr + 47) 18446744073709531693 (roBase + 60) (by decide))
      (by decide) (by rw [hm3, hm2, hm1, hm0]; exact hro.accessible (by decide))
  obtain ⟨t5, ht5, hrip5, hm5, hr5, hk5, hz5_4, hz5_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip4) (fetch_windowNttPtr 47) decodeNttPtr_5
      (eaNat_rip _ (baseNttPtr + 57) 18446744073709532287 (roBase + 664) (by decide))
      (by decide) (by rw [hm4, hm3, hm2, hm1, hm0]; exact hro.accessible (by decide))
  obtain ⟨t6, ht6, hrip6, hm6, hr6, hk6, hz6_5, hz6_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip5) (fetch_windowNttPtr 57) decodeNttPtr_6
      (eaNat_rip _ (baseNttPtr + 67) 18446744073709531649 (roBase + 36) (by decide))
      (by decide) (by rw [hm5, hm4, hm3, hm2, hm1, hm0]; exact hro.accessible (by decide))
  obtain ⟨t7, ht7, hrip7, hm7, hr7, hk7, hz7_6, hz7_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip6) (fetch_windowNttPtr 67) decodeNttPtr_7
      (eaNat_rip _ (baseNttPtr + 77) 18446744073709532339 (roBase + 736) (by decide))
      (by decide) (by rw [hm6, hm5, hm4, hm3, hm2, hm1, hm0]; exact hro.accessible (by decide))
  obtain ⟨t8, ht8, hrip8, hm8, hr8, hk8, hz8_7, hz8_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip7) (fetch_windowNttPtr 77) decodeNttPtr_8
      (eaNat_rip _ (baseNttPtr + 87) 18446744073709531617 (roBase + 24) (by decide))
      (by decide) (by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0]; exact hro.accessible (by decide))
  obtain ⟨t9, ht9, hrip9, hm9, hr9, hk9, hz9⟩ :=
    exec_nop (by decide) (by decide) (rip_norm hrip8) (fetch_windowNttPtr 87) decodeNttPtr_9
  refine ⟨t9, ?_, rip_norm hrip9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ht0.trans ht1 |>.trans ht2 |>.trans ht3 |>.trans ht4 |>.trans ht5
      |>.trans ht6 |>.trans ht7 |>.trans ht8 |>.trans ht9
  · rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0]
  · rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hr0_0
  · intro r hr; rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hr0_ne r hr
  · rw [hk9, hk8, hk7, hk6, hk5, hk4, hk3, hk2, hk1, hk0]
  · have hz9_0 : t9.zmm 0 = ExecEVEX.repl 64 512 (s0.mem.readLE (roBase + 752) 8) % 2 ^ 512 := by
      rw [hz9 0, hz8_ne 0 (by decide), hz7_ne 0 (by decide), hz6_ne 0 (by decide),
          hz5_ne 0 (by decide), hz4_ne 0 (by decide), hz3_ne 0 (by decide), hz2_0, hm1, hm0]
    have hlt : s0.mem.readLE (roBase + 752) 8 < 2 ^ 64 := by rw [← pow256_8']; exact readLE_lt _ _ _
    rw [ZmmHi32Mask, hz9_0, ← Nat.mod_eq_of_lt hlt]
    exact zmmHi32Mask_of_rodata hro
  · intro j hj
    rw [hz9 1, hz8_ne 1 (by decide), hz7_ne 1 (by decide), hz6_ne 1 (by decide),
        hz5_ne 1 (by decide), hz4_1, hm3, hm2, hm1, hm0]
    exact rodata_bcast32_zmm32 hro (by decide) ro_negQ32 j hj
  · intro j hj
    rw [hz9 2, hz8_ne 2 (by decide), hz7_ne 2 (by decide), hz6_ne 2 (by decide),
        hz5_ne 2 (by decide), hz4_ne 2 (by decide), hz3_ne 2 (by decide),
        hz2_ne 2 (by decide), hz1_2, hm0]
    exact rodata_bcast64_zmmEven32 hro (by decide) ro_zb1 j hj
  · intro j hj
    rw [hz9 3, hz8_ne 3 (by decide), hz7_ne 3 (by decide), hz6_ne 3 (by decide),
        hz5_ne 3 (by decide), hz4_ne 3 (by decide), hz3_3, hm2, hm1, hm0]
    exact rodata_bcast32_zmm32 hro (by decide) ro_z1 j hj
  · intro j hj
    rw [hz9 4, hz8_ne 4 (by decide), hz7_ne 4 (by decide), hz6_ne 4 (by decide),
        hz5_4, hm4, hm3, hm2, hm1, hm0]
    exact rodata_bcast64_zmmEven32 hro (by decide) ro_zb2 j hj
  · intro j hj
    rw [hz9 5, hz8_ne 5 (by decide), hz7_ne 5 (by decide), hz6_5, hm5, hm4, hm3, hm2, hm1, hm0]
    exact rodata_bcast32_zmm32 hro (by decide) ro_z2 j hj
  · intro j hj
    rw [hz9 6, hz8_ne 6 (by decide), hz7_6, hm6, hm5, hm4, hm3, hm2, hm1, hm0]
    exact rodata_bcast64_zmmEven32 hro (by decide) ro_zb3 j hj
  · intro j hj
    rw [hz9 7, hz8_7, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0]
    exact rodata_bcast32_zmm32 hro (by decide) ro_z3 j hj

/-! ## Pass-1 loop iteration (layers 0 and 1, 50 steps per iteration, k = 0..3) -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
private theorem ntt_pass1_iter
    (s0 : State) (Pin Pout k : Nat) (f : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseNttPtr + 96))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 (2 ^ 64 - 256 + 64 * k))
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hPin_hi : Pin + 1024 ≤ 2 ^ 47)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hPin_r : s0.mem.accessible Pin 1024 false = true)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hdisj : Pin = Pout ∨ Pin + 1024 ≤ Pout ∨ Pout + 1024 ≤ Pin)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz2 : ZmmEven32 s0 2 (fun _ => mlDsaZetaBar 1))
    (hz3 : Zmm32 s0 3 (fun _ => mlDsaZetaStd 1))
    (hz4 : ZmmEven32 s0 4 (fun _ => mlDsaZetaBar 2))
    (hz5 : Zmm32 s0 5 (fun _ => mlDsaZetaStd 2))
    (hz6 : ZmmEven32 s0 6 (fun _ => mlDsaZetaBar 3))
    (hz7 : Zmm32 s0 7 (fun _ => mlDsaZetaStd 3))
    (hIn : ∀ c < 16, k ≤ c % 4 → MemChunk32 s0.mem Pin c (fun j => f (16 * c + j)))
    (hOut : ∀ c < 16, c % 4 < k → MemChunk32 s0.mem Pout c (fun j => fwdL1 f (16 * c + j))) :
    ∃ s1, ExecTo 50 s0 s1 (nttPass1IterTrace Pin Pout k) ∧
      s1.rip = BitVec.ofNat 64 (if k + 1 < 4 then baseNttPtr + 96 else baseNttPtr + 422) ∧
      OutOnlyMod s0.mem s1.mem Pout ∧
      s1.regs 0 = BitVec.ofNat 64 (2 ^ 64 - 256 + 64 * (k + 1)) ∧
      (∀ r, r ≠ 0 → s1.regs r = s0.regs r) ∧
      (∀ m < 8, s1.zmm m = s0.zmm m) ∧
      (∀ c < 16, k + 1 ≤ c % 4 → MemChunk32 s1.mem Pin c (fun j => f (16 * c + j))) ∧
      (∀ c < 16, c % 4 < k + 1 → MemChunk32 s1.mem Pout c (fun j => fwdL1 f (16 * c + j))) := by
  -- 10-13: load zmm8..zmm11 from [Pin + 64*k + {0, 256, 512, 768}]
  obtain ⟨t10, ht10, hrip10, hm10, hr10, hk10, hz10_8, hz10_ne⟩ :=
    exec_evex_load64 (addrVal := Pin + 64 * k) (by decide) (by decide) hrip (fetch_windowNttPtr 96) decodeNttPtr_10
      (eaNat_base_idx_neg256 s0 _ 7 0 Pin k 256 hrdi hr0 hk (by decide) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (accessible_sub _ hPin_r (by omega) (by omega))
  have hZ8_0 : Zmm32 t10 8 (fun j => f (16 * k + j)) := by
    rw [Zmm32, hz10_8]; exact zmm32_of_load64 (hIn k (by omega) (by omega))
  obtain ⟨t11, ht11, hrip11, hm11, hr11, hk11, hz11_9, hz11_ne⟩ :=
    exec_evex_load64 (addrVal := Pin + 64 * k + 256) (by decide) (by decide) (rip_norm hrip10) (fetch_windowNttPtr 104) decodeNttPtr_11
      (eaNat_base_idx_neg256 t10 _ 7 0 Pin k 512 (by rw [hr10, hrdi]) (by rw [hr10, hr0]) hk (by decide) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm10]; exact accessible_sub _ hPin_r (by omega) (by omega))
  have hZ9_0 : Zmm32 t11 9 (fun j => f (16 * (k + 4) + j)) := by
    rw [Zmm32, hz11_9, hm10]
    have h := zmm32_of_load64 (hIn (k + 4) (by omega) (by omega))
    simpa only [show 64 * (k + 4) = 64 * k + 256 by omega, ← Nat.add_assoc] using h
  obtain ⟨t12, ht12, hrip12, hm12, hr12, hk12, hz12_10, hz12_ne⟩ :=
    exec_evex_load64 (addrVal := Pin + 64 * k + 512) (by decide) (by decide) (rip_norm hrip11) (fetch_windowNttPtr 112) decodeNttPtr_12
      (eaNat_base_idx_neg256 t11 _ 7 0 Pin k 768 (by rw [hr11, hr10, hrdi]) (by rw [hr11, hr10, hr0]) hk (by decide) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm11, hm10]; exact accessible_sub _ hPin_r (by omega) (by omega))
  have hZ10_0 : Zmm32 t12 10 (fun j => f (16 * (k + 8) + j)) := by
    rw [Zmm32, hz12_10, hm11, hm10]
    have h := zmm32_of_load64 (hIn (k + 8) (by omega) (by omega))
    simpa only [show 64 * (k + 8) = 64 * k + 512 by omega, ← Nat.add_assoc] using h
  obtain ⟨t13, ht13, hrip13, hm13, hr13, hk13, hz13_11, hz13_ne⟩ :=
    exec_evex_load64 (addrVal := Pin + 64 * k + 768) (by decide) (by decide) (rip_norm hrip12) (fetch_windowNttPtr 120) decodeNttPtr_13
      (eaNat_base_idx_neg256 t12 _ 7 0 Pin k 1024 (by rw [hr12, hr11, hr10, hrdi]) (by rw [hr12, hr11, hr10, hr0]) hk (by decide) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm12, hm11, hm10]; exact accessible_sub _ hPin_r (by omega) (by omega))
  have hZ11_0 : Zmm32 t13 11 (fun j => f (16 * (k + 12) + j)) := by
    rw [Zmm32, hz13_11, hm12, hm11, hm10]
    have h := zmm32_of_load64 (hIn (k + 12) (by omega) (by omega))
    simpa only [show 64 * (k + 12) = 64 * k + 768 by omega, ← Nat.add_assoc] using h
  have hz13_lt8 : ∀ m < 8, t13.zmm m = s0.zmm m := by
    intro m hm
    rw [hz13_ne m (by omega), hz12_ne m (by omega), hz11_ne m (by omega), hz10_ne m (by omega)]
  have hZ8_at13 : Zmm32 t13 8 (fun j => f (16 * k + j)) :=
    Zmm32.of_zmm_eq hZ8_0 (by rw [hz13_ne 8 (by decide), hz12_ne 8 (by decide), hz11_ne 8 (by decide)])
  have hZ9_at13 : Zmm32 t13 9 (fun j => f (16 * (k + 4) + j)) :=
    Zmm32.of_zmm_eq hZ9_0 (by rw [hz13_ne 9 (by decide), hz12_ne 9 (by decide)])
  have hZ10_at13 : Zmm32 t13 10 (fun j => f (16 * (k + 8) + j)) :=
    Zmm32.of_zmm_eq hZ10_0 (hz13_ne 10 (by decide))
  -- 14-18: qhat5 (zmm10 * zb1 -> zmm12, tmp zmm13)
  obtain ⟨t18, ht18, hrip18, hm18, hr18, hk18, hQ18, hz18_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => mlDsaZetaBar 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip13)
      (fetch_windowNttPtr 128) decodeNttPtr_14 (fetch_windowNttPtr 134) decodeNttPtr_15
      (fetch_windowNttPtr 141) decodeNttPtr_16 (fetch_windowNttPtr 147) decodeNttPtr_17
      (fetch_windowNttPtr 154) decodeNttPtr_18
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hZ10_at13 (ZmmEven32.of_zmm_eq hz2 (hz13_lt8 2 (by decide))) (fun _ _ => rfl)
      (by unfold ZmmHi32Mask; rw [hz13_lt8 0 (by decide)]; exact hz0)
  -- 19-21: tail3_rr (zmm10 * z1 + zmm12 * negQ -> zmm10)
  obtain ⟨t21, ht21, hrip21, hm21, hr21, hk21, hT21, hz21_ne⟩ :=
    exec_shoup_tail3_rr (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip18)
      (fetch_windowNttPtr 161) decodeNttPtr_19 (fetch_windowNttPtr 167) decodeNttPtr_20
      (fetch_windowNttPtr 173) decodeNttPtr_21
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hZ10_at13 (hz18_ne 10 (by decide) (by decide) (by decide)))
      (Zmm32.of_zmm_eq hz3 (by rw [hz18_ne 3 (by decide) (by decide) (by decide), hz13_lt8 3 (by decide)]))
      hQ18
      (Zmm32.of_zmm_eq hz1 (by rw [hz18_ne 1 (by decide) (by decide) (by decide), hz13_lt8 1 (by decide)]))
  -- 22-23: add zmm12, zmm10, zmm8; sub zmm8, zmm8, zmm10
  obtain ⟨t22, ht22, hrip22, hm22, hr22, hk22, hz22_12, hz22_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip21) (fetch_windowNttPtr 179) decodeNttPtr_22 rfl
  obtain ⟨t23, ht23, hrip23, hm23, hr23, hk23, hz23_8, hz23_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip22) (fetch_windowNttPtr 185) decodeNttPtr_23 rfl
  have hZ8_at21 : Zmm32 t21 8 (fun j => f (16 * k + j)) :=
    Zmm32.of_zmm_eq hZ8_at13 (by rw [hz21_ne 8 (by decide) (by decide) (by decide), hz18_ne 8 (by decide) (by decide) (by decide)])
  have hL0_k : Zmm32 t23 12 (fun j => fwdL0 f (16 * k + j)) := by
    intro j hj
    rw [hz23_ne 12 (by decide), hz22_12]
    have hadd := lane32_add (t21.zmm 12) (t21.zmm 10) (t21.zmm 8) _ _ hT21 hZ8_at21 j hj
    rw [hadd]; congr 1
    rw [BitVec.add_comm]; unfold fwdL0
    dsimp only; rw [scalarFwdLayer_lo (by omega)]; simp [show 16 * k + j + 128 = 16 * (k + 8) + j by omega, show (16 * k + j) / 256 = 0 by omega]
  have hL0_k8 : Zmm32 t23 8 (fun j => fwdL0 f (16 * (k + 8) + j)) := by
    intro j hj
    rw [hz23_8]
    have hsub := lane32_sub (t22.zmm 8) (t22.zmm 8) (t22.zmm 10) _ _
      (Zmm32.of_zmm_eq hZ8_at21 (hz22_ne 8 (by decide)))
      (Zmm32.of_zmm_eq hT21 (hz22_ne 10 (by decide))) j hj
    rw [hsub]; congr 1; unfold fwdL0
    dsimp only; rw [scalarFwdLayer_hi (by omega)]
    simp [show 16 * (k + 8) + j - 128 = 16 * k + j by omega, show (16 * (k + 8) + j) / 256 = 0 by omega]
  have hz23_lt8 : ∀ m < 8, t23.zmm m = s0.zmm m := by
    intro m hm
    rw [hz23_ne m (by omega), hz22_ne m (by omega), hz21_ne m (by omega) (by omega) (by omega),
        hz18_ne m (by omega) (by omega) (by omega), hz13_lt8 m hm]
  have hZ11_at23 : Zmm32 t23 11 (fun j => f (16 * (k + 12) + j)) :=
    Zmm32.of_zmm_eq hZ11_0 (by rw [hz23_ne 11 (by decide), hz22_ne 11 (by decide), hz21_ne 11 (by decide) (by decide) (by decide), hz18_ne 11 (by decide) (by decide) (by decide)])
  have hZ9_at23 : Zmm32 t23 9 (fun j => f (16 * (k + 4) + j)) :=
    Zmm32.of_zmm_eq hZ9_at13 (by rw [hz23_ne 9 (by decide), hz22_ne 9 (by decide), hz21_ne 9 (by decide) (by decide) (by decide), hz18_ne 9 (by decide) (by decide) (by decide)])
  -- 24-28: qhat5 (zmm11 * zb1 -> zmm10, tmp zmm13)
  obtain ⟨t28, ht28, hrip28, hm28, hr28, hk28, hQ28, hz28_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => mlDsaZetaBar 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip23)
      (fetch_windowNttPtr 191) decodeNttPtr_24 (fetch_windowNttPtr 197) decodeNttPtr_25
      (fetch_windowNttPtr 204) decodeNttPtr_26 (fetch_windowNttPtr 210) decodeNttPtr_27
      (fetch_windowNttPtr 217) decodeNttPtr_28
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hZ11_at23 (ZmmEven32.of_zmm_eq hz2 (hz23_lt8 2 (by decide))) (fun _ _ => rfl)
      (by unfold ZmmHi32Mask; rw [hz23_lt8 0 (by decide)]; exact hz0)
  -- 29-31: tail3_rr (zmm11 * z1 + zmm10 * negQ -> zmm10)
  obtain ⟨t31, ht31, hrip31, hm31, hr31, hk31, hT31, hz31_ne⟩ :=
    exec_shoup_tail3_rr (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip28)
      (fetch_windowNttPtr 224) decodeNttPtr_29 (fetch_windowNttPtr 230) decodeNttPtr_30
      (fetch_windowNttPtr 236) decodeNttPtr_31
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hZ11_at23 (hz28_ne 11 (by decide) (by decide) (by decide)))
      (Zmm32.of_zmm_eq hz3 (by rw [hz28_ne 3 (by decide) (by decide) (by decide), hz23_lt8 3 (by decide)]))
      hQ28
      (Zmm32.of_zmm_eq hz1 (by rw [hz28_ne 1 (by decide) (by decide) (by decide), hz23_lt8 1 (by decide)]))
  -- 32-33: add zmm11, zmm10, zmm9; sub zmm9, zmm9, zmm10
  obtain ⟨t32, ht32, hrip32, hm32, hr32, hk32, hz32_11, hz32_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip31) (fetch_windowNttPtr 242) decodeNttPtr_32 rfl
  obtain ⟨t33, ht33, hrip33, hm33, hr33, hk33, hz33_9, hz33_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip32) (fetch_windowNttPtr 248) decodeNttPtr_33 rfl
  have hZ9_at31 : Zmm32 t31 9 (fun j => f (16 * (k + 4) + j)) :=
    Zmm32.of_zmm_eq hZ9_at23 (by rw [hz31_ne 9 (by decide) (by decide) (by decide), hz28_ne 9 (by decide) (by decide) (by decide)])
  have hL0_k4 : Zmm32 t33 11 (fun j => fwdL0 f (16 * (k + 4) + j)) := by
    intro j hj
    rw [hz33_ne 11 (by decide), hz32_11]
    have hadd := lane32_add (t31.zmm 11) (t31.zmm 10) (t31.zmm 9) _ _ hT31 hZ9_at31 j hj
    rw [hadd]; congr 1
    rw [BitVec.add_comm]; unfold fwdL0
    dsimp only; rw [scalarFwdLayer_lo (by omega)]; simp [show 16 * (k + 4) + j + 128 = 16 * (k + 12) + j by omega, show (16 * (k + 4) + j) / 256 = 0 by omega]
  have hL0_k12 : Zmm32 t33 9 (fun j => fwdL0 f (16 * (k + 12) + j)) := by
    intro j hj
    rw [hz33_9]
    have hsub := lane32_sub (t32.zmm 9) (t32.zmm 9) (t32.zmm 10) _ _
      (Zmm32.of_zmm_eq hZ9_at31 (hz32_ne 9 (by decide)))
      (Zmm32.of_zmm_eq hT31 (hz32_ne 10 (by decide))) j hj
    rw [hsub]; congr 1; unfold fwdL0
    dsimp only; rw [scalarFwdLayer_hi (by omega)]
    simp [show 16 * (k + 12) + j - 128 = 16 * (k + 4) + j by omega, show (16 * (k + 12) + j) / 256 = 0 by omega]
  have hz33_lt8 : ∀ m < 8, t33.zmm m = s0.zmm m := by
    intro m hm
    rw [hz33_ne m (by omega), hz32_ne m (by omega), hz31_ne m (by omega) (by omega) (by omega),
        hz28_ne m (by omega) (by omega) (by omega), hz23_lt8 m hm]
  -- 34-38: qhat5 (zmm11 * zb2 -> zmm10, tmp zmm13)
  obtain ⟨t38, ht38, hrip38, hm38, hr38, hk38, hQ38, hz38_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => mlDsaZetaBar 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip33)
      (fetch_windowNttPtr 254) decodeNttPtr_34 (fetch_windowNttPtr 260) decodeNttPtr_35
      (fetch_windowNttPtr 267) decodeNttPtr_36 (fetch_windowNttPtr 273) decodeNttPtr_37
      (fetch_windowNttPtr 280) decodeNttPtr_38
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hL0_k4 (ZmmEven32.of_zmm_eq hz4 (hz33_lt8 4 (by decide))) (fun _ _ => rfl)
      (by unfold ZmmHi32Mask; rw [hz33_lt8 0 (by decide)]; exact hz0)
  -- 39-41: tail3_rr (zmm11 * z2 + zmm10 * negQ -> zmm10)
  obtain ⟨t41, ht41, hrip41, hm41, hr41, hk41, hT41, hz41_ne⟩ :=
    exec_shoup_tail3_rr (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip38)
      (fetch_windowNttPtr 287) decodeNttPtr_39 (fetch_windowNttPtr 293) decodeNttPtr_40
      (fetch_windowNttPtr 299) decodeNttPtr_41
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hL0_k4 (hz38_ne 11 (by decide) (by decide) (by decide)))
      (Zmm32.of_zmm_eq hz5 (by rw [hz38_ne 5 (by decide) (by decide) (by decide), hz33_lt8 5 (by decide)]))
      hQ38
      (Zmm32.of_zmm_eq hz1 (by rw [hz38_ne 1 (by decide) (by decide) (by decide), hz33_lt8 1 (by decide)]))
  -- 42-43: add zmm11, zmm10, zmm12; sub zmm10, zmm12, zmm10
  obtain ⟨t42, ht42, hrip42, hm42, hr42, hk42, hz42_11, hz42_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip41) (fetch_windowNttPtr 305) decodeNttPtr_42 rfl
  obtain ⟨t43, ht43, hrip43, hm43, hr43, hk43, hz43_10, hz43_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip42) (fetch_windowNttPtr 311) decodeNttPtr_43 rfl
  have hZ12_at41 : Zmm32 t41 12 (fun j => fwdL0 f (16 * k + j)) :=
    Zmm32.of_zmm_eq hL0_k (by rw [hz41_ne 12 (by decide) (by decide) (by decide), hz38_ne 12 (by decide) (by decide) (by decide),
      hz33_ne 12 (by decide), hz32_ne 12 (by decide), hz31_ne 12 (by decide) (by decide) (by decide),
      hz28_ne 12 (by decide) (by decide) (by decide)])
  have hL1_k : Zmm32 t43 11 (fun j => fwdL1 f (16 * k + j)) := by
    intro j hj
    rw [hz43_ne 11 (by decide), hz42_11]
    have hadd := lane32_add (t41.zmm 11) (t41.zmm 10) (t41.zmm 12) _ _ hT41 hZ12_at41 j hj
    rw [hadd]; congr 1; rw [BitVec.add_comm]; unfold fwdL1
    dsimp only; rw [scalarFwdLayer_lo (by omega)]; simp [show 16 * k + j + 64 = 16 * (k + 4) + j by omega, show (16 * k + j) / 128 = 0 by omega]
  have hL1_k4 : Zmm32 t43 10 (fun j => fwdL1 f (16 * (k + 4) + j)) := by
    intro j hj
    rw [hz43_10]
    have hsub := lane32_sub (t42.zmm 10) (t42.zmm 12) (t42.zmm 10) _ _
      (Zmm32.of_zmm_eq hZ12_at41 (hz42_ne 12 (by decide)))
      (Zmm32.of_zmm_eq hT41 (hz42_ne 10 (by decide))) j hj
    rw [hsub]; congr 1; unfold fwdL1
    dsimp only; rw [scalarFwdLayer_hi (by omega)]
    simp [show 16 * (k + 4) + j - 64 = 16 * k + j by omega, show (16 * (k + 4) + j) / 128 = 0 by omega]
  have hz43_lt8 : ∀ m < 8, t43.zmm m = s0.zmm m := by
    intro m hm
    rw [hz43_ne m (by omega), hz42_ne m (by omega), hz41_ne m (by omega) (by omega) (by omega),
        hz38_ne m (by omega) (by omega) (by omega), hz33_lt8 m hm]
  have hZ9_at43 : Zmm32 t43 9 (fun j => fwdL0 f (16 * (k + 12) + j)) :=
    Zmm32.of_zmm_eq hL0_k12 (by rw [hz43_ne 9 (by decide), hz42_ne 9 (by decide), hz41_ne 9 (by decide) (by decide) (by decide), hz38_ne 9 (by decide) (by decide) (by decide)])
  -- 44-48: qhat5 (zmm9 * zb3 -> zmm12, tmp zmm13)
  obtain ⟨t48, ht48, hrip48, hm48, hr48, hk48, hQ48, hz48_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => mlDsaZetaBar 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip43)
      (fetch_windowNttPtr 317) decodeNttPtr_44 (fetch_windowNttPtr 323) decodeNttPtr_45
      (fetch_windowNttPtr 330) decodeNttPtr_46 (fetch_windowNttPtr 336) decodeNttPtr_47
      (fetch_windowNttPtr 343) decodeNttPtr_48
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hZ9_at43 (ZmmEven32.of_zmm_eq hz6 (hz43_lt8 6 (by decide))) (fun _ _ => rfl)
      (by unfold ZmmHi32Mask; rw [hz43_lt8 0 (by decide)]; exact hz0)
  -- 49-51: tail3_rr (zmm9 * z3 + zmm12 * negQ -> zmm9)
  obtain ⟨t51, ht51, hrip51, hm51, hr51, hk51, hT51, hz51_ne⟩ :=
    exec_shoup_tail3_rr (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip48)
      (fetch_windowNttPtr 350) decodeNttPtr_49 (fetch_windowNttPtr 356) decodeNttPtr_50
      (fetch_windowNttPtr 362) decodeNttPtr_51
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hZ9_at43 (hz48_ne 9 (by decide) (by decide) (by decide)))
      (Zmm32.of_zmm_eq hz7 (by rw [hz48_ne 7 (by decide) (by decide) (by decide), hz43_lt8 7 (by decide)]))
      hQ48
      (Zmm32.of_zmm_eq hz1 (by rw [hz48_ne 1 (by decide) (by decide) (by decide), hz43_lt8 1 (by decide)]))
  -- 52-53: add zmm12, zmm9, zmm8; sub zmm8, zmm8, zmm9
  obtain ⟨t52, ht52, hrip52, hm52, hr52, hk52, hz52_12, hz52_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip51) (fetch_windowNttPtr 368) decodeNttPtr_52 rfl
  obtain ⟨t53, ht53, hrip53, hm53, hr53, hk53, hz53_8, hz53_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip52) (fetch_windowNttPtr 374) decodeNttPtr_53 rfl
  have hZ8_at51 : Zmm32 t51 8 (fun j => fwdL0 f (16 * (k + 8) + j)) :=
    Zmm32.of_zmm_eq hL0_k8 (by rw [hz51_ne 8 (by decide) (by decide) (by decide), hz48_ne 8 (by decide) (by decide) (by decide),
      hz43_ne 8 (by decide), hz42_ne 8 (by decide), hz41_ne 8 (by decide) (by decide) (by decide),
      hz38_ne 8 (by decide) (by decide) (by decide), hz33_ne 8 (by decide), hz32_ne 8 (by decide),
      hz31_ne 8 (by decide) (by decide) (by decide), hz28_ne 8 (by decide) (by decide) (by decide)])
  have hL1_k8 : Zmm32 t53 12 (fun j => fwdL1 f (16 * (k + 8) + j)) := by
    intro j hj
    rw [hz53_ne 12 (by decide), hz52_12]
    have hadd := lane32_add (t51.zmm 12) (t51.zmm 9) (t51.zmm 8) _ _ hT51 hZ8_at51 j hj
    rw [hadd]; congr 1; rw [BitVec.add_comm]; unfold fwdL1
    dsimp only; rw [scalarFwdLayer_lo (by omega)]; simp [show 16 * (k + 8) + j + 64 = 16 * (k + 12) + j by omega, show (16 * (k + 8) + j) / 128 = 1 by omega]
  have hL1_k12 : Zmm32 t53 8 (fun j => fwdL1 f (16 * (k + 12) + j)) := by
    intro j hj
    rw [hz53_8]
    have hsub := lane32_sub (t52.zmm 8) (t52.zmm 8) (t52.zmm 9) _ _
      (Zmm32.of_zmm_eq hZ8_at51 (hz52_ne 8 (by decide)))
      (Zmm32.of_zmm_eq hT51 (hz52_ne 9 (by decide))) j hj
    rw [hsub]; congr 1; unfold fwdL1
    dsimp only; rw [scalarFwdLayer_hi (by omega)]
    simp [show 16 * (k + 12) + j - 64 = 16 * (k + 8) + j by omega, show (16 * (k + 12) + j) / 128 = 1 by omega]
  have hL1_k_at53 : Zmm32 t53 11 (fun j => fwdL1 f (16 * k + j)) :=
    Zmm32.of_zmm_eq hL1_k (by rw [hz53_ne 11 (by decide), hz52_ne 11 (by decide), hz51_ne 11 (by decide) (by decide) (by decide), hz48_ne 11 (by decide) (by decide) (by decide)])
  have hL1_k4_at53 : Zmm32 t53 10 (fun j => fwdL1 f (16 * (k + 4) + j)) :=
    Zmm32.of_zmm_eq hL1_k4 (by rw [hz53_ne 10 (by decide), hz52_ne 10 (by decide), hz51_ne 10 (by decide) (by decide) (by decide), hz48_ne 10 (by decide) (by decide) (by decide)])
  have hm53_eq : t53.mem = s0.mem := by
    rw [hm53, hm52, hm51, hm48, hm43, hm42, hm41, hm38, hm33, hm32, hm31, hm28, hm23, hm22, hm21, hm18, hm13, hm12, hm11, hm10]
  have hr53_eq : ∀ r, t53.regs r = s0.regs r := fun r => by
    rw [hr53, hr52, hr51, hr48, hr43, hr42, hr41, hr38, hr33, hr32, hr31, hr28, hr23, hr22, hr21, hr18, hr13, hr12, hr11, hr10]
  -- 54-57: stores to Pout + {0, 256, 512, 768} + 64*k
  obtain ⟨t54, ht54, hrip54, hm54, hr54, hk54, hz54⟩ :=
    exec_evex_store64 (addrVal := Pout + 64 * k) (by decide) (by decide) (rip_norm hrip53) (fetch_windowNttPtr 380) decodeNttPtr_54
      (eaNat_base_idx_neg256 t53 _ 6 0 Pout k 256 (by rw [hr53_eq 6, hrsi]) (by rw [hr53_eq 0, hr0]) hk (by decide) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm53_eq]; exact accessible_sub _ hPout_r (by omega) (by omega)) (by rw [hm53_eq]; exact accessible_sub _ hPout_w (by omega) (by omega))
  obtain ⟨t55, ht55, hrip55, hm55, hr55, hk55, hz55⟩ :=
    exec_evex_store64 (addrVal := Pout + 64 * k + 256) (by decide) (by decide) (rip_norm hrip54) (fetch_windowNttPtr 388) decodeNttPtr_55
      (eaNat_base_idx_neg256 t54 _ 6 0 Pout k 512 (by rw [hr54, hr53_eq 6, hrsi]) (by rw [hr54, hr53_eq 0, hr0]) hk (by decide) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm54, accessible_writeLE, hm53_eq]; exact accessible_sub _ hPout_r (by omega) (by omega)) (by rw [hm54, accessible_writeLE, hm53_eq]; exact accessible_sub _ hPout_w (by omega) (by omega))
  obtain ⟨t56, ht56, hrip56, hm56, hr56, hk56, hz56⟩ :=
    exec_evex_store64 (addrVal := Pout + 64 * k + 512) (by decide) (by decide) (rip_norm hrip55) (fetch_windowNttPtr 396) decodeNttPtr_56
      (eaNat_base_idx_neg256 t55 _ 6 0 Pout k 768 (by rw [hr55, hr54, hr53_eq 6, hrsi]) (by rw [hr55, hr54, hr53_eq 0, hr0]) hk (by decide) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm55, accessible_writeLE, hm54, accessible_writeLE, hm53_eq]; exact accessible_sub _ hPout_r (by omega) (by omega)) (by rw [hm55, accessible_writeLE, hm54, accessible_writeLE, hm53_eq]; exact accessible_sub _ hPout_w (by omega) (by omega))
  obtain ⟨t57, ht57, hrip57, hm57, hr57, hk57, hz57⟩ :=
    exec_evex_store64 (addrVal := Pout + 64 * k + 768) (by decide) (by decide) (rip_norm hrip56) (fetch_windowNttPtr 404) decodeNttPtr_57
      (eaNat_base_idx_neg256 t56 _ 6 0 Pout k 1024 (by rw [hr56, hr55, hr54, hr53_eq 6, hrsi]) (by rw [hr56, hr55, hr54, hr53_eq 0, hr0]) hk (by decide) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm56, accessible_writeLE, hm55, accessible_writeLE, hm54, accessible_writeLE, hm53_eq]; exact accessible_sub _ hPout_r (by omega) (by omega)) (by rw [hm56, accessible_writeLE, hm55, accessible_writeLE, hm54, accessible_writeLE, hm53_eq]; exact accessible_sub _ hPout_w (by omega) (by omega))
  -- 58-59: add r0, 64; jne baseNttPtr + 96
  obtain ⟨t59, ht59, hrip59, hm59, hr59_0, hr59_ne, hk59, hz59⟩ :=
    exec_add64_jne (target := baseNttPtr + 96) (by decide) (by decide) (by decide)
      (rip_norm hrip57) (fetch_windowNttPtr 412) decodeNttPtr_58 (fetch_windowNttPtr 416) decodeNttPtr_59
      (by decide)
  have hr57_0 : t57.regs 0 = BitVec.ofNat 64 (2 ^ 64 - 256 + 64 * k) := by
    rw [hr57, hr56, hr55, hr54, hr53_eq 0, hr0]
  have hr59_0v : t59.regs 0 = BitVec.ofNat 64 (2 ^ 64 - 256 + 64 * (k + 1)) := by
    rw [hr59_0, hr57_0]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hrip59_eq : t59.rip = BitVec.ofNat 64 (if k + 1 < 4 then baseNttPtr + 96 else baseNttPtr + 422) := by
    rw [hrip59, hr57_0]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hm59_eq : t59.mem = (((s0.mem.writeLE (Pout + 64 * k) 64 (t53.zmm 11)).writeLE (Pout + 64 * (k + 4)) 64 (t53.zmm 10)).writeLE (Pout + 64 * (k + 8)) 64 (t53.zmm 12)).writeLE (Pout + 64 * (k + 12)) 64 (t53.zmm 8) := by
    rw [hm59, hm57, hm56, hm55, hm54, hm53_eq, hz56 8, hz55 8, hz54 8, hz55 12, hz54 12, hz54 10]
    simp only [show 64 * (k + 4) = 64 * k + 256 by omega, show 64 * (k + 8) = 64 * k + 512 by omega,
               show 64 * (k + 12) = 64 * k + 768 by omega, Nat.add_assoc]
  refine ⟨t59, ?_, hrip59_eq, ?_, hr59_0v, ?_, ?_, ?_, ?_⟩
  · simpa only [nttPass1IterTrace, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc] using ht10.trans ht11 |>.trans ht12 |>.trans ht13 |>.trans ht18 |>.trans ht21
      |>.trans ht22 |>.trans ht23 |>.trans ht28 |>.trans ht31 |>.trans ht32 |>.trans ht33
      |>.trans ht38 |>.trans ht41 |>.trans ht42 |>.trans ht43 |>.trans ht48 |>.trans ht51
      |>.trans ht52 |>.trans ht53 |>.trans ht54 |>.trans ht55 |>.trans ht56 |>.trans ht57
      |>.trans ht59
  · rw [hm59_eq]
    exact (((OutOnlyMod.refl s0.mem Pout).of_write64 (by omega)).of_write64 (by omega)).of_write64 (by omega) |>.of_write64 (by omega)
  · intro r h0
    rw [hr59_ne r h0, hr57, hr56, hr55, hr54, hr53_eq r]
  · intro m hm
    rw [hz59 m, hz57 m, hz56 m, hz55 m, hz54 m, hz53_ne m (by omega), hz52_ne m (by omega),
        hz51_ne m (by omega) (by omega) (by omega), hz48_ne m (by omega) (by omega) (by omega), hz43_lt8 m hm]
  · intro c hc hcm
    rw [hm59_eq]
    have hne : ∀ c' < 16, c' % 4 = k → Pin + 64 * c + 64 ≤ Pout + 64 * c' ∨ Pout + 64 * c' + 64 ≤ Pin + 64 * c := by
      intro c' hc' hcm'
      rcases hdisj with rfl | hlt | hgt
      · have : c ≠ c' := by omega
        omega
      · left; omega
      · right; omega
    exact memChunk32_of_write_disjoint (hne (k + 12) (by omega) (by omega))
      (memChunk32_of_write_disjoint (hne (k + 8) (by omega) (by omega))
        (memChunk32_of_write_disjoint (hne (k + 4) (by omega) (by omega))
          (memChunk32_of_write_disjoint (hne k (by omega) (by omega)) (hIn c hc (by omega)))))
  · intro c hc hcm
    rw [hm59_eq]
    by_cases hck : c % 4 = k
    · have hcases : c = k ∨ c = k + 4 ∨ c = k + 8 ∨ c = k + 12 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact memChunk32_of_write_disjoint (by omega)
          (memChunk32_of_write_disjoint (by omega)
            (memChunk32_of_write_disjoint (by omega)
              (memChunk32_of_write64_zmm hL1_k_at53)))
      · exact memChunk32_of_write_disjoint (by omega)
          (memChunk32_of_write_disjoint (by omega)
            (memChunk32_of_write64_zmm hL1_k4_at53))
      · exact memChunk32_of_write_disjoint (by omega)
          (memChunk32_of_write64_zmm hL1_k8)
      · exact memChunk32_of_write64_zmm hL1_k12
    · exact memChunk32_of_write_disjoint (by omega)
        (memChunk32_of_write_disjoint (by omega)
          (memChunk32_of_write_disjoint (by omega)
            (memChunk32_of_write_disjoint (by omega)
              (hOut c hc (by omega)))))

private theorem ntt_pass1_loop
    (s0 : State) (Pin Pout : Nat) (f : Nat → BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 (baseNttPtr + 96))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 (2 ^ 64 - 256 + 64 * 0))
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hPin_hi : Pin + 1024 ≤ 2 ^ 47)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hPin_r : s0.mem.accessible Pin 1024 false = true)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hdisj : Pin = Pout ∨ Pin + 1024 ≤ Pout ∨ Pout + 1024 ≤ Pin)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz2 : ZmmEven32 s0 2 (fun _ => mlDsaZetaBar 1))
    (hz3 : Zmm32 s0 3 (fun _ => mlDsaZetaStd 1))
    (hz4 : ZmmEven32 s0 4 (fun _ => mlDsaZetaBar 2))
    (hz5 : Zmm32 s0 5 (fun _ => mlDsaZetaStd 2))
    (hz6 : ZmmEven32 s0 6 (fun _ => mlDsaZetaBar 3))
    (hz7 : Zmm32 s0 7 (fun _ => mlDsaZetaStd 3))
    (hArr : MemArray32 s0.mem Pin f) :
    ∃ s1, ExecTo 200 s0 s1
      (nttPass1IterTrace Pin Pout 0 ++ nttPass1IterTrace Pin Pout 1 ++
       nttPass1IterTrace Pin Pout 2 ++ nttPass1IterTrace Pin Pout 3) ∧
      s1.rip = BitVec.ofNat 64 (baseNttPtr + 422) ∧
      OutOnlyMod s0.mem s1.mem Pout ∧
      (∀ r, r ≠ 0 → s1.regs r = s0.regs r) ∧
      ZmmHi32Mask s1 0 ∧
      Zmm32 s1 1 (fun _ => negQ32) ∧
      MemArray32 s1.mem Pout (fwdL1 f) := by
  obtain ⟨s1, ht1, hrip1, hm1, hr1_0, hr1_ne, hz1_lt8, hIn1, hOut1⟩ :=
    ntt_pass1_iter s0 Pin Pout 0 f (by decide) hrip hr0 hrdi hrsi hPin_hi hPout_hi hPin_r hPout_r hPout_w hdisj
      hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 (fun c hc _ => hArr c hc) (fun c _ h => by omega)
  obtain ⟨s2, ht2, hrip2, hm2, hr2_0, hr2_ne, hz2_lt8, hIn2, hOut2⟩ :=
    ntt_pass1_iter s1 Pin Pout 1 f (by decide) (by simpa using hrip1) hr1_0
      (by rw [hr1_ne 7 (by decide), hrdi])
      (by rw [hr1_ne 6 (by decide), hrsi])
      hPin_hi hPout_hi (by rw [hm1.1]; exact hPin_r) (by rw [hm1.1]; exact hPout_r) (by rw [hm1.1]; exact hPout_w) hdisj
      (by unfold ZmmHi32Mask; rw [hz1_lt8 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (hz1_lt8 1 (by decide)))
      (ZmmEven32.of_zmm_eq hz2 (hz1_lt8 2 (by decide)))
      (Zmm32.of_zmm_eq hz3 (hz1_lt8 3 (by decide)))
      (ZmmEven32.of_zmm_eq hz4 (hz1_lt8 4 (by decide)))
      (Zmm32.of_zmm_eq hz5 (hz1_lt8 5 (by decide)))
      (ZmmEven32.of_zmm_eq hz6 (hz1_lt8 6 (by decide)))
      (Zmm32.of_zmm_eq hz7 (hz1_lt8 7 (by decide)))
      hIn1 hOut1
  obtain ⟨s3, ht3, hrip3, hm3, hr3_0, hr3_ne, hz3_lt8, hIn3, hOut3⟩ :=
    ntt_pass1_iter s2 Pin Pout 2 f (by decide) (by simpa using hrip2) hr2_0
      (by rw [hr2_ne 7 (by decide), hr1_ne 7 (by decide), hrdi])
      (by rw [hr2_ne 6 (by decide), hr1_ne 6 (by decide), hrsi])
      hPin_hi hPout_hi (by rw [hm2.1, hm1.1]; exact hPin_r) (by rw [hm2.1, hm1.1]; exact hPout_r) (by rw [hm2.1, hm1.1]; exact hPout_w) hdisj
      (by unfold ZmmHi32Mask; rw [hz2_lt8 0 (by decide), hz1_lt8 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (by rw [hz2_lt8 1 (by decide), hz1_lt8 1 (by decide)]))
      (ZmmEven32.of_zmm_eq hz2 (by rw [hz2_lt8 2 (by decide), hz1_lt8 2 (by decide)]))
      (Zmm32.of_zmm_eq hz3 (by rw [hz2_lt8 3 (by decide), hz1_lt8 3 (by decide)]))
      (ZmmEven32.of_zmm_eq hz4 (by rw [hz2_lt8 4 (by decide), hz1_lt8 4 (by decide)]))
      (Zmm32.of_zmm_eq hz5 (by rw [hz2_lt8 5 (by decide), hz1_lt8 5 (by decide)]))
      (ZmmEven32.of_zmm_eq hz6 (by rw [hz2_lt8 6 (by decide), hz1_lt8 6 (by decide)]))
      (Zmm32.of_zmm_eq hz7 (by rw [hz2_lt8 7 (by decide), hz1_lt8 7 (by decide)]))
      hIn2 hOut2
  obtain ⟨s4, ht4, hrip4, hm4, hr4_0, hr4_ne, hz4_lt8, _, hOut4⟩ :=
    ntt_pass1_iter s3 Pin Pout 3 f (by decide) (by simpa using hrip3) hr3_0
      (by rw [hr3_ne 7 (by decide), hr2_ne 7 (by decide), hr1_ne 7 (by decide), hrdi])
      (by rw [hr3_ne 6 (by decide), hr2_ne 6 (by decide), hr1_ne 6 (by decide), hrsi])
      hPin_hi hPout_hi (by rw [hm3.1, hm2.1, hm1.1]; exact hPin_r) (by rw [hm3.1, hm2.1, hm1.1]; exact hPout_r) (by rw [hm3.1, hm2.1, hm1.1]; exact hPout_w) hdisj
      (by unfold ZmmHi32Mask; rw [hz3_lt8 0 (by decide), hz2_lt8 0 (by decide), hz1_lt8 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (by rw [hz3_lt8 1 (by decide), hz2_lt8 1 (by decide), hz1_lt8 1 (by decide)]))
      (ZmmEven32.of_zmm_eq hz2 (by rw [hz3_lt8 2 (by decide), hz2_lt8 2 (by decide), hz1_lt8 2 (by decide)]))
      (Zmm32.of_zmm_eq hz3 (by rw [hz3_lt8 3 (by decide), hz2_lt8 3 (by decide), hz1_lt8 3 (by decide)]))
      (ZmmEven32.of_zmm_eq hz4 (by rw [hz3_lt8 4 (by decide), hz2_lt8 4 (by decide), hz1_lt8 4 (by decide)]))
      (Zmm32.of_zmm_eq hz5 (by rw [hz3_lt8 5 (by decide), hz2_lt8 5 (by decide), hz1_lt8 5 (by decide)]))
      (ZmmEven32.of_zmm_eq hz6 (by rw [hz3_lt8 6 (by decide), hz2_lt8 6 (by decide), hz1_lt8 6 (by decide)]))
      (Zmm32.of_zmm_eq hz7 (by rw [hz3_lt8 7 (by decide), hz2_lt8 7 (by decide), hz1_lt8 7 (by decide)]))
      hIn3 hOut3
  refine ⟨s4, ?_, by simpa using hrip4, hm1.trans hm2 |>.trans hm3 |>.trans hm4, ?_, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using ht1.trans ht2 |>.trans ht3 |>.trans ht4
  · intro r h0
    rw [hr4_ne r h0, hr3_ne r h0, hr2_ne r h0, hr1_ne r h0]
  · unfold ZmmHi32Mask; rw [hz4_lt8 0 (by decide), hz3_lt8 0 (by decide), hz2_lt8 0 (by decide), hz1_lt8 0 (by decide)]; exact hz0
  · exact Zmm32.of_zmm_eq hz1 (by rw [hz4_lt8 1 (by decide), hz3_lt8 1 (by decide), hz2_lt8 1 (by decide), hz1_lt8 1 (by decide)])
  · intro c hc; exact hOut4 c hc (by omega)

/-! ## Pass-2 prologue (8 steps: baseNttPtr + 422 -> baseNttPtr + 480) -/

private theorem ntt_pass2_prologue
    (s0 : State)
    (hrip : s0.rip = BitVec.ofNat 64 (baseNttPtr + 422))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32)) :
    ∃ s1, ExecTo 8 s0 s1 nttPass2PrologueTrace ∧
      s1.rip = BitVec.ofNat 64 (baseNttPtr + 480) ∧ s1.mem = s0.mem ∧
      s1.regs 0 = BitVec.ofNat 64 0 ∧ s1.regs 1 = BitVec.ofNat 64 0 ∧
      (∀ r, r ≠ 0 → r ≠ 1 → s1.regs r = s0.regs r) ∧
      ZmmHi32Mask s1 0 ∧
      Zmm32 s1 1 (fun _ => negQ32) ∧
      Zmm32 s1 2 fwdPermt2dLo ∧
      Zmm32 s1 3 fwdPermt2dHi ∧
      Zmm32 s1 4 (fun _ => half23) ∧
      s1.zmm 5 = 0 ∧
      Zmm32 s1 6 (fun _ => posQ32) := by
  obtain ⟨t60, ht60, hrip60, hm60, hk60, hr60_0, hr60_ne, hz60⟩ :=
    exec_xor32_self (by decide) (by decide) hrip (fetch_windowNttPtr 422) decodeNttPtr_60
  obtain ⟨t61, ht61, hrip61, hm61, hr61, hk61, hz61_2, hz61_ne⟩ :=
    exec_evex_load64 (by decide) (by decide) (rip_norm hrip60) (fetch_windowNttPtr 424) decodeNttPtr_61
      (eaNat_rip _ (baseNttPtr + 434) 18446744073709531758 (roBase + 512) (by decide))
      (fun _ => by decide) (by decide) (by rw [hm60]; exact hro.accessible (by decide))
  obtain ⟨t62, ht62, hrip62, hm62, hr62, hk62, hz62_3, hz62_ne⟩ :=
    exec_evex_load64 (by decide) (by decide) (rip_norm hrip61) (fetch_windowNttPtr 434) decodeNttPtr_62
      (eaNat_rip _ (baseNttPtr + 444) 18446744073709531812 (roBase + 576) (by decide))
      (fun _ => by decide) (by decide) (by rw [hm61, hm60]; exact hro.accessible (by decide))
  obtain ⟨t63, ht63, hrip63, hm63, hr63, hk63, hz63_4, hz63_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip62) (fetch_windowNttPtr 444) decodeNttPtr_63
      (eaNat_rip _ (baseNttPtr + 454) 18446744073709531234 (roBase + 8) (by decide))
      (by decide) (by rw [hm62, hm61, hm60]; exact hro.accessible (by decide))
  obtain ⟨t64, ht64, hrip64, hm64, hr64, hk64, hz64_5, hz64_ne⟩ :=
    exec_vpxor_zero (by decide) (by decide) (rip_norm hrip63) (fetch_windowNttPtr 454) decodeNttPtr_64
  obtain ⟨t65, ht65, hrip65, hm65, hr65, hk65, hz65_6, hz65_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip64) (fetch_windowNttPtr 458) decodeNttPtr_65
      (eaNat_rip _ (baseNttPtr + 468) 18446744073709531292 (roBase + 80) (by decide))
      (by decide) (by rw [hm64, hm63, hm62, hm61, hm60]; exact hro.accessible (by decide))
  obtain ⟨t66, ht66, hrip66, hm66, hk66, hr66_1, hr66_ne, hz66⟩ :=
    exec_xor32_self (by decide) (by decide) (rip_norm hrip65) (fetch_windowNttPtr 468) decodeNttPtr_66
  obtain ⟨t67, ht67, hrip67, hm67, hr67, hk67, hz67⟩ :=
    exec_nop (by decide) (by decide) (rip_norm hrip66) (fetch_windowNttPtr 470) decodeNttPtr_67
  refine ⟨t67, ?_, rip_norm hrip67, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ht60.trans ht61 |>.trans ht62 |>.trans ht63 |>.trans ht64 |>.trans ht65 |>.trans ht66 |>.trans ht67
  · rw [hm67, hm66, hm65, hm64, hm63, hm62, hm61, hm60]
  · rw [hr67, hr66_ne 0 (by decide), hr65, hr64, hr63, hr62, hr61]; exact hr60_0
  · rw [hr67]; exact hr66_1
  · intro r h0 h1; rw [hr67, hr66_ne r h1, hr65, hr64, hr63, hr62, hr61]; exact hr60_ne r h0
  · unfold ZmmHi32Mask; rw [hz67 0, hz66 0, hz65_ne 0 (by decide), hz64_ne 0 (by decide), hz63_ne 0 (by decide), hz62_ne 0 (by decide), hz61_ne 0 (by decide), hz60 0]; exact hz0
  · exact Zmm32.of_zmm_eq hz1 (by rw [hz67 1, hz66 1, hz65_ne 1 (by decide), hz64_ne 1 (by decide), hz63_ne 1 (by decide), hz62_ne 1 (by decide), hz61_ne 1 (by decide), hz60 1])
  · intro j hj; rw [hz67 2, hz66 2, hz65_ne 2 (by decide), hz64_ne 2 (by decide), hz63_ne 2 (by decide), hz62_ne 2 (by decide), hz61_2, hm60]
    exact rodata_load64_zmm32 hro (by decide) ro_fwdPermt2dLo j hj
  · intro j hj; rw [hz67 3, hz66 3, hz65_ne 3 (by decide), hz64_ne 3 (by decide), hz63_ne 3 (by decide), hz62_3, hm61, hm60]
    exact rodata_load64_zmm32 hro (by decide) ro_fwdPermt2dHi j hj
  · intro j hj; rw [hz67 4, hz66 4, hz65_ne 4 (by decide), hz64_ne 4 (by decide), hz63_4, hm62, hm61, hm60]
    exact rodata_bcast32_zmm32 hro (by decide) ro_half23 j hj
  · rw [hz67 5, hz66 5, hz65_ne 5 (by decide), hz64_5]
  · intro j hj; rw [hz67 6, hz66 6, hz65_6, hm64, hm63, hm62, hm61, hm60]
    exact rodata_bcast32_zmm32 hro (by decide) ro_posQ32 j hj

/-! ## Pass-2 loop sub-blocks (layers 2–7 + reduce + canonical, 200 steps/iter, k = 0..3) -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
private theorem ntt_pass2_l2_l3a
    (s0 : State) (Pout k : Nat) (f : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseNttPtr + 480))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 (4 * k))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hArr : ∀ c < 4, MemChunk32 s0.mem Pout (4 * k + c) (fun j => fwdL1 f (16 * (4 * k + c) + j))) :
    ∃ s1, ExecTo 37 s0 s1 (nttPass2L2L3aTrace Pout k) ∧
      s1.rip = BitVec.ofNat 64 (baseNttPtr + 736) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m < 7, s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 10 (fun j => fwdL3 f (64 * k + j)) ∧
      Zmm32 s1 8  (fun j => fwdL3 f (64 * k + 16 + j)) ∧
      Zmm32 s1 7  (fun j => fwdL2 f (64 * k + 32 + j)) ∧
      Zmm32 s1 9  (fun j => fwdL2 f (64 * k + 48 + j)) := by
  -- 75-77: load zmm7, zmm8, zmm9 from Pout + 256*k + {0, 64, 128}
  obtain ⟨t75, ht75, hrip75, hm75, hr75, hk75, hz75_7, hz75_ne⟩ :=
    exec_evex_load64 (addrVal := Pout + 256 * k) (by decide) (by decide) hrip (fetch_windowNttPtr 480) decodeNttPtr_68
      (eaNat_base_idx_scale1_disp s0 _ 6 1 Pout (128 * k) 0 hrsi hr1 (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (accessible_sub _ hPout_r (by omega) (by omega))
  obtain ⟨t76, ht76, hrip76, hm76, hr76, hk76, hz76_8, hz76_ne⟩ :=
    exec_evex_load64 (addrVal := Pout + 256 * k + 64) (by decide) (by decide) (rip_norm hrip75) (fetch_windowNttPtr 487) decodeNttPtr_69
      (eaNat_base_idx_scale1_disp t75 _ 6 1 Pout (128 * k) 64 (by rw [hr75, hrsi]) (by rw [hr75, hr1]) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm75]; exact accessible_sub _ hPout_r (by omega) (by omega))
  obtain ⟨t77, ht77, hrip77, hm77, hr77, hk77, hz77_9, hz77_ne⟩ :=
    exec_evex_load64 (addrVal := Pout + 256 * k + 128) (by decide) (by decide) (rip_norm hrip76) (fetch_windowNttPtr 495) decodeNttPtr_70
      (eaNat_base_idx_scale1_disp t76 _ 6 1 Pout (128 * k) 128 (by rw [hr76, hr75, hrsi]) (by rw [hr76, hr75, hr1]) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm76, hm75]; exact accessible_sub _ hPout_r (by omega) (by omega))
  -- 78: bcast32 zmm10 from [r0 + 2098408] = roBase + 872 + 4*k
  obtain ⟨t78, ht78, hrip78, hm78, hr78, hk78, hz78_10, hz78_ne⟩ :=
    exec_evex_bcast_mem (addrVal := roBase + 872 + 4 * k) (by decide) (by decide) (rip_norm hrip77) (fetch_windowNttPtr 503) decodeNttPtr_71
      (eaNat_base_disp t77 _ 0 (4 * k) 2098408 (by rw [hr77, hr76, hr75, hr0]) (by omega) |>.trans (by unfold roBase; omega))
      (by unfold roBase; omega) (by rw [hm77, hm76, hm75]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  -- 79: load zmm11 from Pout + 256*k + 192
  obtain ⟨t79, ht79, hrip79, hm79, hr79, hk79, hz79_11, hz79_ne⟩ :=
    exec_evex_load64 (addrVal := Pout + 256 * k + 192) (by decide) (by decide) (rip_norm hrip78) (fetch_windowNttPtr 513) decodeNttPtr_72
      (eaNat_base_idx_scale1_disp t78 _ 6 1 Pout (128 * k) 192 (by rw [hr78, hr77, hr76, hr75, hrsi]) (by rw [hr78, hr77, hr76, hr75, hr1]) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm78, hm77, hm76, hm75]; exact accessible_sub _ hPout_r (by omega) (by omega))
  -- 80: bcast32 zmm12 from [r0 + 2099432] = roBase + 1896 + 4*k
  obtain ⟨t80, ht80, hrip80, hm80, hr80, hk80, hz80_12, hz80_ne⟩ :=
    exec_evex_bcast_mem (addrVal := roBase + 1896 + 4 * k) (by decide) (by decide) (rip_norm hrip79) (fetch_windowNttPtr 521) decodeNttPtr_73
      (eaNat_base_disp t79 _ 0 (4 * k) 2099432 (by rw [hr79, hr78, hr77, hr76, hr75, hr0]) (by omega) |>.trans (by unfold roBase; omega))
      (by unfold roBase; omega) (by rw [hm79, hm78, hm77, hm76, hm75]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  have hm80_eq : t80.mem = s0.mem := by rw [hm80, hm79, hm78, hm77, hm76, hm75]
  have hr80_eq : t80.regs = s0.regs := by rw [hr80, hr79, hr78, hr77, hr76, hr75]
  have hz80_lt7 : ∀ m < 7, t80.zmm m = s0.zmm m := fun m hm => by
    rw [hz80_ne m (by omega), hz79_ne m (by omega), hz78_ne m (by omega), hz77_ne m (by omega), hz76_ne m (by omega), hz75_ne m (by omega)]
  have hZ7 : Zmm32 t80 7 (fun j => fwdL1 f (64 * k + j)) := by
    rw [Zmm32, hz80_ne 7 (by decide), hz79_ne 7 (by decide), hz78_ne 7 (by decide), hz77_ne 7 (by decide), hz76_ne 7 (by decide), hz75_7]
    have h := zmm32_of_load64 (hArr 0 (by decide))
    simpa only [show 64 * (4 * k + 0) = 256 * k by omega, show 16 * (4 * k + 0) = 64 * k by omega] using h
  have hZ8 : Zmm32 t80 8 (fun j => fwdL1 f (64 * k + 16 + j)) := by
    rw [Zmm32, hz80_ne 8 (by decide), hz79_ne 8 (by decide), hz78_ne 8 (by decide), hz77_ne 8 (by decide), hz76_8, hm75]
    have h := zmm32_of_load64 (hArr 1 (by decide))
    simpa only [show 64 * (4 * k + 1) = 256 * k + 64 by omega, show 16 * (4 * k + 1) = 64 * k + 16 by omega, Nat.add_assoc] using h
  have hZ9 : Zmm32 t80 9 (fun j => fwdL1 f (64 * k + 32 + j)) := by
    rw [Zmm32, hz80_ne 9 (by decide), hz79_ne 9 (by decide), hz78_ne 9 (by decide), hz77_9, hm76, hm75]
    have h := zmm32_of_load64 (hArr 2 (by decide))
    simpa only [show 64 * (4 * k + 2) = 256 * k + 128 by omega, show 16 * (4 * k + 2) = 64 * k + 32 by omega, Nat.add_assoc] using h
  have hZ11 : Zmm32 t80 11 (fun j => fwdL1 f (64 * k + 48 + j)) := by
    rw [Zmm32, hz80_ne 11 (by decide), hz79_11, hm78, hm77, hm76, hm75]
    have h := zmm32_of_load64 (hArr 3 (by decide))
    simpa only [show 64 * (4 * k + 3) = 256 * k + 192 by omega, show 16 * (4 * k + 3) = 64 * k + 48 by omega, Nat.add_assoc] using h
  have hZ10 : Zmm32 t80 10 (fun _ => mlDsaZetaStd (4 + k)) := by
    rw [Zmm32, hz80_ne 10 (by decide), hz79_ne 10 (by decide), hz78_10, hm77, hm76, hm75]
    simpa only [Nat.add_assoc] using rodata_bcast32_zmm32 hro (off := 872 + 4 * k) (by unfold roLen; omega) (ro_zetas_std_4_15 k (by omega))
  have hZ12 : Zmm32 t80 12 (fun _ => mlDsaZetaBar (4 + k)) := by
    rw [Zmm32, hz80_12, hm79, hm78, hm77, hm76, hm75]
    simpa only [Nat.add_assoc] using rodata_bcast32_zmm32 hro (off := 1896 + 4 * k) (by unfold roLen; omega) (ro_zetas_bar_4_15 k (by omega))
  -- 81-85: qhat5 (zmm9 * zmm12 -> zmm13)
  obtain ⟨t85, ht85, hrip85, hm85, hr85, hk85, hQ85, hz85_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => mlDsaZetaBar (4 + k)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip80)
      (fetch_windowNttPtr 531) decodeNttPtr_74 (fetch_windowNttPtr 537) decodeNttPtr_75
      (fetch_windowNttPtr 544) decodeNttPtr_76 (fetch_windowNttPtr 550) decodeNttPtr_77
      (fetch_windowNttPtr 557) decodeNttPtr_78
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hZ9 hZ12.toEven (fun _ _ => rfl)
      (by unfold ZmmHi32Mask; rw [hz80_lt7 0 (by decide)]; exact hz0)
  -- 86-88: tail3_rr (zmm9 * zmm10 + zmm13 * negQ -> zmm9)
  obtain ⟨t88, ht88, hrip88, hm88, hr88, hk88, hT88, hz88_ne⟩ :=
    exec_shoup_tail3_rr (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip85)
      (fetch_windowNttPtr 564) decodeNttPtr_79 (fetch_windowNttPtr 570) decodeNttPtr_80
      (fetch_windowNttPtr 576) decodeNttPtr_81
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hZ9 (hz85_ne 9 (by decide) (by decide) (by decide)))
      (Zmm32.of_zmm_eq hZ10 (hz85_ne 10 (by decide) (by decide) (by decide)))
      hQ85
      (Zmm32.of_zmm_eq hz1 (by rw [hz85_ne 1 (by decide) (by decide) (by decide), hz80_lt7 1 (by decide)]))
  -- 89-90: add zmm13, zmm9, zmm7; sub zmm7, zmm7, zmm9
  obtain ⟨t89, ht89, hrip89, hm89, hr89, hk89, hz89_13, hz89_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip88) (fetch_windowNttPtr 582) decodeNttPtr_82 rfl
  obtain ⟨t90, ht90, hrip90, hm90, hr90, hk90, hz90_7, hz90_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip89) (fetch_windowNttPtr 588) decodeNttPtr_83 rfl
  have hZ7_at88 : Zmm32 t88 7 (fun j => fwdL1 f (64 * k + j)) :=
    Zmm32.of_zmm_eq hZ7 (by rw [hz88_ne 7 (by decide) (by decide) (by decide), hz85_ne 7 (by decide) (by decide) (by decide)])
  have hL2_0 : Zmm32 t90 13 (fun j => fwdL2 f (64 * k + j)) := by
    intro j hj; rw [hz90_ne 13 (by decide), hz89_13]
    rw [lane32_add (t88.zmm 13) (t88.zmm 9) (t88.zmm 7) _ _ hT88 hZ7_at88 j hj]; congr 1
    rw [BitVec.add_comm]; unfold fwdL2
    dsimp only; rw [scalarFwdLayer_lo (by omega)]; simp [show 64 * k + j + 32 = 64 * k + 32 + j by omega, show (64 * k + j) / 64 = k by omega]
  have hL2_2 : Zmm32 t90 7 (fun j => fwdL2 f (64 * k + 32 + j)) := by
    intro j hj; rw [hz90_7]
    rw [lane32_sub (t89.zmm 7) (t89.zmm 7) (t89.zmm 9) _ _
      (Zmm32.of_zmm_eq hZ7_at88 (hz89_ne 7 (by decide)))
      (Zmm32.of_zmm_eq hT88 (hz89_ne 9 (by decide))) j hj]; congr 1; unfold fwdL2
    dsimp only; rw [scalarFwdLayer_hi (by omega)]; simp [show 64 * k + 32 + j - 32 = 64 * k + j by omega, show (64 * k + 32 + j) / 64 = k by omega]
  have hz90_lt7 : ∀ m < 7, t90.zmm m = s0.zmm m := fun m hm => by
    rw [hz90_ne m (by omega), hz89_ne m (by omega), hz88_ne m (by omega) (by omega) (by omega), hz85_ne m (by omega) (by omega) (by omega), hz80_lt7 m hm]
  have hZ11_at90 : Zmm32 t90 11 (fun j => fwdL1 f (64 * k + 48 + j)) :=
    Zmm32.of_zmm_eq hZ11 (by rw [hz90_ne 11 (by decide), hz89_ne 11 (by decide), hz88_ne 11 (by decide) (by decide) (by decide), hz85_ne 11 (by decide) (by decide) (by decide)])
  have hZ12_at90 : Zmm32 t90 12 (fun _ => mlDsaZetaBar (4 + k)) :=
    Zmm32.of_zmm_eq hZ12 (by rw [hz90_ne 12 (by decide), hz89_ne 12 (by decide), hz88_ne 12 (by decide) (by decide) (by decide), hz85_ne 12 (by decide) (by decide) (by decide)])
  -- 91-95: qhat5 (zmm11 * zmm12 -> zmm9)
  obtain ⟨t95, ht95, hrip95, hm95, hr95, hk95, hQ95, hz95_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => mlDsaZetaBar (4 + k)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip90)
      (fetch_windowNttPtr 594) decodeNttPtr_84 (fetch_windowNttPtr 600) decodeNttPtr_85
      (fetch_windowNttPtr 607) decodeNttPtr_86 (fetch_windowNttPtr 613) decodeNttPtr_87
      (fetch_windowNttPtr 620) decodeNttPtr_88
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hZ11_at90 hZ12_at90.toEven (fun _ _ => rfl)
      (by unfold ZmmHi32Mask; rw [hz90_lt7 0 (by decide)]; exact hz0)
  -- 96-98: tail3_rr (zmm10 * zmm11 + zmm9 * negQ -> zmm9)
  obtain ⟨t98, ht98, hrip98, hm98, hr98, hk98, hT98, hz98_ne⟩ :=
    exec_shoup_tail3_rr (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip95)
      (fetch_windowNttPtr 627) decodeNttPtr_89 (fetch_windowNttPtr 633) decodeNttPtr_90
      (fetch_windowNttPtr 639) decodeNttPtr_91
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hZ11_at90 (hz95_ne 11 (by decide) (by decide) (by decide)))
      (Zmm32.of_zmm_eq hZ10 (by rw [hz95_ne 10 (by decide) (by decide) (by decide), hz90_ne 10 (by decide), hz89_ne 10 (by decide), hz88_ne 10 (by decide) (by decide) (by decide), hz85_ne 10 (by decide) (by decide) (by decide)]))
      hQ95
      (Zmm32.of_zmm_eq hz1 (by rw [hz95_ne 1 (by decide) (by decide) (by decide), hz90_lt7 1 (by decide)]))
  -- 99: add zmm10, zmm9, zmm8
  obtain ⟨t99, ht99, hrip99, hm99, hr99, hk99, hz99_10, hz99_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip98) (fetch_windowNttPtr 645) decodeNttPtr_92 rfl
  -- 100: bcast32 zmm11 from [r0 + r0 + 2099448] = roBase + 1912 + 8*k
  have hm99_eq : t99.mem = s0.mem := by rw [hm99, hm98, hm95, hm90, hm89, hm88, hm85, hm80_eq]
  have hr99_eq : t99.regs = s0.regs := by rw [hr99, hr98, hr95, hr90, hr89, hr88, hr85, hr80_eq]
  obtain ⟨t100, ht100, hrip100, hm100, hr100, hk100, hz100_11, hz100_ne⟩ :=
    exec_evex_bcast_mem (addrVal := roBase + 1912 + 8 * k) (by decide) (by decide) (rip_norm hrip99) (fetch_windowNttPtr 651) decodeNttPtr_93
      (eaNat_base_idx_scale0_disp t99 _ 0 0 (4 * k) (4 * k) 2099448 (by rw [hr99_eq, hr0]) (by rw [hr99_eq, hr0]) (by omega) |>.trans (by unfold roBase; omega))
      (by unfold roBase; omega) (by rw [hm99_eq]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  -- 101: sub zmm9, zmm8, zmm9
  obtain ⟨t101, ht101, hrip101, hm101, hr101, hk101, hz101_9, hz101_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip100) (fetch_windowNttPtr 662) decodeNttPtr_94 rfl
  have hZ8_at98 : Zmm32 t98 8 (fun j => fwdL1 f (64 * k + 16 + j)) :=
    Zmm32.of_zmm_eq hZ8 (by rw [hz98_ne 8 (by decide) (by decide) (by decide), hz95_ne 8 (by decide) (by decide) (by decide), hz90_ne 8 (by decide), hz89_ne 8 (by decide), hz88_ne 8 (by decide) (by decide) (by decide), hz85_ne 8 (by decide) (by decide) (by decide)])
  have hL2_1 : Zmm32 t101 10 (fun j => fwdL2 f (64 * k + 16 + j)) := by
    intro j hj; rw [hz101_ne 10 (by decide), hz100_ne 10 (by decide), hz99_10]
    rw [lane32_add (t98.zmm 10) (t98.zmm 9) (t98.zmm 8) _ _ hT98 hZ8_at98 j hj]; congr 1
    rw [BitVec.add_comm]; unfold fwdL2
    dsimp only; rw [scalarFwdLayer_lo (by omega)]; simp [show 64 * k + 16 + j + 32 = 64 * k + 48 + j by omega, show (64 * k + 16 + j) / 64 = k by omega]
  have hL2_3 : Zmm32 t101 9 (fun j => fwdL2 f (64 * k + 48 + j)) := by
    intro j hj; rw [hz101_9]
    rw [lane32_sub (t100.zmm 9) (t100.zmm 8) (t100.zmm 9) _ _
      (Zmm32.of_zmm_eq hZ8_at98 (by rw [hz100_ne 8 (by decide), hz99_ne 8 (by decide)]))
      (Zmm32.of_zmm_eq hT98 (by rw [hz100_ne 9 (by decide), hz99_ne 9 (by decide)])) j hj]; congr 1; unfold fwdL2
    dsimp only; rw [scalarFwdLayer_hi (by omega)]; simp [show 64 * k + 48 + j - 32 = 64 * k + 16 + j by omega, show (64 * k + 48 + j) / 64 = k by omega]
  have hZ11_zb : Zmm32 t101 11 (fun _ => mlDsaZetaBar (8 + 2 * k)) := by
    rw [Zmm32, hz101_ne 11 (by decide), hz100_11, hm99_eq]
    have h := rodata_bcast32_zmm32 hro (off := 1896 + 4 * (4 + 2 * k)) (by unfold roLen; omega) (ro_zetas_bar_4_15 (4 + 2 * k) (by omega))
    simpa only [show 1896 + 4 * (4 + 2 * k) = 1912 + 8 * k by omega, show 4 + (4 + 2 * k) = 8 + 2 * k by omega, Nat.add_assoc] using h
  have hz101_lt7 : ∀ m < 7, t101.zmm m = s0.zmm m := fun m hm => by
    rw [hz101_ne m (by omega), hz100_ne m (by omega), hz99_ne m (by omega), hz98_ne m (by omega) (by omega) (by omega), hz95_ne m (by omega) (by omega) (by omega), hz90_lt7 m hm]
  -- 102-106: qhat5 (zmm10 * zmm11 -> zmm8)
  obtain ⟨t106, ht106, hrip106, hm106, hr106, hk106, hQ106, hz106_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => mlDsaZetaBar (8 + 2 * k)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip101)
      (fetch_windowNttPtr 668) decodeNttPtr_95 (fetch_windowNttPtr 674) decodeNttPtr_96
      (fetch_windowNttPtr 681) decodeNttPtr_97 (fetch_windowNttPtr 687) decodeNttPtr_98
      (fetch_windowNttPtr 694) decodeNttPtr_99
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hL2_1 hZ11_zb.toEven (fun _ _ => rfl)
      (by unfold ZmmHi32Mask; rw [hz101_lt7 0 (by decide)]; exact hz0)
  -- 107-109: tail3_mem (zmm10 * [r0+r0+2098424] + zmm8 * negQ -> zmm8)
  have hm106_eq : t106.mem = s0.mem := by rw [hm106, hm101, hm100, hm99_eq]
  have hr106_eq : t106.regs = s0.regs := by rw [hr106, hr101, hr100, hr99_eq]
  obtain ⟨t109, ht109, hrip109, hm109, hr109, hk109, hT109, hz109_ne⟩ :=
    exec_shoup_tail3_mem (addrVal := roBase + 888 + 8 * k) (fz := fun _ => mlDsaZetaStd (8 + 2 * k)) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip106)
      (fetch_windowNttPtr 701) decodeNttPtr_100 (fetch_windowNttPtr 712) decodeNttPtr_101
      (fetch_windowNttPtr 718) decodeNttPtr_102
      (eaNat_base_idx_scale0_disp t106 _ 0 0 (4 * k) (4 * k) 2098424 (by rw [hr106_eq, hr0]) (by rw [hr106_eq, hr0]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inr rfl) (by rw [show (if 32 ≠ 0 then 32 / 8 else 64) = 4 from rfl]; unfold roBase; omega)
      (by rw [show (if 32 ≠ 0 then 32 / 8 else 64) = 4 from rfl, hm106_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by
        intro j hj; change elem (ExecEVEX.repl 32 512 (t106.mem.readLE _ 4)) 32 j = _; rw [hm106_eq]
        have h := rodata_bcast32_elem hro (off := 872 + 4 * (4 + 2 * k)) (by unfold roLen; omega) (ro_zetas_std_4_15 (4 + 2 * k) (by omega)) j hj
        simpa only [show 872 + 4 * (4 + 2 * k) = 888 + 8 * k by omega, show 4 + (4 + 2 * k) = 8 + 2 * k by omega, Nat.add_assoc] using h)
      (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hL2_1 (hz106_ne 10 (by decide) (by decide) (by decide)))
      hQ106
      (Zmm32.of_zmm_eq hz1 (by rw [hz106_ne 1 (by decide) (by decide) (by decide), hz101_lt7 1 (by decide)]))
  -- 110-111: add zmm10, zmm8, zmm13; sub zmm8, zmm13, zmm8
  obtain ⟨t110, ht110, hrip110, hm110, hr110, hk110, hz110_10, hz110_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip109) (fetch_windowNttPtr 724) decodeNttPtr_103 rfl
  obtain ⟨t111, ht111, hrip111, hm111, hr111, hk111, hz111_8, hz111_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip110) (fetch_windowNttPtr 730) decodeNttPtr_104 rfl
  have hZ13_at109 : Zmm32 t109 13 (fun j => fwdL2 f (64 * k + j)) :=
    Zmm32.of_zmm_eq hL2_0 (by rw [hz109_ne 13 (by decide) (by decide) (by decide), hz106_ne 13 (by decide) (by decide) (by decide), hz101_ne 13 (by decide), hz100_ne 13 (by decide), hz99_ne 13 (by decide), hz98_ne 13 (by decide) (by decide) (by decide), hz95_ne 13 (by decide) (by decide) (by decide)])
  refine ⟨t111, ?_, rip_norm hrip111, by rw [hm111, hm110, hm109, hm106_eq], by rw [hr111, hr110, hr109, hr106_eq], ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [nttPass2L2L3aTrace, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc, show 32 / 8 = 4 from rfl, show (if 32 ≠ 0 then 32 / 8 else 64) = 4 from rfl] using ht75.trans ht76 |>.trans ht77 |>.trans ht78 |>.trans ht79 |>.trans ht80
      |>.trans ht85 |>.trans ht88 |>.trans ht89 |>.trans ht90 |>.trans ht95 |>.trans ht98
      |>.trans ht99 |>.trans ht100 |>.trans ht101 |>.trans ht106 |>.trans ht109 |>.trans ht110 |>.trans ht111
  · intro m hm
    rw [hz111_ne m (by omega), hz110_ne m (by omega), hz109_ne m (by omega) (by omega) (by omega),
        hz106_ne m (by omega) (by omega) (by omega), hz101_lt7 m hm]
  · intro j hj; rw [hz111_ne 10 (by decide), hz110_10]
    rw [lane32_add (t109.zmm 10) (t109.zmm 8) (t109.zmm 13) _ _ hT109 hZ13_at109 j hj]; congr 1
    rw [BitVec.add_comm]; unfold fwdL3
    dsimp only; rw [scalarFwdLayer_lo (by omega)]; simp [show 64 * k + j + 16 = 64 * k + 16 + j by omega, show (64 * k + j) / 32 = 2 * k by omega]
  · intro j hj; rw [hz111_8]
    rw [lane32_sub (t110.zmm 8) (t110.zmm 13) (t110.zmm 8) _ _
      (Zmm32.of_zmm_eq hZ13_at109 (hz110_ne 13 (by decide)))
      (Zmm32.of_zmm_eq hT109 (hz110_ne 8 (by decide))) j hj]; congr 1; unfold fwdL3
    dsimp only; rw [scalarFwdLayer_hi (by omega)]; simp [show 64 * k + 16 + j - 16 = 64 * k + j by omega, show (64 * k + 16 + j) / 32 = 2 * k by omega]
  · exact Zmm32.of_zmm_eq hL2_2 (by rw [hz111_ne 7 (by decide), hz110_ne 7 (by decide), hz109_ne 7 (by decide) (by decide) (by decide), hz106_ne 7 (by decide) (by decide) (by decide), hz101_ne 7 (by decide), hz100_ne 7 (by decide), hz99_ne 7 (by decide), hz98_ne 7 (by decide) (by decide) (by decide), hz95_ne 7 (by decide) (by decide) (by decide)])
  · exact Zmm32.of_zmm_eq hL2_3 (by rw [hz111_ne 9 (by decide), hz110_ne 9 (by decide), hz109_ne 9 (by decide) (by decide) (by decide), hz106_ne 9 (by decide) (by decide) (by decide)])


private def fwdS4Lo (z4 z4b lo hi : Nat → BitVec 32) : Nat → BitVec 32 :=
  fun j => insert256_1_32F lo hi j + shoupMul (shuf128_32F 238 lo hi j) (z4 (fwdZ4Blk j)) (z4b (fwdZ4Blk j))
private def fwdS4Hi (z4 z4b lo hi : Nat → BitVec 32) : Nat → BitVec 32 :=
  fun j => insert256_1_32F lo hi j - shoupMul (shuf128_32F 238 lo hi j) (z4 (fwdZ4Blk j)) (z4b (fwdZ4Blk j))
private def fwdS5Lo (z5 z5b lo4 hi4 : Nat → BitVec 32) : Nat → BitVec 32 :=
  fun j => shuf128_32F 136 lo4 hi4 j + shoupMul (shuf128_32F 221 lo4 hi4 j) (z5 (fwdZ5Blk j)) (z5b (fwdZ5Blk j))
private def fwdS5Hi (z5 z5b lo4 hi4 : Nat → BitVec 32) : Nat → BitVec 32 :=
  fun j => shuf128_32F 136 lo4 hi4 j - shoupMul (shuf128_32F 221 lo4 hi4 j) (z5 (fwdZ5Blk j)) (z5b (fwdZ5Blk j))
private def fwdS6Lo (z6 z6b lo5 hi5 : Nat → BitVec 32) : Nat → BitVec 32 :=
  fun j => unpckl64_32F lo5 hi5 j + shoupMul (unpckh64_32F lo5 hi5 j) (z6 (fwdZ6Blk j)) (z6b (fwdZ6Blk j))
private def fwdS6Hi (z6 z6b lo5 hi5 : Nat → BitVec 32) : Nat → BitVec 32 :=
  fun j => unpckl64_32F lo5 hi5 j - shoupMul (unpckh64_32F lo5 hi5 j) (z6 (fwdZ6Blk j)) (z6b (fwdZ6Blk j))
private def fwdS7Lo (z7 z7b lo6 hi6 : Nat → BitVec 32) : Nat → BitVec 32 :=
  fun j => shufps_32F 136 lo6 hi6 j + shoupMul (shufps_32F 221 lo6 hi6 j) (z7 (fwdZ7Blk j)) (z7b (fwdZ7Blk j))
private def fwdS7Hi (z7 z7b lo6 hi6 : Nat → BitVec 32) : Nat → BitVec 32 :=
  fun j => shufps_32F 136 lo6 hi6 j - shoupMul (shufps_32F 221 lo6 hi6 j) (z7 (fwdZ7Blk j)) (z7b (fwdZ7Blk j))

private theorem fwdShortPair_defs_eq
    (z4 z4b z5 z5b z6 z6b z7 z7b f : Nat → BitVec 32) :
    let lo4 := fwdS4Lo z4 z4b (fun j => f j) (fun j => f (16 + j))
    let hi4 := fwdS4Hi z4 z4b (fun j => f j) (fun j => f (16 + j))
    let lo5 := fwdS5Lo z5 z5b lo4 hi4
    let hi5 := fwdS5Hi z5 z5b lo4 hi4
    let lo6 := fwdS6Lo z6 z6b lo5 hi5
    let hi6 := fwdS6Hi z6 z6b lo5 hi5
    let lo7 := fwdS7Lo z7 z7b lo6 hi6
    let hi7 := fwdS7Hi z7 z7b lo6 hi6
    let g := scalarFwdLayer 1 z7 z7b (scalarFwdLayer 2 z6 z6b (scalarFwdLayer 4 z5 z5b (scalarFwdLayer 8 z4 z4b f)))
    (∀ j < 16, permt2d_32F fwdPermt2dLo lo7 hi7 j = g j) ∧
    (∀ j < 16, permt2d_32F fwdPermt2dHi lo7 hi7 j = g (16 + j)) :=
  fwdShortPair_eq_scalar z4 z4b z5 z5b z6 z6b z7 z7b f

private theorem fwdZ4Blk_pair (j : Nat) : fwdZ4Blk (2 * j + 1) = fwdZ4Blk (2 * j) := by
  unfold fwdZ4Blk; by_cases h : j < 4 <;> simp [show 2 * j < 8 ↔ j < 4 by omega, show 2 * j + 1 < 8 ↔ j < 4 by omega, h]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem ntt_pass2_short0_a
    (s0 : State) (k : Nat) (lo0 hi0 : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseNttPtr + 736))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz10 : Zmm32 s0 10 lo0)
    (hz8 : Zmm32 s0 8 hi0) :
    ∃ s1, ExecTo 28 s0 s1 (nttPass2Short0ATrace k) ∧
      s1.rip = BitVec.ofNat 64 (baseNttPtr + 938) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m, m < 8 ∨ m = 9 → s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 10 (fwdS5Lo (fun b => mlDsaZetaStd (32 + 4 * (2 * k) + b)) (fun b => mlDsaZetaBar (32 + 4 * (2 * k) + b))
        (fwdS4Lo (fun b => mlDsaZetaStd (16 + 2 * (2 * k) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k) + b)) lo0 hi0)
        (fwdS4Hi (fun b => mlDsaZetaStd (16 + 2 * (2 * k) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k) + b)) lo0 hi0)) ∧
      Zmm32 s1 8 (fwdS5Hi (fun b => mlDsaZetaStd (32 + 4 * (2 * k) + b)) (fun b => mlDsaZetaBar (32 + 4 * (2 * k) + b))
        (fwdS4Lo (fun b => mlDsaZetaStd (16 + 2 * (2 * k) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k) + b)) lo0 hi0)
        (fwdS4Hi (fun b => mlDsaZetaStd (16 + 2 * (2 * k) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k) + b)) lo0 hi0)) ∧
      Zmm32 s1 13 (fun j => mlDsaZetaBar (64 + 8 * (2 * k) + fwdZ6Blk j)) ∧
      Zmm32 s1 14 (fun j => mlDsaZetaBar (128 + 16 * (2 * k) + fwdZ7Blk j)) := by
  let p := 2 * k
  let z4 : Nat → BitVec 32 := fun b => mlDsaZetaStd (16 + 2 * p + b)
  let z4b : Nat → BitVec 32 := fun b => mlDsaZetaBar (16 + 2 * p + b)
  let z5 : Nat → BitVec 32 := fun b => mlDsaZetaStd (32 + 4 * p + b)
  let z5b : Nat → BitVec 32 := fun b => mlDsaZetaBar (32 + 4 * p + b)
  let z6 : Nat → BitVec 32 := fun b => mlDsaZetaStd (64 + 8 * p + b)
  let z6b : Nat → BitVec 32 := fun b => mlDsaZetaBar (64 + 8 * p + b)
  let z7 : Nat → BitVec 32 := fun b => mlDsaZetaStd (128 + 16 * p + b)
  let z7b : Nat → BitVec 32 := fun b => mlDsaZetaBar (128 + 16 * p + b)
  -- 112-115: load zmm11, 12, 13, 14 = z4b, z5b, z6b, z7b
  obtain ⟨t112, ht112, hrip112, hm112, hr112, hk112, hz112_11, hz112_ne⟩ :=
    exec_evex_load64 (addrVal := roBase + 3416 + 128 * k) (by decide) (by decide) hrip (fetch_windowNttPtr 736) decodeNttPtr_105
      (eaNat_base_disp s0 _ 1 (128 * k) 2100952 hr1 (by omega) |>.trans (by unfold roBase; omega))
      (fun h => by cases h) (by unfold roBase; omega) ((by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  obtain ⟨t113, ht113, hrip113, hm113, hr113, hk113, hz113_12, hz113_ne⟩ :=
    exec_evex_load64 (addrVal := roBase + 4440 + 128 * k) (by decide) (by decide) (rip_norm hrip112) (fetch_windowNttPtr 746) decodeNttPtr_106
      (eaNat_base_disp t112 _ 1 (128 * k) 2101976 (by rw [hr112, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (fun h => by cases h) (by unfold roBase; omega) (by rw [hm112]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  obtain ⟨t114, ht114, hrip114, hm114, hr114, hk114, hz114_13, hz114_ne⟩ :=
    exec_evex_load64 (addrVal := roBase + 5464 + 128 * k) (by decide) (by decide) (rip_norm hrip113) (fetch_windowNttPtr 756) decodeNttPtr_107
      (eaNat_base_disp t113 _ 1 (128 * k) 2103000 (by rw [hr113, hr112, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (fun h => by cases h) (by unfold roBase; omega) (by rw [hm113, hm112]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  obtain ⟨t115, ht115, hrip115, hm115, hr115, hk115, hz115_14, hz115_ne⟩ :=
    exec_evex_load64 (addrVal := roBase + 6488 + 128 * k) (by decide) (by decide) (rip_norm hrip114) (fetch_windowNttPtr 766) decodeNttPtr_108
      (eaNat_base_disp t114 _ 1 (128 * k) 2104024 (by rw [hr114, hr113, hr112, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (fun h => by cases h) (by unfold roBase; omega) (by rw [hm114, hm113, hm112]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  have hm115_eq : t115.mem = s0.mem := by rw [hm115, hm114, hm113, hm112]
  have hr115_eq : t115.regs = s0.regs := by rw [hr115, hr114, hr113, hr112]
  have hz115_keep : ∀ m, m < 11 → t115.zmm m = s0.zmm m := fun m hm => by
    rw [hz115_ne m (by omega), hz114_ne m (by omega), hz113_ne m (by omega), hz112_ne m (by omega)]
  have hZB4 : Zmm32 t115 11 (fun j => z4b (fwdZ4Blk j)) := by
    rw [Zmm32, hz115_ne 11 (by decide), hz114_ne 11 (by decide), hz113_ne 11 (by decide), hz112_11]
    have h := rodata_load64_zmm32 hro (off := 3416 + 64 * p) (by unfold roLen; omega) (ro_fwd_z4q p (by omega))
    simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 64 * (2 * k) = 128 * k by omega, Nat.add_assoc] using h
  have hZB5 : Zmm32 t115 12 (fun j => z5b (fwdZ5Blk j)) := by
    rw [Zmm32, hz115_ne 12 (by decide), hz114_ne 12 (by decide), hz113_12, hm112]
    have h := rodata_load64_zmm32 hro (off := 4440 + 64 * p) (by unfold roLen; omega) (ro_fwd_z5q p (by omega))
    simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 64 * (2 * k) = 128 * k by omega, Nat.add_assoc] using h
  have hZB6 : Zmm32 t115 13 (fun j => z6b (fwdZ6Blk j)) := by
    rw [Zmm32, hz115_ne 13 (by decide), hz114_13, hm113, hm112]
    have h := rodata_load64_zmm32 hro (off := 5464 + 64 * p) (by unfold roLen; omega) (ro_fwd_z6q p (by omega))
    simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 64 * (2 * k) = 128 * k by omega, Nat.add_assoc] using h
  have hZB7 : Zmm32 t115 14 (fun j => z7b (fwdZ7Blk j)) := by
    rw [Zmm32, hz115_14, hm114, hm113, hm112]
    have h := rodata_load64_zmm32 hro (off := 6488 + 64 * p) (by unfold roLen; omega) (ro_fwd_z7q p (by omega))
    simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 64 * (2 * k) = 128 * k by omega, Nat.add_assoc] using h
  -- Stage 4: 116-127
  have hz8' : Zmm32 s0 8 hi0 := hz8
  let a4 := insert256_1_32F lo0 hi0
  let b4 := shuf128_32F 238 lo0 hi0
  let t4 : Nat → BitVec 32 := fun j => shoupMul (b4 j) (z4 (fwdZ4Blk j)) (z4b (fwdZ4Blk j))
  let lo4 := fwdS4Lo z4 z4b lo0 hi0
  let hi4 := fwdS4Hi z4 z4b lo0 hi0
  obtain ⟨t116, ht116, hrip116, hm116, hr116, hk116, hz116_15, hz116_ne⟩ :=
    exec_evex_insert256_1 (by decide) (by decide) (rip_norm hrip115) (fetch_windowNttPtr 776) decodeNttPtr_109
  obtain ⟨t117, ht117, hrip117, hm117, hr117, hk117, hz117_8, hz117_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip116) (fetch_windowNttPtr 783) decodeNttPtr_110 rfl
  have hA4 : Zmm32 t117 15 a4 := by
    intro j hj; rw [hz117_ne 15 (by decide), hz116_15]
    exact lane32_insert256_1 _ _ lo0 hi0 (Zmm32.of_zmm_eq hz10 (hz115_keep 10 (by decide))) (Zmm32.of_zmm_eq hz8' (hz115_keep 8 (by decide))) j hj
  have hB4 : Zmm32 t117 8 b4 := by
    intro j hj; rw [hz117_8]
    exact lane32_shuf128 238 _ _ _ _ _ _ (Zmm32.of_zmm_eq hz10 (by rw [hz116_ne 10 (by decide), hz115_keep 10 (by decide)])) (Zmm32.of_zmm_eq hz8' (by rw [hz116_ne 8 (by decide), hz115_keep 8 (by decide)])) j hj
  obtain ⟨t121, ht121, hrip121, hm121, hr121, hk121, hE121, hO121, hz121_ne⟩ :=
    exec_shoup_qhat4 (fzb := fun j => z4b (fwdZ4Blk j)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip117)
      (fetch_windowNttPtr 790) decodeNttPtr_111 (fetch_windowNttPtr 796) decodeNttPtr_112
      (fetch_windowNttPtr 803) decodeNttPtr_113 (fetch_windowNttPtr 809) decodeNttPtr_114
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB4 (Zmm32.of_zmm_eq hZB4 (by rw [hz117_ne 11 (by decide), hz116_ne 11 (by decide)])).toEven
      (fun j _ => congrArg z4b (fwdZ4Blk_pair j))
  have hm121_eq : t121.mem = s0.mem := by rw [hm121, hm117, hm116, hm115_eq]
  have hr121_eq : t121.regs = s0.regs := by rw [hr121, hr117, hr116, hr115_eq]
  obtain ⟨t125, ht125, hrip125, hm125, hr125, hk125, hT4, hz125_ne⟩ :=
    exec_shoup_tail4_mem_interleaved (addrVal := roBase + 2904 + 128 * k) (fz := fun j => z4 (fwdZ4Blk j)) (fzb := fun j => z4b (fwdZ4Blk j))
      (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip121)
      (fetch_windowNttPtr 816) decodeNttPtr_115 (fetch_windowNttPtr 826) decodeNttPtr_116
      (fetch_windowNttPtr 833) decodeNttPtr_117 (fetch_windowNttPtr 839) decodeNttPtr_118
      (eaNat_base_disp t121 _ 1 (128 * k) 2100440 (by rw [hr121_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inl rfl) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl]; unfold roBase; omega) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl, hm121_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (t121.mem.readLE _ 64) 32 j = _; rw [hm121_eq]; have h := rodata_load64_elem hro (off := 2904 + 64 * p) (by unfold roLen; omega) (ro_fwd_z4 p (by omega)) j hj
          simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 64 * (2 * k) = 128 * k by omega, Nat.add_assoc] using h)
      (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hB4 (hz121_ne 8 (by decide) (by decide) (by decide))) hE121 hO121
      (by unfold ZmmHi32Mask; rw [hz121_ne 0 (by decide) (by decide) (by decide), hz117_ne 0 (by decide), hz116_ne 0 (by decide), hz115_keep 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (by rw [hz121_ne 1 (by decide) (by decide) (by decide), hz117_ne 1 (by decide), hz116_ne 1 (by decide), hz115_keep 1 (by decide)]))
  obtain ⟨t126, ht126, hrip126, hm126, hr126, hk126, hz126_10, hz126_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip125) (fetch_windowNttPtr 845) decodeNttPtr_119 rfl
  obtain ⟨t127, ht127, hrip127, hm127, hr127, hk127, hz127_8, hz127_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip126) (fetch_windowNttPtr 851) decodeNttPtr_120 rfl
  have hA4_at125 : Zmm32 t125 15 a4 := Zmm32.of_zmm_eq hA4 (by rw [hz125_ne 15 (by decide) (by decide) (by decide) (by decide), hz121_ne 15 (by decide) (by decide) (by decide)])
  have hLo4 : Zmm32 t127 10 lo4 := fun j hj => by
    rw [hz127_ne 10 (by decide), hz126_10, lane32_add _ _ _ _ _ hT4 hA4_at125 j hj]; congr 1; exact BitVec.add_comm _ _
  have hHi4 : Zmm32 t127 8 hi4 := fun j hj => by
    rw [hz127_8, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hA4_at125 (hz126_ne 15 (by decide))) (Zmm32.of_zmm_eq hT4 (hz126_ne 8 (by decide))) j hj]; rfl
  have hz127_keep : ∀ m, m < 8 ∨ m = 9 ∨ m = 12 ∨ m = 13 ∨ m = 14 → t127.zmm m = t115.zmm m := fun m hm => by
    rcases hm with h | rfl | rfl | rfl | rfl
    · rw [hz127_ne m (by omega), hz126_ne m (by omega), hz125_ne m (by omega) (by omega) (by omega) (by omega),
          hz121_ne m (by omega) (by omega) (by omega), hz117_ne m (by omega), hz116_ne m (by omega)]
    all_goals rw [hz127_ne _ (by decide), hz126_ne _ (by decide), hz125_ne _ (by decide) (by decide) (by decide) (by decide),
                  hz121_ne _ (by decide) (by decide) (by decide), hz117_ne _ (by decide), hz116_ne _ (by decide)]
  have hm127_eq : t127.mem = s0.mem := by rw [hm127, hm126, hm125, hm121_eq]
  have hr127_eq : t127.regs = s0.regs := by rw [hr127, hr126, hr125, hr121_eq]
  -- Stage 5: 128-139
  let a5 := shuf128_32F 136 lo4 hi4
  let b5 := shuf128_32F 221 lo4 hi4
  let t5 : Nat → BitVec 32 := fun j => shoupMul (b5 j) (z5 (fwdZ5Blk j)) (z5b (fwdZ5Blk j))
  let lo5 := fwdS5Lo z5 z5b lo4 hi4
  let hi5 := fwdS5Hi z5 z5b lo4 hi4
  obtain ⟨t128, ht128, hrip128, hm128, hr128, hk128, hz128_11, hz128_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip127) (fetch_windowNttPtr 857) decodeNttPtr_121 rfl
  obtain ⟨t129, ht129, hrip129, hm129, hr129, hk129, hz129_8, hz129_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip128) (fetch_windowNttPtr 864) decodeNttPtr_122 rfl
  have hA5 : Zmm32 t129 11 a5 := fun j hj => by rw [hz129_ne 11 (by decide), hz128_11]; exact lane32_shuf128 136 _ _ _ _ _ _ hLo4 hHi4 j hj
  have hB5 : Zmm32 t129 8 b5 := fun j hj => by rw [hz129_8]; exact lane32_shuf128 221 _ _ _ _ _ _ (Zmm32.of_zmm_eq hLo4 (hz128_ne 10 (by decide))) (Zmm32.of_zmm_eq hHi4 (hz128_ne 8 (by decide))) j hj
  obtain ⟨t134, ht134, hrip134, hm134, hr134, hk134, hQ5, hz134_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun j => z5b (fwdZ5Blk j)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip129)
      (fetch_windowNttPtr 871) decodeNttPtr_123 (fetch_windowNttPtr 877) decodeNttPtr_124
      (fetch_windowNttPtr 884) decodeNttPtr_125 (fetch_windowNttPtr 890) decodeNttPtr_126
      (fetch_windowNttPtr 897) decodeNttPtr_127
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB5 (Zmm32.of_zmm_eq hZB5 (by rw [hz129_ne 12 (by decide), hz128_ne 12 (by decide), hz127_keep 12 (by omega)])).toEven
      (fun j hj => by congr 1; unfold fwdZ5Blk; rw [show (2 * j + 1) / 4 = 2 * j / 4 by omega])
      (by unfold ZmmHi32Mask; rw [hz129_ne 0 (by decide), hz128_ne 0 (by decide), hz127_keep 0 (by omega), hz115_keep 0 (by decide)]; exact hz0)
  have hm134_eq : t134.mem = s0.mem := by rw [hm134, hm129, hm128, hm127_eq]
  have hr134_eq : t134.regs = s0.regs := by rw [hr134, hr129, hr128, hr127_eq]
  obtain ⟨t137, ht137, hrip137, hm137, hr137, hk137, hT5, hz137_ne⟩ :=
    exec_shoup_tail3_mem (addrVal := roBase + 3928 + 128 * k) (fz := fun j => z5 (fwdZ5Blk j)) (fzb := fun j => z5b (fwdZ5Blk j))
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip134)
      (fetch_windowNttPtr 904) decodeNttPtr_128 (fetch_windowNttPtr 914) decodeNttPtr_129
      (fetch_windowNttPtr 920) decodeNttPtr_130
      (eaNat_base_disp t134 _ 1 (128 * k) 2101464 (by rw [hr134_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inl rfl) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl]; unfold roBase; omega) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl, hm134_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (t134.mem.readLE _ 64) 32 j = _; rw [hm134_eq]; have h := rodata_load64_elem hro (off := 3928 + 64 * p) (by unfold roLen; omega) (ro_fwd_z5 p (by omega)) j hj
          simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 64 * (2 * k) = 128 * k by omega, Nat.add_assoc] using h)
      (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hB5 (hz134_ne 8 (by decide) (by decide) (by decide))) hQ5
      (Zmm32.of_zmm_eq hz1 (by rw [hz134_ne 1 (by decide) (by decide) (by decide), hz129_ne 1 (by decide), hz128_ne 1 (by decide), hz127_keep 1 (by omega), hz115_keep 1 (by decide)]))
  obtain ⟨t138, ht138, hrip138, hm138, hr138, hk138, hz138_10, hz138_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip137) (fetch_windowNttPtr 926) decodeNttPtr_131 rfl
  obtain ⟨t139, ht139, hrip139, hm139, hr139, hk139, hz139_8, hz139_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip138) (fetch_windowNttPtr 932) decodeNttPtr_132 rfl
  have hA5_at137 : Zmm32 t137 11 a5 := Zmm32.of_zmm_eq hA5 (by rw [hz137_ne 11 (by decide) (by decide) (by decide), hz134_ne 11 (by decide) (by decide) (by decide)])
  have hLo5 : Zmm32 t139 10 lo5 := fun j hj => by
    rw [hz139_ne 10 (by decide), hz138_10, lane32_add _ _ _ _ _ hT5 hA5_at137 j hj]; congr 1; exact BitVec.add_comm _ _
  have hHi5 : Zmm32 t139 8 hi5 := fun j hj => by
    rw [hz139_8, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hA5_at137 (hz138_ne 11 (by decide))) (Zmm32.of_zmm_eq hT5 (hz138_ne 8 (by decide))) j hj]; rfl
  have hz139_keep : ∀ m, m < 8 ∨ m = 9 ∨ m = 13 ∨ m = 14 → t139.zmm m = t115.zmm m := fun m hm => by
    rcases hm with h | rfl | rfl | rfl
    · rw [hz139_ne m (by omega), hz138_ne m (by omega), hz137_ne m (by omega) (by omega) (by omega),
          hz134_ne m (by omega) (by omega) (by omega), hz129_ne m (by omega), hz128_ne m (by omega), hz127_keep m (Or.inl h)]
    all_goals rw [hz139_ne _ (by decide), hz138_ne _ (by decide), hz137_ne _ (by decide) (by decide) (by decide),
                  hz134_ne _ (by decide) (by decide) (by decide), hz129_ne _ (by decide), hz128_ne _ (by decide), hz127_keep _ (by decide)]
  have hm139_eq : t139.mem = s0.mem := by rw [hm139, hm138, hm137, hm134_eq]
  have hr139_eq : t139.regs = s0.regs := by rw [hr139, hr138, hr137, hr134_eq]
  refine ⟨t139, ?_, rip_norm hrip139, hm139_eq, hr139_eq, ?_, hLo5, hHi5,
    Zmm32.of_zmm_eq hZB6 (hz139_keep 13 (by omega)),
    Zmm32.of_zmm_eq hZB7 (hz139_keep 14 (by omega))⟩
  · simpa only [nttPass2Short0ATrace, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc, show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl] using
      ht112.trans ht113 |>.trans ht114 |>.trans ht115 |>.trans ht116 |>.trans ht117
      |>.trans ht121 |>.trans ht125 |>.trans ht126 |>.trans ht127 |>.trans ht128 |>.trans ht129
      |>.trans ht134 |>.trans ht137 |>.trans ht138 |>.trans ht139
  · intro m hm; rw [hz139_keep m (by omega), hz115_keep m (by omega)]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
private theorem ntt_pass2_short0_b
    (s0 : State) (k : Nat) (lo5 hi5 : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseNttPtr + 938))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz2 : Zmm32 s0 2 fwdPermt2dLo)
    (hz3 : Zmm32 s0 3 fwdPermt2dHi)
    (hz4 : Zmm32 s0 4 (fun _ => half23))
    (hz5 : s0.zmm 5 = 0)
    (hz6 : Zmm32 s0 6 (fun _ => posQ32))
    (hLo5 : Zmm32 s0 10 lo5)
    (hHi5 : Zmm32 s0 8 hi5)
    (hZB6 : Zmm32 s0 13 (fun j => mlDsaZetaBar (64 + 8 * (2 * k) + fwdZ6Blk j)))
    (hZB7 : Zmm32 s0 14 (fun j => mlDsaZetaBar (128 + 16 * (2 * k) + fwdZ7Blk j))) :
    ∃ s1, ExecTo 44 s0 s1 (nttPass2Short0BTrace k) ∧
      s1.rip = BitVec.ofNat 64 (baseNttPtr + 1221) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m, m < 8 ∨ m = 9 → s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 8  (fun j => canonicalLane (reduceLane (permt2d_32F fwdPermt2dLo
        (fwdS7Lo (fun b => mlDsaZetaStd (128 + 16 * (2 * k) + b)) (fun b => mlDsaZetaBar (128 + 16 * (2 * k) + b))
          (fwdS6Lo (fun b => mlDsaZetaStd (64 + 8 * (2 * k) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k) + b)) lo5 hi5)
          (fwdS6Hi (fun b => mlDsaZetaStd (64 + 8 * (2 * k) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k) + b)) lo5 hi5))
        (fwdS7Hi (fun b => mlDsaZetaStd (128 + 16 * (2 * k) + b)) (fun b => mlDsaZetaBar (128 + 16 * (2 * k) + b))
          (fwdS6Lo (fun b => mlDsaZetaStd (64 + 8 * (2 * k) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k) + b)) lo5 hi5)
          (fwdS6Hi (fun b => mlDsaZetaStd (64 + 8 * (2 * k) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k) + b)) lo5 hi5)) j))) ∧
      Zmm32 s1 10 (fun j => canonicalLane (reduceLane (permt2d_32F fwdPermt2dHi
        (fwdS7Lo (fun b => mlDsaZetaStd (128 + 16 * (2 * k) + b)) (fun b => mlDsaZetaBar (128 + 16 * (2 * k) + b))
          (fwdS6Lo (fun b => mlDsaZetaStd (64 + 8 * (2 * k) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k) + b)) lo5 hi5)
          (fwdS6Hi (fun b => mlDsaZetaStd (64 + 8 * (2 * k) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k) + b)) lo5 hi5))
        (fwdS7Hi (fun b => mlDsaZetaStd (128 + 16 * (2 * k) + b)) (fun b => mlDsaZetaBar (128 + 16 * (2 * k) + b))
          (fwdS6Lo (fun b => mlDsaZetaStd (64 + 8 * (2 * k) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k) + b)) lo5 hi5)
          (fwdS6Hi (fun b => mlDsaZetaStd (64 + 8 * (2 * k) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k) + b)) lo5 hi5)) j))) := by
  let p := 2 * k
  let z6 : Nat → BitVec 32 := fun b => mlDsaZetaStd (64 + 8 * p + b)
  let z6b : Nat → BitVec 32 := fun b => mlDsaZetaBar (64 + 8 * p + b)
  let z7 : Nat → BitVec 32 := fun b => mlDsaZetaStd (128 + 16 * p + b)
  let z7b : Nat → BitVec 32 := fun b => mlDsaZetaBar (128 + 16 * p + b)
  let t139 := s0
  let t115 := s0
  have hrip139 : t139.rip = BitVec.ofNat 64 (baseNttPtr + 932 + 6) := hrip
  have hm139_eq : t139.mem = s0.mem := rfl
  have hr139_eq : t139.regs = s0.regs := rfl
  have hz139_keep : ∀ m, m < 8 ∨ m = 9 ∨ m = 13 ∨ m = 14 → t139.zmm m = t115.zmm m := fun _ _ => rfl
  have hz115_keep : ∀ m, m < 11 → t115.zmm m = s0.zmm m := fun _ _ => rfl
  -- Stage 6: 140-151
  let a6 := unpckl64_32F lo5 hi5
  let b6 := unpckh64_32F lo5 hi5
  let t6 : Nat → BitVec 32 := fun j => shoupMul (b6 j) (z6 (fwdZ6Blk j)) (z6b (fwdZ6Blk j))
  let lo6 := fwdS6Lo z6 z6b lo5 hi5
  let hi6 := fwdS6Hi z6 z6b lo5 hi5
  obtain ⟨t140, ht140, hrip140, hm140, hr140, hk140, hz140_11, hz140_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip139) (fetch_windowNttPtr 938) decodeNttPtr_133 rfl
  obtain ⟨t141, ht141, hrip141, hm141, hr141, hk141, hz141_8, hz141_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip140) (fetch_windowNttPtr 944) decodeNttPtr_134 rfl
  have hA6 : Zmm32 t141 11 a6 := fun j hj => by rw [hz141_ne 11 (by decide), hz140_11]; exact lane32_unpckl64 _ _ _ _ _ hLo5 hHi5 j hj
  have hB6 : Zmm32 t141 8 b6 := fun j hj => by rw [hz141_8]; exact lane32_unpckh64 _ _ _ _ _ (Zmm32.of_zmm_eq hLo5 (hz140_ne 10 (by decide))) (Zmm32.of_zmm_eq hHi5 (hz140_ne 8 (by decide))) j hj
  obtain ⟨t146, ht146, hrip146, hm146, hr146, hk146, hQ6, hz146_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun j => z6b (fwdZ6Blk j)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip141)
      (fetch_windowNttPtr 950) decodeNttPtr_135 (fetch_windowNttPtr 956) decodeNttPtr_136
      (fetch_windowNttPtr 963) decodeNttPtr_137 (fetch_windowNttPtr 969) decodeNttPtr_138
      (fetch_windowNttPtr 976) decodeNttPtr_139
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB6 (Zmm32.of_zmm_eq hZB6 (by rw [hz141_ne 13 (by decide), hz140_ne 13 (by decide), hz139_keep 13 (by omega)])).toEven
      (fun j hj => by congr 1; unfold fwdZ6Blk; rw [show (2 * j + 1) / 2 = 2 * j / 2 by omega])
      (by unfold ZmmHi32Mask; rw [hz141_ne 0 (by decide), hz140_ne 0 (by decide), hz139_keep 0 (by omega), hz115_keep 0 (by decide)]; exact hz0)
  have hm146_eq : t146.mem = s0.mem := by rw [hm146, hm141, hm140, hm139_eq]
  have hr146_eq : t146.regs = s0.regs := by rw [hr146, hr141, hr140, hr139_eq]
  obtain ⟨t149, ht149, hrip149, hm149, hr149, hk149, hT6, hz149_ne⟩ :=
    exec_shoup_tail3_mem (addrVal := roBase + 4952 + 128 * k) (fz := fun j => z6 (fwdZ6Blk j)) (fzb := fun j => z6b (fwdZ6Blk j))
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip146)
      (fetch_windowNttPtr 983) decodeNttPtr_140 (fetch_windowNttPtr 993) decodeNttPtr_141
      (fetch_windowNttPtr 999) decodeNttPtr_142
      (eaNat_base_disp t146 _ 1 (128 * k) 2102488 (by rw [hr146_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inl rfl) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl]; unfold roBase; omega) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl, hm146_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (t146.mem.readLE _ 64) 32 j = _; rw [hm146_eq]; have h := rodata_load64_elem hro (off := 4952 + 64 * p) (by unfold roLen; omega) (ro_fwd_z6 p (by omega)) j hj
          simpa only [p, z6, z6b, z7, z7b, show 64 * (2 * k) = 128 * k by omega, Nat.add_assoc] using h)
      (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hB6 (hz146_ne 8 (by decide) (by decide) (by decide))) hQ6
      (Zmm32.of_zmm_eq hz1 (by rw [hz146_ne 1 (by decide) (by decide) (by decide), hz141_ne 1 (by decide), hz140_ne 1 (by decide), hz139_keep 1 (by omega), hz115_keep 1 (by decide)]))
  obtain ⟨t150, ht150, hrip150, hm150, hr150, hk150, hz150_10, hz150_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip149) (fetch_windowNttPtr 1005) decodeNttPtr_143 rfl
  obtain ⟨t151, ht151, hrip151, hm151, hr151, hk151, hz151_8, hz151_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip150) (fetch_windowNttPtr 1011) decodeNttPtr_144 rfl
  have hA6_at149 : Zmm32 t149 11 a6 := Zmm32.of_zmm_eq hA6 (by rw [hz149_ne 11 (by decide) (by decide) (by decide), hz146_ne 11 (by decide) (by decide) (by decide)])
  have hLo6 : Zmm32 t151 10 lo6 := fun j hj => by
    rw [hz151_ne 10 (by decide), hz150_10, lane32_add _ _ _ _ _ hT6 hA6_at149 j hj]; congr 1; exact BitVec.add_comm _ _
  have hHi6 : Zmm32 t151 8 hi6 := fun j hj => by
    rw [hz151_8, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hA6_at149 (hz150_ne 11 (by decide))) (Zmm32.of_zmm_eq hT6 (hz150_ne 8 (by decide))) j hj]; rfl
  have hz151_keep : ∀ m, m < 8 ∨ m = 9 ∨ m = 14 → t151.zmm m = t115.zmm m := fun m hm => by
    rcases hm with h | rfl | rfl
    · rw [hz151_ne m (by omega), hz150_ne m (by omega), hz149_ne m (by omega) (by omega) (by omega),
          hz146_ne m (by omega) (by omega) (by omega), hz141_ne m (by omega), hz140_ne m (by omega), hz139_keep m (Or.inl h)]
    all_goals rw [hz151_ne _ (by decide), hz150_ne _ (by decide), hz149_ne _ (by decide) (by decide) (by decide),
                  hz146_ne _ (by decide) (by decide) (by decide), hz141_ne _ (by decide), hz140_ne _ (by decide), hz139_keep _ (by decide)]
  have hm151_eq : t151.mem = s0.mem := by rw [hm151, hm150, hm149, hm146_eq]
  have hr151_eq : t151.regs = s0.regs := by rw [hr151, hr150, hr149, hr146_eq]
  -- Stage 7 + permt2d: 152-167
  let a7 := shufps_32F 136 lo6 hi6
  let b7 := shufps_32F 221 lo6 hi6
  let t7 : Nat → BitVec 32 := fun j => shoupMul (b7 j) (z7 (fwdZ7Blk j)) (z7b (fwdZ7Blk j))
  let lo7 := fwdS7Lo z7 z7b lo6 hi6
  let hi7 := fwdS7Hi z7 z7b lo6 hi6
  obtain ⟨t152, ht152, hrip152, hm152, hr152, hk152, hz152_11, hz152_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip151) (fetch_windowNttPtr 1017) decodeNttPtr_145 rfl
  have hB7 : Zmm32 t152 11 b7 := fun j hj => by rw [hz152_11]; exact lane32_shufps 221 _ _ _ _ _ hLo6 hHi6 j hj
  obtain ⟨t157, ht157, hrip157, hm157, hr157, hk157, hE157, hO157, hz157_ne⟩ :=
    exec_shoup_qhat5_vec (fzb := fun j => z7b (fwdZ7Blk j)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip152)
      (fetch_windowNttPtr 1024) decodeNttPtr_146 (fetch_windowNttPtr 1030) decodeNttPtr_147
      (fetch_windowNttPtr 1037) decodeNttPtr_148 (fetch_windowNttPtr 1044) decodeNttPtr_149
      (fetch_windowNttPtr 1050) decodeNttPtr_150
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB7 (Zmm32.of_zmm_eq hZB7 (by rw [hz152_ne 14 (by decide), hz151_keep 14 (by omega)]))
  obtain ⟨t158, ht158, hrip158, hm158, hr158, hk158, hz158_12, hz158_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip157) (fetch_windowNttPtr 1057) decodeNttPtr_151 rfl
  have hQ7 : Zmm32 t158 12 (fun j => shoupQhat (b7 j) (z7b (fwdZ7Blk j))) := fun j hj => by
    have hHm : t157.zmm 0 = ExecEVEX.repl 64 512 0xFFFFFFFF00000000 := by
      rw [hz157_ne 0 (by decide) (by decide) (by decide) (by decide), hz152_ne 0 (by decide), hz151_keep 0 (by omega), hz115_keep 0 (by decide)]; exact hz0
    rw [hz158_12, hHm]
    exact lane32_ternlog248_shoupQhat _ _ b7 (fun j => z7b (fwdZ7Blk j)) (zmm_lt t157 12) (zmm_lt t157 13) hE157 hO157 j hj
  have hm158_eq : t158.mem = s0.mem := by rw [hm158, hm157, hm152, hm151_eq]
  have hr158_eq : t158.regs = s0.regs := by rw [hr158, hr157, hr152, hr151_eq]
  obtain ⟨t161, ht161, hrip161, hm161, hr161, hk161, hT7, hz161_ne⟩ :=
    exec_shoup_tail3_mem (addrVal := roBase + 5976 + 128 * k) (fz := fun j => z7 (fwdZ7Blk j)) (fzb := fun j => z7b (fwdZ7Blk j))
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip158)
      (fetch_windowNttPtr 1064) decodeNttPtr_152 (fetch_windowNttPtr 1074) decodeNttPtr_153
      (fetch_windowNttPtr 1080) decodeNttPtr_154
      (eaNat_base_disp t158 _ 1 (128 * k) 2103512 (by rw [hr158_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inl rfl) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl]; unfold roBase; omega) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl, hm158_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (t158.mem.readLE _ 64) 32 j = _; rw [hm158_eq]; have h := rodata_load64_elem hro (off := 5976 + 64 * p) (by unfold roLen; omega) (ro_fwd_z7 p (by omega)) j hj
          simpa only [p, z6, z6b, z7, z7b, show 64 * (2 * k) = 128 * k by omega, Nat.add_assoc] using h)
      (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hB7 (by rw [hz158_ne 11 (by decide), hz157_ne 11 (by decide) (by decide) (by decide) (by decide)])) hQ7
      (Zmm32.of_zmm_eq hz1 (by rw [hz158_ne 1 (by decide), hz157_ne 1 (by decide) (by decide) (by decide) (by decide), hz152_ne 1 (by decide), hz151_keep 1 (by omega), hz115_keep 1 (by decide)]))
  obtain ⟨t162, ht162, hrip162, hm162, hr162, hk162, hz162_8, hz162_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip161) (fetch_windowNttPtr 1086) decodeNttPtr_155 rfl
  obtain ⟨t163, ht163, hrip163, hm163, hr163, hk163, hz163_10, hz163_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip162) (fetch_windowNttPtr 1093) decodeNttPtr_156 rfl
  obtain ⟨t164, ht164, hrip164, hm164, hr164, hk164, hz164_8, hz164_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip163) (fetch_windowNttPtr 1099) decodeNttPtr_157 rfl
  have hA7 : Zmm32 t162 8 a7 := fun j hj => by
    rw [hz162_8]; exact lane32_shufps 136 _ _ _ _ _
      (Zmm32.of_zmm_eq hLo6 (by rw [hz161_ne 10 (by decide) (by decide) (by decide), hz158_ne 10 (by decide), hz157_ne 10 (by decide) (by decide) (by decide) (by decide), hz152_ne 10 (by decide)]))
      (Zmm32.of_zmm_eq hHi6 (by rw [hz161_ne 8 (by decide) (by decide) (by decide), hz158_ne 8 (by decide), hz157_ne 8 (by decide) (by decide) (by decide) (by decide), hz152_ne 8 (by decide)])) j hj
  have hLo7 : Zmm32 t164 10 lo7 := fun j hj => by
    rw [hz164_ne 10 (by decide), hz163_10, lane32_add _ _ _ _ _ (Zmm32.of_zmm_eq hT7 (hz162_ne 11 (by decide))) hA7 j hj]; congr 1; exact BitVec.add_comm _ _
  have hHi7 : Zmm32 t164 8 hi7 := fun j hj => by
    rw [hz164_8, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hA7 (hz163_ne 8 (by decide))) (Zmm32.of_zmm_eq hT7 (by rw [hz163_ne 11 (by decide), hz162_ne 11 (by decide)])) j hj]; rfl
  -- 165-167: vmovdqa64 zmm11, zmm10; vpermt2d zmm11, zmm2, zmm8; vpermt2d zmm10, zmm3, zmm8
  obtain ⟨t165, ht165, hrip165, hm165, hr165, hk165, hz165_11, hz165_ne⟩ :=
    exec_evex_mov_rr (by decide) (by decide) (rip_norm hrip164) (fetch_windowNttPtr 1105) decodeNttPtr_158
  obtain ⟨t166, ht166, hrip166, hm166, hr166, hk166, hz166_11, hz166_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip165) (fetch_windowNttPtr 1111) decodeNttPtr_159 rfl
  obtain ⟨t167, ht167, hrip167, hm167, hr167, hk167, hz167_10, hz167_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip166) (fetch_windowNttPtr 1117) decodeNttPtr_160 rfl
  have hz167_keep : ∀ m, m < 8 ∨ m = 9 → t167.zmm m = s0.zmm m := fun m hm => by
    rcases hm with h | rfl
    · rw [hz167_ne m (by omega), hz166_ne m (by omega), hz165_ne m (by omega), hz164_ne m (by omega),
          hz163_ne m (by omega), hz162_ne m (by omega), hz161_ne m (by omega) (by omega) (by omega),
          hz158_ne m (by omega), hz157_ne m (by omega) (by omega) (by omega) (by omega),
          hz152_ne m (by omega), hz151_keep m (Or.inl h), hz115_keep m (by omega)]
    · rw [hz167_ne 9 (by decide), hz166_ne 9 (by decide), hz165_ne 9 (by decide), hz164_ne 9 (by decide),
          hz163_ne 9 (by decide), hz162_ne 9 (by decide), hz161_ne 9 (by decide) (by decide) (by decide),
          hz158_ne 9 (by decide), hz157_ne 9 (by decide) (by decide) (by decide) (by decide),
          hz152_ne 9 (by decide), hz151_keep 9 (by decide), hz115_keep 9 (by decide)]
  have hOutLo : Zmm32 t167 11 (fun j => permt2d_32F fwdPermt2dLo lo7 hi7 j) := fun j hj => by
    rw [hz167_ne 11 (by decide), hz166_11]
    exact lane32_permt2d _ _ _ lo7 fwdPermt2dLo hi7 (fun j hj => by rw [hz165_11]; exact hLo7 j hj) (Zmm32.of_zmm_eq hz2 (by rw [hz165_ne 2 (by decide), hz164_ne 2 (by decide), hz163_ne 2 (by decide), hz162_ne 2 (by decide), hz161_ne 2 (by decide) (by decide) (by decide), hz158_ne 2 (by decide), hz157_ne 2 (by decide) (by decide) (by decide) (by decide), hz152_ne 2 (by decide), hz151_keep 2 (by omega), hz115_keep 2 (by decide)])) (Zmm32.of_zmm_eq hHi7 (hz165_ne 8 (by decide))) j hj
  have hOutHi : Zmm32 t167 10 (fun j => permt2d_32F fwdPermt2dHi lo7 hi7 j) := fun j hj => by
    rw [hz167_10]
    exact lane32_permt2d _ _ _ lo7 fwdPermt2dHi hi7 (Zmm32.of_zmm_eq hLo7 (by rw [hz166_ne 10 (by decide), hz165_ne 10 (by decide)])) (Zmm32.of_zmm_eq hz3 (by rw [hz166_ne 3 (by decide), hz165_ne 3 (by decide), hz164_ne 3 (by decide), hz163_ne 3 (by decide), hz162_ne 3 (by decide), hz161_ne 3 (by decide) (by decide) (by decide), hz158_ne 3 (by decide), hz157_ne 3 (by decide) (by decide) (by decide) (by decide), hz152_ne 3 (by decide), hz151_keep 3 (by omega), hz115_keep 3 (by decide)])) (Zmm32.of_zmm_eq hHi7 (by rw [hz166_ne 8 (by decide), hz165_ne 8 (by decide)])) j hj
  -- 168-175: reduce_canonical_out (zmm11 -> zmm8)
  obtain ⟨t175, ht175, hrip175, hm175, hr175, hRC1, hz175_ne⟩ :=
    exec_reduce_canonical_out (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip167)
      (fetch_windowNttPtr 1123) decodeNttPtr_161 (fetch_windowNttPtr 1129) decodeNttPtr_162
      (fetch_windowNttPtr 1136) decodeNttPtr_163 (fetch_windowNttPtr 1142) decodeNttPtr_164
      (fetch_windowNttPtr 1148) decodeNttPtr_165 (fetch_windowNttPtr 1154) decodeNttPtr_166
      (fetch_windowNttPtr 1160) decodeNttPtr_167 (fetch_windowNttPtr 1166) decodeNttPtr_168
      (by decide) (by decide) (by decide) (by decide)
      hOutLo (Zmm32.of_zmm_eq hz4 (hz167_keep 4 (by omega))) (by rw [hz167_keep 5 (by omega), hz5])
      (Zmm32.of_zmm_eq hz6 (hz167_keep 6 (by omega))) (Zmm32.of_zmm_eq hz1 (hz167_keep 1 (by omega)))
  -- 176-183: reduce_canonical_inplace (zmm10 -> zmm10, tmp = zmm11)
  obtain ⟨t183, ht183, hrip183, hm183, hr183, hRC2, hz183_ne⟩ :=
    exec_reduce_canonical_inplace (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip175)
      (fetch_windowNttPtr 1172) decodeNttPtr_169 (fetch_windowNttPtr 1178) decodeNttPtr_170
      (fetch_windowNttPtr 1185) decodeNttPtr_171 (fetch_windowNttPtr 1191) decodeNttPtr_172
      (fetch_windowNttPtr 1197) decodeNttPtr_173 (fetch_windowNttPtr 1203) decodeNttPtr_174
      (fetch_windowNttPtr 1209) decodeNttPtr_175 (fetch_windowNttPtr 1215) decodeNttPtr_176
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hOutHi (hz175_ne 10 (by decide) (by decide)))
      (Zmm32.of_zmm_eq hz4 (by rw [hz175_ne 4 (by decide) (by decide), hz167_keep 4 (by omega)]))
      (by rw [hz175_ne 5 (by decide) (by decide), hz167_keep 5 (by omega), hz5])
      (Zmm32.of_zmm_eq hz6 (by rw [hz175_ne 6 (by decide) (by decide), hz167_keep 6 (by omega)]))
      (Zmm32.of_zmm_eq hz1 (by rw [hz175_ne 1 (by decide) (by decide), hz167_keep 1 (by omega)]))
  refine ⟨t183, ?_, rip_norm hrip183, by rw [hm183, hm175, hm167, hm166, hm165, hm164, hm163, hm162, hm161, hm158_eq],
          by rw [hr183, hr175, hr167, hr166, hr165, hr164, hr163, hr162, hr161, hr158_eq], ?_, ?_, ?_⟩
  · simpa only [nttPass2Short0BTrace, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc, show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl] using ht140.trans ht141
      |>.trans ht146 |>.trans ht149 |>.trans ht150 |>.trans ht151 |>.trans ht152 |>.trans ht157
      |>.trans ht158 |>.trans ht161 |>.trans ht162 |>.trans ht163 |>.trans ht164 |>.trans ht165
      |>.trans ht166 |>.trans ht167 |>.trans ht175 |>.trans ht183
  · intro m hm
    rw [hz183_ne m (by omega) (by omega), hz175_ne m (by omega) (by omega), hz167_keep m hm]
  · exact Zmm32.of_zmm_eq hRC1 (hz183_ne 8 (by decide) (by decide))
  · exact hRC2


private theorem ntt_pass2_short0
    (s0 : State) (k : Nat) (f : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseNttPtr + 736))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz2 : Zmm32 s0 2 fwdPermt2dLo)
    (hz3 : Zmm32 s0 3 fwdPermt2dHi)
    (hz4 : Zmm32 s0 4 (fun _ => half23))
    (hz5 : s0.zmm 5 = 0)
    (hz6 : Zmm32 s0 6 (fun _ => posQ32))
    (hz10 : Zmm32 s0 10 (fun j => fwdL3 f (64 * k + j)))
    (hz8 : Zmm32 s0 8 (fun j => fwdL3 f (64 * k + 16 + j))) :
    ∃ s1, ExecTo 72 s0 s1 (nttPass2Short0Trace k) ∧
      s1.rip = BitVec.ofNat 64 (baseNttPtr + 1221) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m, m < 8 ∨ m = 9 → s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 8  (fun j => scalarFwdNtt256 f (64 * k + j)) ∧
      Zmm32 s1 10 (fun j => scalarFwdNtt256 f (64 * k + 16 + j)) := by
  let p := 2 * k
  let z4 : Nat → BitVec 32 := fun b => mlDsaZetaStd (16 + 2 * p + b)
  let z4b : Nat → BitVec 32 := fun b => mlDsaZetaBar (16 + 2 * p + b)
  let z5 : Nat → BitVec 32 := fun b => mlDsaZetaStd (32 + 4 * p + b)
  let z5b : Nat → BitVec 32 := fun b => mlDsaZetaBar (32 + 4 * p + b)
  let z6 : Nat → BitVec 32 := fun b => mlDsaZetaStd (64 + 8 * p + b)
  let z6b : Nat → BitVec 32 := fun b => mlDsaZetaBar (64 + 8 * p + b)
  let z7 : Nat → BitVec 32 := fun b => mlDsaZetaStd (128 + 16 * p + b)
  let z7b : Nat → BitVec 32 := fun b => mlDsaZetaBar (128 + 16 * p + b)
  let lo0 : Nat → BitVec 32 := fun j => fwdL3 f (64 * k + j)
  obtain ⟨sM, htA, hripM, hmM, hrM, hzM, hLo5, hHi5, hZB6, hZB7⟩ :=
    ntt_pass2_short0_a s0 k lo0 (fun j => lo0 (16 + j)) hk hrip hr1 hro hz0 hz1 hz10
      (fun j hj => by simpa only [lo0, Nat.add_assoc] using hz8 j hj)
  obtain ⟨s1, htB, hrip1, hm1, hr1', hz1', h8, h10⟩ :=
    ntt_pass2_short0_b sM k _ _ hk hripM (by rw [hrM, hr1]) (by rw [hmM]; exact hro)
      (by unfold ZmmHi32Mask; rw [hzM 0 (by omega)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (hzM 1 (by omega))) (Zmm32.of_zmm_eq hz2 (hzM 2 (by omega)))
      (Zmm32.of_zmm_eq hz3 (hzM 3 (by omega))) (Zmm32.of_zmm_eq hz4 (hzM 4 (by omega)))
      (by rw [hzM 5 (by omega), hz5]) (Zmm32.of_zmm_eq hz6 (hzM 6 (by omega)))
      hLo5 hHi5 hZB6 hZB7
  obtain ⟨hShort1, hShort2⟩ := fwdShortPair_defs_eq z4 z4b z5 z5b z6 z6b z7 z7b lo0
  refine ⟨s1, ?_, hrip1, hm1.trans hmM, hr1'.trans hrM, fun m hm => (hz1' m hm).trans (hzM m hm), ?_, ?_⟩
  · exact htA.trans htB
  · intro j hj
    rw [h8 j hj]; dsimp only; rw [scalarFwdNtt256_eq_layers]
    congr 3
    exact (hShort1 j hj).trans (by
      have hs := fwdL3_slice32 f p j (by omega)
      simpa only [p, lo0, show 32 * (2 * k) = 64 * k by omega, z4, z4b, z5, z5b, z6, z6b, z7, z7b] using hs.symm)
  · intro j hj
    rw [h10 j hj]; dsimp only; rw [scalarFwdNtt256_eq_layers]
    congr 3
    exact (hShort2 j hj).trans (by
      have hs := fwdL3_slice32 f p (16 + j) (by omega)
      simpa only [p, lo0, show 32 * (2 * k) = 64 * k by omega, show 64 * k + (16 + j) = 64 * k + 16 + j by omega, z4, z4b, z5, z5b, z6, z6b, z7, z7b] using hs.symm)

private theorem ntt_pass2_l3b
    (s0 : State) (k : Nat) (f : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseNttPtr + 1221))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 (4 * k))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz7 : Zmm32 s0 7 (fun j => fwdL2 f (64 * k + 32 + j)))
    (hz9 : Zmm32 s0 9 (fun j => fwdL2 f (64 * k + 48 + j))) :
    ∃ s1, ExecTo 11 s0 s1 (nttPass2L3bTrace k) ∧
      s1.rip = BitVec.ofNat 64 (baseNttPtr + 1300) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m, m < 7 ∨ m = 8 ∨ m = 10 → s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 11 (fun j => fwdL3 f (64 * k + 32 + j)) ∧
      Zmm32 s1 7 (fun j => fwdL3 f (64 * k + 48 + j)) := by
  let p := 2 * k + 1
  let z4 : Nat → BitVec 32 := fun b => mlDsaZetaStd (16 + 2 * p + b)
  let z4b : Nat → BitVec 32 := fun b => mlDsaZetaBar (16 + 2 * p + b)
  let z5 : Nat → BitVec 32 := fun b => mlDsaZetaStd (32 + 4 * p + b)
  let z5b : Nat → BitVec 32 := fun b => mlDsaZetaBar (32 + 4 * p + b)
  let z6 : Nat → BitVec 32 := fun b => mlDsaZetaStd (64 + 8 * p + b)
  let z6b : Nat → BitVec 32 := fun b => mlDsaZetaBar (64 + 8 * p + b)
  let z7 : Nat → BitVec 32 := fun b => mlDsaZetaStd (128 + 16 * p + b)
  let z7b : Nat → BitVec 32 := fun b => mlDsaZetaBar (128 + 16 * p + b)
  -- 184: bcast32 zmm11 from [r0 + r0 + 2099452] = roBase + 1916 + 8*k
  obtain ⟨t184, ht184, hrip184, hm184, hr184, hk184, hz184_11, hz184_ne⟩ :=
    exec_evex_bcast_mem (addrVal := roBase + 1916 + 8 * k) (by decide) (by decide) hrip (fetch_windowNttPtr 1221) decodeNttPtr_177
      (eaNat_base_idx_scale0_disp s0 _ 0 0 (4 * k) (4 * k) 2099452 hr0 hr0 (by omega) |>.trans (by unfold roBase; omega))
      (by unfold roBase; omega) ((by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  have hZ11_zb : Zmm32 t184 11 (fun _ => mlDsaZetaBar (9 + 2 * k)) := by
    rw [Zmm32, hz184_11]
    have h := rodata_bcast32_zmm32 hro (off := 1896 + 4 * (5 + 2 * k)) (by unfold roLen; omega) (ro_zetas_bar_4_15 (5 + 2 * k) (by omega))
    simpa only [show 1896 + 4 * (5 + 2 * k) = 1916 + 8 * k by omega, show 4 + (5 + 2 * k) = 9 + 2 * k by omega, Nat.add_assoc] using h
  -- 185-188: qhat4 (zmm9 * zmm11 -> zmm12, zmm11)
  obtain ⟨t188, ht188, hrip188, hm188, hr188, hk188, hE188, hO188, hz188_ne⟩ :=
    exec_shoup_qhat4 (fzb := fun _ => mlDsaZetaBar (9 + 2 * k)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip184)
      (fetch_windowNttPtr 1232) decodeNttPtr_178 (fetch_windowNttPtr 1238) decodeNttPtr_179
      (fetch_windowNttPtr 1245) decodeNttPtr_180 (fetch_windowNttPtr 1251) decodeNttPtr_181
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hz9 (hz184_ne 9 (by decide))) hZ11_zb.toEven (fun _ _ => rfl)
  have hm188_eq : t188.mem = s0.mem := by rw [hm188, hm184]
  have hr188_eq : t188.regs = s0.regs := by rw [hr188, hr184]
  -- 189-192: tail4_mem_interleaved (zmm9 * [r0+r0+2098428] + ternlog(zmm12,zmm11) * negQ -> zmm9)
  obtain ⟨t192, ht192, hrip192, hm192, hr192, hk192, hT192, hz192_ne⟩ :=
    exec_shoup_tail4_mem_interleaved (addrVal := roBase + 892 + 8 * k) (fz := fun _ => mlDsaZetaStd (9 + 2 * k)) (fzb := fun _ => mlDsaZetaBar (9 + 2 * k))
      (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip188)
      (fetch_windowNttPtr 1258) decodeNttPtr_182 (fetch_windowNttPtr 1269) decodeNttPtr_183
      (fetch_windowNttPtr 1276) decodeNttPtr_184 (fetch_windowNttPtr 1282) decodeNttPtr_185
      (eaNat_base_idx_scale0_disp t188 _ 0 0 (4 * k) (4 * k) 2098428 (by rw [hr188_eq, hr0]) (by rw [hr188_eq, hr0]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inr rfl) (by rw [show (if 32 ≠ 0 then 32 / 8 else 64) = 4 from rfl]; unfold roBase; omega) (by rw [show (if 32 ≠ 0 then 32 / 8 else 64) = 4 from rfl, hm188_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (ExecEVEX.repl 32 512 (t188.mem.readLE _ 4)) 32 j = _; rw [hm188_eq]
          have h := rodata_bcast32_elem hro (off := 872 + 4 * (5 + 2 * k)) (by unfold roLen; omega) (ro_zetas_std_4_15 (5 + 2 * k) (by omega)) j hj
          simpa only [show 872 + 4 * (5 + 2 * k) = 892 + 8 * k by omega, show 4 + (5 + 2 * k) = 9 + 2 * k by omega, Nat.add_assoc] using h)
      (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hz9 (by rw [hz188_ne 9 (by decide) (by decide) (by decide), hz184_ne 9 (by decide)])) hE188 hO188
      (by unfold ZmmHi32Mask; rw [hz188_ne 0 (by decide) (by decide) (by decide), hz184_ne 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (by rw [hz188_ne 1 (by decide) (by decide) (by decide), hz184_ne 1 (by decide)]))
  -- 193-194: add zmm11, zmm9, zmm7; sub zmm7, zmm7, zmm9
  obtain ⟨t193, ht193, hrip193, hm193, hr193, hk193, hz193_11, hz193_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip192) (fetch_windowNttPtr 1288) decodeNttPtr_186 rfl
  obtain ⟨t194, ht194, hrip194, hm194, hr194, hk194, hz194_7, hz194_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip193) (fetch_windowNttPtr 1294) decodeNttPtr_187 rfl
  have hZ7_at192 : Zmm32 t192 7 (fun j => fwdL2 f (64 * k + 32 + j)) :=
    Zmm32.of_zmm_eq hz7 (by rw [hz192_ne 7 (by decide) (by decide) (by decide) (by decide), hz188_ne 7 (by decide) (by decide) (by decide), hz184_ne 7 (by decide)])
  have hL3_2 : Zmm32 t194 11 (fun j => fwdL3 f (64 * k + 32 + j)) := fun j hj => by
    rw [hz194_ne 11 (by decide), hz193_11, lane32_add _ _ _ _ _ hT192 hZ7_at192 j hj]; congr 1
    rw [BitVec.add_comm]; unfold fwdL3; dsimp only; rw [scalarFwdLayer_lo (by omega)]
    simp [show 64 * k + 32 + j + 16 = 64 * k + 48 + j by omega, show (64 * k + 32 + j) / 32 = 2 * k + 1 by omega, show 8 + (2 * k + 1) = 9 + 2 * k by omega]
  have hL3_3 : Zmm32 t194 7 (fun j => fwdL3 f (64 * k + 48 + j)) := fun j hj => by
    rw [hz194_7, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hZ7_at192 (hz193_ne 7 (by decide))) (Zmm32.of_zmm_eq hT192 (hz193_ne 9 (by decide))) j hj]; congr 1
    unfold fwdL3; dsimp only; rw [scalarFwdLayer_hi (by omega)]
    simp [show 64 * k + 48 + j - 16 = 64 * k + 32 + j by omega, show (64 * k + 48 + j) / 32 = 2 * k + 1 by omega, show 8 + (2 * k + 1) = 9 + 2 * k by omega]
  have hm194_eq : t194.mem = s0.mem := by rw [hm194, hm193, hm192, hm188_eq]
  have hr194_eq : t194.regs = s0.regs := by rw [hr194, hr193, hr192, hr188_eq]
  have hz194_keep : ∀ m, m < 7 ∨ m = 8 ∨ m = 10 → t194.zmm m = s0.zmm m := fun m hm => by
    rcases hm with h | rfl | rfl
    · rw [hz194_ne m (by omega), hz193_ne m (by omega), hz192_ne m (by omega) (by omega) (by omega) (by omega),
          hz188_ne m (by omega) (by omega) (by omega), hz184_ne m (by omega)]
    all_goals rw [hz194_ne _ (by decide), hz193_ne _ (by decide), hz192_ne _ (by decide) (by decide) (by decide) (by decide),
                  hz188_ne _ (by decide) (by decide) (by decide), hz184_ne _ (by decide)]
  refine ⟨t194, ?_, rip_norm hrip194, hm194_eq, hr194_eq, hz194_keep, hL3_2, hL3_3⟩
  simpa only [nttPass2L3bTrace, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc, show 32 / 8 = 4 from rfl, show (if 32 ≠ 0 then 4 else 64) = 4 from rfl] using
    ht184.trans ht188 |>.trans ht192 |>.trans ht193 |>.trans ht194

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem ntt_pass2_short1_a
    (s0 : State) (k : Nat) (lo0 hi0 : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseNttPtr + 1300))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hL3_2 : Zmm32 s0 11 lo0)
    (hL3_3 : Zmm32 s0 7 hi0) :
    ∃ s1, ExecTo 28 s0 s1 (nttPass2Short1ATrace k) ∧
      s1.rip = BitVec.ofNat 64 (baseNttPtr + 1502) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m, m < 7 ∨ m = 8 ∨ m = 10 → s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 9 (fwdS5Lo (fun b => mlDsaZetaStd (32 + 4 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (32 + 4 * (2 * k + 1) + b))
        (fwdS4Lo (fun b => mlDsaZetaStd (16 + 2 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k + 1) + b)) lo0 hi0)
        (fwdS4Hi (fun b => mlDsaZetaStd (16 + 2 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k + 1) + b)) lo0 hi0)) ∧
      Zmm32 s1 7 (fwdS5Hi (fun b => mlDsaZetaStd (32 + 4 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (32 + 4 * (2 * k + 1) + b))
        (fwdS4Lo (fun b => mlDsaZetaStd (16 + 2 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k + 1) + b)) lo0 hi0)
        (fwdS4Hi (fun b => mlDsaZetaStd (16 + 2 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k + 1) + b)) lo0 hi0)) ∧
      Zmm32 s1 13 (fun j => mlDsaZetaBar (64 + 8 * (2 * k + 1) + fwdZ6Blk j)) ∧
      Zmm32 s1 14 (fun j => mlDsaZetaBar (128 + 16 * (2 * k + 1) + fwdZ7Blk j)) := by
  let p := 2 * k + 1
  let z4 : Nat → BitVec 32 := fun b => mlDsaZetaStd (16 + 2 * p + b)
  let z4b : Nat → BitVec 32 := fun b => mlDsaZetaBar (16 + 2 * p + b)
  let z5 : Nat → BitVec 32 := fun b => mlDsaZetaStd (32 + 4 * p + b)
  let z5b : Nat → BitVec 32 := fun b => mlDsaZetaBar (32 + 4 * p + b)
  let z6 : Nat → BitVec 32 := fun b => mlDsaZetaStd (64 + 8 * p + b)
  let z6b : Nat → BitVec 32 := fun b => mlDsaZetaBar (64 + 8 * p + b)
  let z7 : Nat → BitVec 32 := fun b => mlDsaZetaStd (128 + 16 * p + b)
  let z7b : Nat → BitVec 32 := fun b => mlDsaZetaBar (128 + 16 * p + b)
  let t194 := s0
  have hrip194 : t194.rip = BitVec.ofNat 64 (baseNttPtr + 1294 + 6) := hrip
  have hm194_eq : t194.mem = s0.mem := rfl
  have hr194_eq : t194.regs = s0.regs := rfl
  have hz194_keep : ∀ m, m < 7 ∨ m = 8 ∨ m = 10 → t194.zmm m = s0.zmm m := fun _ _ => rfl
  -- 195-198: load zmm9, 12, 13, 14 = z4b, z5b, z6b, z7b for p = 2*k+1
  obtain ⟨t195, ht195, hrip195, hm195, hr195, hk195, hz195_9, hz195_ne⟩ :=
    exec_evex_load64 (addrVal := roBase + 3480 + 128 * k) (by decide) (by decide) (rip_norm hrip194) (fetch_windowNttPtr 1300) decodeNttPtr_188
      (eaNat_base_disp t194 _ 1 (128 * k) 2101016 (by rw [hr194_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (fun h => by cases h) (by unfold roBase; omega) (by rw [hm194_eq]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  obtain ⟨t196, ht196, hrip196, hm196, hr196, hk196, hz196_12, hz196_ne⟩ :=
    exec_evex_load64 (addrVal := roBase + 4504 + 128 * k) (by decide) (by decide) (rip_norm hrip195) (fetch_windowNttPtr 1310) decodeNttPtr_189
      (eaNat_base_disp t195 _ 1 (128 * k) 2102040 (by rw [hr195, hr194_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (fun h => by cases h) (by unfold roBase; omega) (by rw [hm195, hm194_eq]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  obtain ⟨t197, ht197, hrip197, hm197, hr197, hk197, hz197_13, hz197_ne⟩ :=
    exec_evex_load64 (addrVal := roBase + 5528 + 128 * k) (by decide) (by decide) (rip_norm hrip196) (fetch_windowNttPtr 1320) decodeNttPtr_190
      (eaNat_base_disp t196 _ 1 (128 * k) 2103064 (by rw [hr196, hr195, hr194_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (fun h => by cases h) (by unfold roBase; omega) (by rw [hm196, hm195, hm194_eq]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  obtain ⟨t198, ht198, hrip198, hm198, hr198, hk198, hz198_14, hz198_ne⟩ :=
    exec_evex_load64 (addrVal := roBase + 6552 + 128 * k) (by decide) (by decide) (rip_norm hrip197) (fetch_windowNttPtr 1330) decodeNttPtr_191
      (eaNat_base_disp t197 _ 1 (128 * k) 2104088 (by rw [hr197, hr196, hr195, hr194_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (fun h => by cases h) (by unfold roBase; omega) (by rw [hm197, hm196, hm195, hm194_eq]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  have hm198_eq : t198.mem = s0.mem := by rw [hm198, hm197, hm196, hm195, hm194_eq]
  have hr198_eq : t198.regs = s0.regs := by rw [hr198, hr197, hr196, hr195, hr194_eq]
  have hz198_keep : ∀ m, m < 7 ∨ m = 8 ∨ m = 10 → t198.zmm m = s0.zmm m := fun m hm => by
    rw [hz198_ne m (by omega), hz197_ne m (by omega), hz196_ne m (by omega), hz195_ne m (by omega), hz194_keep m hm]
  have hZB4 : Zmm32 t198 9 (fun j => z4b (fwdZ4Blk j)) := by
    rw [Zmm32, hz198_ne 9 (by decide), hz197_ne 9 (by decide), hz196_ne 9 (by decide), hz195_9, hm194_eq]
    have h := rodata_load64_zmm32 hro (off := 3416 + 64 * p) (by unfold roLen; omega) (ro_fwd_z4q p (by omega))
    simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 3416 + 64 * (2 * k + 1) = 3480 + 128 * k by omega, Nat.add_assoc] using h
  have hZB5 : Zmm32 t198 12 (fun j => z5b (fwdZ5Blk j)) := by
    rw [Zmm32, hz198_ne 12 (by decide), hz197_ne 12 (by decide), hz196_12, hm195, hm194_eq]
    have h := rodata_load64_zmm32 hro (off := 4440 + 64 * p) (by unfold roLen; omega) (ro_fwd_z5q p (by omega))
    simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 4440 + 64 * (2 * k + 1) = 4504 + 128 * k by omega, Nat.add_assoc] using h
  have hZB6 : Zmm32 t198 13 (fun j => z6b (fwdZ6Blk j)) := by
    rw [Zmm32, hz198_ne 13 (by decide), hz197_13, hm196, hm195, hm194_eq]
    have h := rodata_load64_zmm32 hro (off := 5464 + 64 * p) (by unfold roLen; omega) (ro_fwd_z6q p (by omega))
    simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 5464 + 64 * (2 * k + 1) = 5528 + 128 * k by omega, Nat.add_assoc] using h
  have hZB7 : Zmm32 t198 14 (fun j => z7b (fwdZ7Blk j)) := by
    rw [Zmm32, hz198_14, hm197, hm196, hm195, hm194_eq]
    have h := rodata_load64_zmm32 hro (off := 6488 + 64 * p) (by unfold roLen; omega) (ro_fwd_z7q p (by omega))
    simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 6488 + 64 * (2 * k + 1) = 6552 + 128 * k by omega, Nat.add_assoc] using h
  -- Stage 4: 199-210
  let a4 := insert256_1_32F lo0 hi0
  let b4 := shuf128_32F 238 lo0 hi0
  let t4 : Nat → BitVec 32 := fun j => shoupMul (b4 j) (z4 (fwdZ4Blk j)) (z4b (fwdZ4Blk j))
  let lo4 := fwdS4Lo z4 z4b lo0 hi0
  let hi4 := fwdS4Hi z4 z4b lo0 hi0
  obtain ⟨t199, ht199, hrip199, hm199, hr199, hk199, hz199_15, hz199_ne⟩ :=
    exec_evex_insert256_1 (by decide) (by decide) (rip_norm hrip198) (fetch_windowNttPtr 1340) decodeNttPtr_192
  obtain ⟨t200, ht200, hrip200, hm200, hr200, hk200, hz200_7, hz200_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip199) (fetch_windowNttPtr 1347) decodeNttPtr_193 rfl
  have hL3_2_at198 : Zmm32 t198 11 lo0 := Zmm32.of_zmm_eq hL3_2 (by rw [hz198_ne 11 (by decide), hz197_ne 11 (by decide), hz196_ne 11 (by decide), hz195_ne 11 (by decide)])
  have hL3_3_at198 : Zmm32 t198 7 hi0 := Zmm32.of_zmm_eq hL3_3 (by rw [hz198_ne 7 (by decide), hz197_ne 7 (by decide), hz196_ne 7 (by decide), hz195_ne 7 (by decide)])
  have hA4 : Zmm32 t200 15 a4 := fun j hj => by rw [hz200_ne 15 (by decide), hz199_15]; exact lane32_insert256_1 _ _ lo0 hi0 hL3_2_at198 hL3_3_at198 j hj
  have hB4 : Zmm32 t200 7 b4 := fun j hj => by rw [hz200_7]; exact lane32_shuf128 238 _ _ _ _ _ _ (Zmm32.of_zmm_eq hL3_2_at198 (hz199_ne 11 (by decide))) (Zmm32.of_zmm_eq hL3_3_at198 (hz199_ne 7 (by decide))) j hj
  obtain ⟨t205, ht205, hrip205, hm205, hr205, hk205, hQ4, hz205_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun j => z4b (fwdZ4Blk j)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip200)
      (fetch_windowNttPtr 1354) decodeNttPtr_194 (fetch_windowNttPtr 1360) decodeNttPtr_195
      (fetch_windowNttPtr 1367) decodeNttPtr_196 (fetch_windowNttPtr 1373) decodeNttPtr_197
      (fetch_windowNttPtr 1380) decodeNttPtr_198
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB4 (Zmm32.of_zmm_eq hZB4 (by rw [hz200_ne 9 (by decide), hz199_ne 9 (by decide)])).toEven
      (fun j _ => congrArg z4b (fwdZ4Blk_pair j))
      (by unfold ZmmHi32Mask; rw [hz200_ne 0 (by decide), hz199_ne 0 (by decide), hz198_keep 0 (by omega)]; exact hz0)
  have hm205_eq : t205.mem = s0.mem := by rw [hm205, hm200, hm199, hm198_eq]
  have hr205_eq : t205.regs = s0.regs := by rw [hr205, hr200, hr199, hr198_eq]
  obtain ⟨t208, ht208, hrip208, hm208, hr208, hk208, hT4, hz208_ne⟩ :=
    exec_shoup_tail3_mem (addrVal := roBase + 2968 + 128 * k) (fz := fun j => z4 (fwdZ4Blk j)) (fzb := fun j => z4b (fwdZ4Blk j))
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip205)
      (fetch_windowNttPtr 1387) decodeNttPtr_199 (fetch_windowNttPtr 1397) decodeNttPtr_200
      (fetch_windowNttPtr 1403) decodeNttPtr_201
      (eaNat_base_disp t205 _ 1 (128 * k) 2100504 (by rw [hr205_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inl rfl) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl]; unfold roBase; omega) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl, hm205_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (t205.mem.readLE _ 64) 32 j = _; rw [hm205_eq]; have h := rodata_load64_elem hro (off := 2904 + 64 * p) (by unfold roLen; omega) (ro_fwd_z4 p (by omega)) j hj
          simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 2904 + 64 * (2 * k + 1) = 2968 + 128 * k by omega, Nat.add_assoc] using h)
      (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hB4 (hz205_ne 7 (by decide) (by decide) (by decide))) hQ4
      (Zmm32.of_zmm_eq hz1 (by rw [hz205_ne 1 (by decide) (by decide) (by decide), hz200_ne 1 (by decide), hz199_ne 1 (by decide), hz198_keep 1 (by omega)]))
  obtain ⟨t209, ht209, hrip209, hm209, hr209, hk209, hz209_9, hz209_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip208) (fetch_windowNttPtr 1409) decodeNttPtr_202 rfl
  obtain ⟨t210, ht210, hrip210, hm210, hr210, hk210, hz210_7, hz210_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip209) (fetch_windowNttPtr 1415) decodeNttPtr_203 rfl
  have hA4_at208 : Zmm32 t208 15 a4 := Zmm32.of_zmm_eq hA4 (by rw [hz208_ne 15 (by decide) (by decide) (by decide), hz205_ne 15 (by decide) (by decide) (by decide)])
  have hLo4 : Zmm32 t210 9 lo4 := fun j hj => by
    rw [hz210_ne 9 (by decide), hz209_9, lane32_add _ _ _ _ _ hT4 hA4_at208 j hj]; congr 1; exact BitVec.add_comm _ _
  have hHi4 : Zmm32 t210 7 hi4 := fun j hj => by
    rw [hz210_7, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hA4_at208 (hz209_ne 15 (by decide))) (Zmm32.of_zmm_eq hT4 (hz209_ne 7 (by decide))) j hj]; rfl
  have hz210_keep : ∀ m, m < 7 ∨ m = 8 ∨ m = 10 ∨ m = 12 ∨ m = 13 ∨ m = 14 → t210.zmm m = t198.zmm m := fun m hm => by
    rcases hm with h | rfl | rfl | rfl | rfl | rfl
    · rw [hz210_ne m (by omega), hz209_ne m (by omega), hz208_ne m (by omega) (by omega) (by omega),
          hz205_ne m (by omega) (by omega) (by omega), hz200_ne m (by omega), hz199_ne m (by omega)]
    all_goals rw [hz210_ne _ (by decide), hz209_ne _ (by decide), hz208_ne _ (by decide) (by decide) (by decide),
                  hz205_ne _ (by decide) (by decide) (by decide), hz200_ne _ (by decide), hz199_ne _ (by decide)]
  have hm210_eq : t210.mem = s0.mem := by rw [hm210, hm209, hm208, hm205_eq]
  have hr210_eq : t210.regs = s0.regs := by rw [hr210, hr209, hr208, hr205_eq]
  -- Stage 5: 211-222
  let a5 := shuf128_32F 136 lo4 hi4
  let b5 := shuf128_32F 221 lo4 hi4
  let t5 : Nat → BitVec 32 := fun j => shoupMul (b5 j) (z5 (fwdZ5Blk j)) (z5b (fwdZ5Blk j))
  let lo5 := fwdS5Lo z5 z5b lo4 hi4
  let hi5 := fwdS5Hi z5 z5b lo4 hi4
  obtain ⟨t211, ht211, hrip211, hm211, hr211, hk211, hz211_11, hz211_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip210) (fetch_windowNttPtr 1421) decodeNttPtr_204 rfl
  obtain ⟨t212, ht212, hrip212, hm212, hr212, hk212, hz212_7, hz212_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip211) (fetch_windowNttPtr 1428) decodeNttPtr_205 rfl
  have hA5 : Zmm32 t212 11 a5 := fun j hj => by rw [hz212_ne 11 (by decide), hz211_11]; exact lane32_shuf128 136 _ _ _ _ _ _ hLo4 hHi4 j hj
  have hB5 : Zmm32 t212 7 b5 := fun j hj => by rw [hz212_7]; exact lane32_shuf128 221 _ _ _ _ _ _ (Zmm32.of_zmm_eq hLo4 (hz211_ne 9 (by decide))) (Zmm32.of_zmm_eq hHi4 (hz211_ne 7 (by decide))) j hj
  obtain ⟨t217, ht217, hrip217, hm217, hr217, hk217, hQ5, hz217_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun j => z5b (fwdZ5Blk j)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip212)
      (fetch_windowNttPtr 1435) decodeNttPtr_206 (fetch_windowNttPtr 1441) decodeNttPtr_207
      (fetch_windowNttPtr 1448) decodeNttPtr_208 (fetch_windowNttPtr 1454) decodeNttPtr_209
      (fetch_windowNttPtr 1461) decodeNttPtr_210
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB5 (Zmm32.of_zmm_eq hZB5 (by rw [hz212_ne 12 (by decide), hz211_ne 12 (by decide), hz210_keep 12 (by omega)])).toEven
      (fun j hj => by congr 1; unfold fwdZ5Blk; rw [show (2 * j + 1) / 4 = 2 * j / 4 by omega])
      (by unfold ZmmHi32Mask; rw [hz212_ne 0 (by decide), hz211_ne 0 (by decide), hz210_keep 0 (by omega), hz198_keep 0 (by omega)]; exact hz0)
  have hm217_eq : t217.mem = s0.mem := by rw [hm217, hm212, hm211, hm210_eq]
  have hr217_eq : t217.regs = s0.regs := by rw [hr217, hr212, hr211, hr210_eq]
  obtain ⟨t220, ht220, hrip220, hm220, hr220, hk220, hT5, hz220_ne⟩ :=
    exec_shoup_tail3_mem (addrVal := roBase + 3992 + 128 * k) (fz := fun j => z5 (fwdZ5Blk j)) (fzb := fun j => z5b (fwdZ5Blk j))
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip217)
      (fetch_windowNttPtr 1468) decodeNttPtr_211 (fetch_windowNttPtr 1478) decodeNttPtr_212
      (fetch_windowNttPtr 1484) decodeNttPtr_213
      (eaNat_base_disp t217 _ 1 (128 * k) 2101528 (by rw [hr217_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inl rfl) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl]; unfold roBase; omega) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl, hm217_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (t217.mem.readLE _ 64) 32 j = _; rw [hm217_eq]; have h := rodata_load64_elem hro (off := 3928 + 64 * p) (by unfold roLen; omega) (ro_fwd_z5 p (by omega)) j hj
          simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 3928 + 64 * (2 * k + 1) = 3992 + 128 * k by omega, Nat.add_assoc] using h)
      (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hB5 (hz217_ne 7 (by decide) (by decide) (by decide))) hQ5
      (Zmm32.of_zmm_eq hz1 (by rw [hz217_ne 1 (by decide) (by decide) (by decide), hz212_ne 1 (by decide), hz211_ne 1 (by decide), hz210_keep 1 (by omega), hz198_keep 1 (by omega)]))
  obtain ⟨t221, ht221, hrip221, hm221, hr221, hk221, hz221_9, hz221_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip220) (fetch_windowNttPtr 1490) decodeNttPtr_214 rfl
  obtain ⟨t222, ht222, hrip222, hm222, hr222, hk222, hz222_7, hz222_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip221) (fetch_windowNttPtr 1496) decodeNttPtr_215 rfl
  have hA5_at220 : Zmm32 t220 11 a5 := Zmm32.of_zmm_eq hA5 (by rw [hz220_ne 11 (by decide) (by decide) (by decide), hz217_ne 11 (by decide) (by decide) (by decide)])
  have hLo5 : Zmm32 t222 9 lo5 := fun j hj => by
    rw [hz222_ne 9 (by decide), hz221_9, lane32_add _ _ _ _ _ hT5 hA5_at220 j hj]; congr 1; exact BitVec.add_comm _ _
  have hHi5 : Zmm32 t222 7 hi5 := fun j hj => by
    rw [hz222_7, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hA5_at220 (hz221_ne 11 (by decide))) (Zmm32.of_zmm_eq hT5 (hz221_ne 7 (by decide))) j hj]; rfl
  have hz222_keep : ∀ m, m < 7 ∨ m = 8 ∨ m = 10 ∨ m = 13 ∨ m = 14 → t222.zmm m = t198.zmm m := fun m hm => by
    rcases hm with h | rfl | rfl | rfl | rfl
    · rw [hz222_ne m (by omega), hz221_ne m (by omega), hz220_ne m (by omega) (by omega) (by omega),
          hz217_ne m (by omega) (by omega) (by omega), hz212_ne m (by omega), hz211_ne m (by omega), hz210_keep m (Or.inl h)]
    all_goals rw [hz222_ne _ (by decide), hz221_ne _ (by decide), hz220_ne _ (by decide) (by decide) (by decide),
                  hz217_ne _ (by decide) (by decide) (by decide), hz212_ne _ (by decide), hz211_ne _ (by decide), hz210_keep _ (by decide)]
  have hm222_eq : t222.mem = s0.mem := by rw [hm222, hm221, hm220, hm217_eq]
  have hr222_eq : t222.regs = s0.regs := by rw [hr222, hr221, hr220, hr217_eq]
  refine ⟨t222, ?_, rip_norm hrip222, hm222_eq, hr222_eq, ?_, hLo5, hHi5,
    Zmm32.of_zmm_eq hZB6 (hz222_keep 13 (by omega)),
    Zmm32.of_zmm_eq hZB7 (hz222_keep 14 (by omega))⟩
  · simpa only [nttPass2Short1ATrace, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc, show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl] using
      ht195.trans ht196 |>.trans ht197 |>.trans ht198 |>.trans ht199 |>.trans ht200 |>.trans ht205
      |>.trans ht208 |>.trans ht209 |>.trans ht210 |>.trans ht211 |>.trans ht212 |>.trans ht217
      |>.trans ht220 |>.trans ht221 |>.trans ht222
  · intro m hm; rw [hz222_keep m (by omega), hz198_keep m hm]

private theorem ntt_pass2_l3b_short1_a
    (s0 : State) (k : Nat) (f : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseNttPtr + 1221))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 (4 * k))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz7 : Zmm32 s0 7 (fun j => fwdL2 f (64 * k + 32 + j)))
    (hz9 : Zmm32 s0 9 (fun j => fwdL2 f (64 * k + 48 + j))) :
    ∃ s1, ExecTo 39 s0 s1 (nttPass2L3bShort1ATrace k) ∧
      s1.rip = BitVec.ofNat 64 (baseNttPtr + 1502) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m, m < 7 ∨ m = 8 ∨ m = 10 → s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 9 (fwdS5Lo (fun b => mlDsaZetaStd (32 + 4 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (32 + 4 * (2 * k + 1) + b))
        (fwdS4Lo (fun b => mlDsaZetaStd (16 + 2 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k + 1) + b)) (fun j => fwdL3 f (64 * k + 32 + j)) (fun j => fwdL3 f (64 * k + 32 + (16 + j))))
        (fwdS4Hi (fun b => mlDsaZetaStd (16 + 2 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k + 1) + b)) (fun j => fwdL3 f (64 * k + 32 + j)) (fun j => fwdL3 f (64 * k + 32 + (16 + j))))) ∧
      Zmm32 s1 7 (fwdS5Hi (fun b => mlDsaZetaStd (32 + 4 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (32 + 4 * (2 * k + 1) + b))
        (fwdS4Lo (fun b => mlDsaZetaStd (16 + 2 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k + 1) + b)) (fun j => fwdL3 f (64 * k + 32 + j)) (fun j => fwdL3 f (64 * k + 32 + (16 + j))))
        (fwdS4Hi (fun b => mlDsaZetaStd (16 + 2 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k + 1) + b)) (fun j => fwdL3 f (64 * k + 32 + j)) (fun j => fwdL3 f (64 * k + 32 + (16 + j))))) ∧
      Zmm32 s1 13 (fun j => mlDsaZetaBar (64 + 8 * (2 * k + 1) + fwdZ6Blk j)) ∧
      Zmm32 s1 14 (fun j => mlDsaZetaBar (128 + 16 * (2 * k + 1) + fwdZ7Blk j)) := by
  obtain ⟨sM, htL, hripM, hmM, hrM, hzM, hL3_2, hL3_3⟩ :=
    ntt_pass2_l3b s0 k f hk hrip hr0 hro hz0 hz1 hz7 hz9
  obtain ⟨s1, htS, hrip1, hm1, hr1', hz1', hLo5, hHi5, hZB6, hZB7⟩ :=
    ntt_pass2_short1_a sM k (fun j => fwdL3 f (64 * k + 32 + j)) (fun j => fwdL3 f (64 * k + 32 + (16 + j))) hk hripM
      (by rw [hrM, hr1]) (by rw [hmM]; exact hro)
      (by unfold ZmmHi32Mask; rw [hzM 0 (by omega)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (hzM 1 (by omega)))
      hL3_2 (fun j hj => by simpa only [show 64 * k + 32 + (16 + j) = 64 * k + 48 + j by omega] using hL3_3 j hj)
  exact ⟨s1, htL.trans htS, hrip1, hm1.trans hmM, hr1'.trans hrM, fun m hm => (hz1' m hm).trans (hzM m hm), hLo5, hHi5, hZB6, hZB7⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
private theorem ntt_pass2_l3b_short1_b
    (s0 : State) (k : Nat) (lo5 hi5 : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseNttPtr + 1502))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz2 : Zmm32 s0 2 fwdPermt2dLo)
    (hz3 : Zmm32 s0 3 fwdPermt2dHi)
    (hz4 : Zmm32 s0 4 (fun _ => half23))
    (hz5 : s0.zmm 5 = 0)
    (hz6 : Zmm32 s0 6 (fun _ => posQ32))
    (hLo5 : Zmm32 s0 9 lo5)
    (hHi5 : Zmm32 s0 7 hi5)
    (hZB6 : Zmm32 s0 13 (fun j => mlDsaZetaBar (64 + 8 * (2 * k + 1) + fwdZ6Blk j)))
    (hZB7 : Zmm32 s0 14 (fun j => mlDsaZetaBar (128 + 16 * (2 * k + 1) + fwdZ7Blk j))) :
    ∃ s1, ExecTo 44 s0 s1 (nttPass2L3bShort1BTrace k) ∧
      s1.rip = BitVec.ofNat 64 (baseNttPtr + 1785) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m, m < 7 ∨ m = 8 ∨ m = 10 → s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 7 (fun j => canonicalLane (reduceLane (permt2d_32F fwdPermt2dLo
        (fwdS7Lo (fun b => mlDsaZetaStd (128 + 16 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (128 + 16 * (2 * k + 1) + b))
          (fwdS6Lo (fun b => mlDsaZetaStd (64 + 8 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k + 1) + b)) lo5 hi5)
          (fwdS6Hi (fun b => mlDsaZetaStd (64 + 8 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k + 1) + b)) lo5 hi5))
        (fwdS7Hi (fun b => mlDsaZetaStd (128 + 16 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (128 + 16 * (2 * k + 1) + b))
          (fwdS6Lo (fun b => mlDsaZetaStd (64 + 8 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k + 1) + b)) lo5 hi5)
          (fwdS6Hi (fun b => mlDsaZetaStd (64 + 8 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k + 1) + b)) lo5 hi5)) j))) ∧
      Zmm32 s1 9 (fun j => canonicalLane (reduceLane (permt2d_32F fwdPermt2dHi
        (fwdS7Lo (fun b => mlDsaZetaStd (128 + 16 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (128 + 16 * (2 * k + 1) + b))
          (fwdS6Lo (fun b => mlDsaZetaStd (64 + 8 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k + 1) + b)) lo5 hi5)
          (fwdS6Hi (fun b => mlDsaZetaStd (64 + 8 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k + 1) + b)) lo5 hi5))
        (fwdS7Hi (fun b => mlDsaZetaStd (128 + 16 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (128 + 16 * (2 * k + 1) + b))
          (fwdS6Lo (fun b => mlDsaZetaStd (64 + 8 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k + 1) + b)) lo5 hi5)
          (fwdS6Hi (fun b => mlDsaZetaStd (64 + 8 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k + 1) + b)) lo5 hi5)) j))) := by
  let p := 2 * k + 1
  let z6 : Nat → BitVec 32 := fun b => mlDsaZetaStd (64 + 8 * p + b)
  let z6b : Nat → BitVec 32 := fun b => mlDsaZetaBar (64 + 8 * p + b)
  let z7 : Nat → BitVec 32 := fun b => mlDsaZetaStd (128 + 16 * p + b)
  let z7b : Nat → BitVec 32 := fun b => mlDsaZetaBar (128 + 16 * p + b)
  let t222 := s0
  let t198 := s0
  have hrip222 : t222.rip = BitVec.ofNat 64 (baseNttPtr + 1496 + 6) := hrip
  have hm222_eq : t222.mem = s0.mem := rfl
  have hr222_eq : t222.regs = s0.regs := rfl
  have hz222_keep : ∀ m, m < 7 ∨ m = 8 ∨ m = 10 ∨ m = 13 ∨ m = 14 → t222.zmm m = t198.zmm m := fun _ _ => rfl
  have hz198_keep : ∀ m, m < 7 ∨ m = 8 ∨ m = 10 → t198.zmm m = s0.zmm m := fun _ _ => rfl
  -- Stage 6: 223-234
  let a6 := unpckl64_32F lo5 hi5
  let b6 := unpckh64_32F lo5 hi5
  let t6 : Nat → BitVec 32 := fun j => shoupMul (b6 j) (z6 (fwdZ6Blk j)) (z6b (fwdZ6Blk j))
  let lo6 := fwdS6Lo z6 z6b lo5 hi5
  let hi6 := fwdS6Hi z6 z6b lo5 hi5
  obtain ⟨t223, ht223, hrip223, hm223, hr223, hk223, hz223_11, hz223_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip222) (fetch_windowNttPtr 1502) decodeNttPtr_216 rfl
  obtain ⟨t224, ht224, hrip224, hm224, hr224, hk224, hz224_7, hz224_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip223) (fetch_windowNttPtr 1508) decodeNttPtr_217 rfl
  have hA6 : Zmm32 t224 11 a6 := fun j hj => by rw [hz224_ne 11 (by decide), hz223_11]; exact lane32_unpckl64 _ _ _ _ _ hLo5 hHi5 j hj
  have hB6 : Zmm32 t224 7 b6 := fun j hj => by rw [hz224_7]; exact lane32_unpckh64 _ _ _ _ _ (Zmm32.of_zmm_eq hLo5 (hz223_ne 9 (by decide))) (Zmm32.of_zmm_eq hHi5 (hz223_ne 7 (by decide))) j hj
  obtain ⟨t229, ht229, hrip229, hm229, hr229, hk229, hQ6, hz229_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun j => z6b (fwdZ6Blk j)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip224)
      (fetch_windowNttPtr 1514) decodeNttPtr_218 (fetch_windowNttPtr 1520) decodeNttPtr_219
      (fetch_windowNttPtr 1527) decodeNttPtr_220 (fetch_windowNttPtr 1533) decodeNttPtr_221
      (fetch_windowNttPtr 1540) decodeNttPtr_222
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB6 (Zmm32.of_zmm_eq hZB6 (by rw [hz224_ne 13 (by decide), hz223_ne 13 (by decide), hz222_keep 13 (by omega)])).toEven
      (fun j hj => by congr 1; unfold fwdZ6Blk; rw [show (2 * j + 1) / 2 = 2 * j / 2 by omega])
      (by unfold ZmmHi32Mask; rw [hz224_ne 0 (by decide), hz223_ne 0 (by decide), hz222_keep 0 (by omega), hz198_keep 0 (by omega)]; exact hz0)
  have hm229_eq : t229.mem = s0.mem := by rw [hm229, hm224, hm223, hm222_eq]
  have hr229_eq : t229.regs = s0.regs := by rw [hr229, hr224, hr223, hr222_eq]
  obtain ⟨t232, ht232, hrip232, hm232, hr232, hk232, hT6, hz232_ne⟩ :=
    exec_shoup_tail3_mem (addrVal := roBase + 5016 + 128 * k) (fz := fun j => z6 (fwdZ6Blk j)) (fzb := fun j => z6b (fwdZ6Blk j))
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip229)
      (fetch_windowNttPtr 1547) decodeNttPtr_223 (fetch_windowNttPtr 1557) decodeNttPtr_224
      (fetch_windowNttPtr 1563) decodeNttPtr_225
      (eaNat_base_disp t229 _ 1 (128 * k) 2102552 (by rw [hr229_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inl rfl) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl]; unfold roBase; omega) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl, hm229_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (t229.mem.readLE _ 64) 32 j = _; rw [hm229_eq]; have h := rodata_load64_elem hro (off := 4952 + 64 * p) (by unfold roLen; omega) (ro_fwd_z6 p (by omega)) j hj
          simpa only [p, z6, z6b, z7, z7b, show 4952 + 64 * (2 * k + 1) = 5016 + 128 * k by omega, Nat.add_assoc] using h)
      (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hB6 (hz229_ne 7 (by decide) (by decide) (by decide))) hQ6
      (Zmm32.of_zmm_eq hz1 (by rw [hz229_ne 1 (by decide) (by decide) (by decide), hz224_ne 1 (by decide), hz223_ne 1 (by decide), hz222_keep 1 (by omega), hz198_keep 1 (by omega)]))
  obtain ⟨t233, ht233, hrip233, hm233, hr233, hk233, hz233_9, hz233_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip232) (fetch_windowNttPtr 1569) decodeNttPtr_226 rfl
  obtain ⟨t234, ht234, hrip234, hm234, hr234, hk234, hz234_7, hz234_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip233) (fetch_windowNttPtr 1575) decodeNttPtr_227 rfl
  have hA6_at232 : Zmm32 t232 11 a6 := Zmm32.of_zmm_eq hA6 (by rw [hz232_ne 11 (by decide) (by decide) (by decide), hz229_ne 11 (by decide) (by decide) (by decide)])
  have hLo6 : Zmm32 t234 9 lo6 := fun j hj => by
    rw [hz234_ne 9 (by decide), hz233_9, lane32_add _ _ _ _ _ hT6 hA6_at232 j hj]; congr 1; exact BitVec.add_comm _ _
  have hHi6 : Zmm32 t234 7 hi6 := fun j hj => by
    rw [hz234_7, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hA6_at232 (hz233_ne 11 (by decide))) (Zmm32.of_zmm_eq hT6 (hz233_ne 7 (by decide))) j hj]; rfl
  have hz234_keep : ∀ m, m < 7 ∨ m = 8 ∨ m = 10 ∨ m = 14 → t234.zmm m = t198.zmm m := fun m hm => by
    rcases hm with h | rfl | rfl | rfl
    · rw [hz234_ne m (by omega), hz233_ne m (by omega), hz232_ne m (by omega) (by omega) (by omega),
          hz229_ne m (by omega) (by omega) (by omega), hz224_ne m (by omega), hz223_ne m (by omega), hz222_keep m (Or.inl h)]
    all_goals rw [hz234_ne _ (by decide), hz233_ne _ (by decide), hz232_ne _ (by decide) (by decide) (by decide),
                  hz229_ne _ (by decide) (by decide) (by decide), hz224_ne _ (by decide), hz223_ne _ (by decide), hz222_keep _ (by decide)]
  have hm234_eq : t234.mem = s0.mem := by rw [hm234, hm233, hm232, hm229_eq]
  have hr234_eq : t234.regs = s0.regs := by rw [hr234, hr233, hr232, hr229_eq]
  -- Stage 7 + permt2d: 235-250
  let a7 := shufps_32F 136 lo6 hi6
  let b7 := shufps_32F 221 lo6 hi6
  let t7 : Nat → BitVec 32 := fun j => shoupMul (b7 j) (z7 (fwdZ7Blk j)) (z7b (fwdZ7Blk j))
  let lo7 := fwdS7Lo z7 z7b lo6 hi6
  let hi7 := fwdS7Hi z7 z7b lo6 hi6
  obtain ⟨t235, ht235, hrip235, hm235, hr235, hk235, hz235_11, hz235_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip234) (fetch_windowNttPtr 1581) decodeNttPtr_228 rfl
  have hB7 : Zmm32 t235 11 b7 := fun j hj => by rw [hz235_11]; exact lane32_shufps 221 _ _ _ _ _ hLo6 hHi6 j hj
  obtain ⟨t240, ht240, hrip240, hm240, hr240, hk240, hE240, hO240, hz240_ne⟩ :=
    exec_shoup_qhat5_vec (fzb := fun j => z7b (fwdZ7Blk j)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip235)
      (fetch_windowNttPtr 1588) decodeNttPtr_229 (fetch_windowNttPtr 1594) decodeNttPtr_230
      (fetch_windowNttPtr 1601) decodeNttPtr_231 (fetch_windowNttPtr 1608) decodeNttPtr_232
      (fetch_windowNttPtr 1614) decodeNttPtr_233
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB7 (Zmm32.of_zmm_eq hZB7 (by rw [hz235_ne 14 (by decide), hz234_keep 14 (by omega)]))
  have hm240_eq : t240.mem = s0.mem := by rw [hm240, hm235, hm234_eq]
  have hr240_eq : t240.regs = s0.regs := by rw [hr240, hr235, hr234_eq]
  obtain ⟨t244, ht244, hrip244, hm244, hr244, hk244, hT7, hz244_ne⟩ :=
    exec_shoup_tail4_mem_interleaved (addrVal := roBase + 6040 + 128 * k) (fz := fun j => z7 (fwdZ7Blk j)) (fzb := fun j => z7b (fwdZ7Blk j))
      (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip240)
      (fetch_windowNttPtr 1621) decodeNttPtr_234 (fetch_windowNttPtr 1631) decodeNttPtr_235
      (fetch_windowNttPtr 1638) decodeNttPtr_236 (fetch_windowNttPtr 1644) decodeNttPtr_237
      (eaNat_base_disp t240 _ 1 (128 * k) 2103576 (by rw [hr240_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inl rfl) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl]; unfold roBase; omega) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl, hm240_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (t240.mem.readLE _ 64) 32 j = _; rw [hm240_eq]; have h := rodata_load64_elem hro (off := 5976 + 64 * p) (by unfold roLen; omega) (ro_fwd_z7 p (by omega)) j hj
          simpa only [p, z6, z6b, z7, z7b, show 5976 + 64 * (2 * k + 1) = 6040 + 128 * k by omega, Nat.add_assoc] using h)
      (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hB7 (hz240_ne 11 (by decide) (by decide) (by decide) (by decide))) hE240 hO240
      (by unfold ZmmHi32Mask; rw [hz240_ne 0 (by decide) (by decide) (by decide) (by decide), hz235_ne 0 (by decide), hz234_keep 0 (by omega), hz198_keep 0 (by omega)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (by rw [hz240_ne 1 (by decide) (by decide) (by decide) (by decide), hz235_ne 1 (by decide), hz234_keep 1 (by omega), hz198_keep 1 (by omega)]))
  obtain ⟨t245, ht245, hrip245, hm245, hr245, hk245, hz245_7, hz245_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip244) (fetch_windowNttPtr 1650) decodeNttPtr_238 rfl
  obtain ⟨t246, ht246, hrip246, hm246, hr246, hk246, hz246_9, hz246_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip245) (fetch_windowNttPtr 1657) decodeNttPtr_239 rfl
  obtain ⟨t247, ht247, hrip247, hm247, hr247, hk247, hz247_7, hz247_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip246) (fetch_windowNttPtr 1663) decodeNttPtr_240 rfl
  have hA7 : Zmm32 t245 7 a7 := fun j hj => by
    rw [hz245_7]; exact lane32_shufps 136 _ _ _ _ _
      (Zmm32.of_zmm_eq hLo6 (by rw [hz244_ne 9 (by decide) (by decide) (by decide) (by decide), hz240_ne 9 (by decide) (by decide) (by decide) (by decide), hz235_ne 9 (by decide)]))
      (Zmm32.of_zmm_eq hHi6 (by rw [hz244_ne 7 (by decide) (by decide) (by decide) (by decide), hz240_ne 7 (by decide) (by decide) (by decide) (by decide), hz235_ne 7 (by decide)])) j hj
  have hLo7 : Zmm32 t247 9 lo7 := fun j hj => by
    rw [hz247_ne 9 (by decide), hz246_9, lane32_add _ _ _ _ _ (Zmm32.of_zmm_eq hT7 (hz245_ne 11 (by decide))) hA7 j hj]; congr 1; exact BitVec.add_comm _ _
  have hHi7 : Zmm32 t247 7 hi7 := fun j hj => by
    rw [hz247_7, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hA7 (hz246_ne 7 (by decide))) (Zmm32.of_zmm_eq hT7 (by rw [hz246_ne 11 (by decide), hz245_ne 11 (by decide)])) j hj]; rfl
  -- 248-250: vmovdqa64 zmm11, zmm9; vpermt2d zmm11, zmm2, zmm7; vpermt2d zmm9, zmm3, zmm7
  obtain ⟨t248, ht248, hrip248, hm248, hr248, hk248, hz248_11, hz248_ne⟩ :=
    exec_evex_mov_rr (by decide) (by decide) (rip_norm hrip247) (fetch_windowNttPtr 1669) decodeNttPtr_241
  obtain ⟨t249, ht249, hrip249, hm249, hr249, hk249, hz249_11, hz249_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip248) (fetch_windowNttPtr 1675) decodeNttPtr_242 rfl
  obtain ⟨t250, ht250, hrip250, hm250, hr250, hk250, hz250_9, hz250_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip249) (fetch_windowNttPtr 1681) decodeNttPtr_243 rfl
  have hz250_keep : ∀ m, m < 7 ∨ m = 8 ∨ m = 10 → t250.zmm m = s0.zmm m := fun m hm => by
    rcases hm with h | rfl | rfl
    · rw [hz250_ne m (by omega), hz249_ne m (by omega), hz248_ne m (by omega), hz247_ne m (by omega),
          hz246_ne m (by omega), hz245_ne m (by omega), hz244_ne m (by omega) (by omega) (by omega) (by omega),
          hz240_ne m (by omega) (by omega) (by omega) (by omega), hz235_ne m (by omega),
          hz234_keep m (Or.inl h), hz198_keep m (Or.inl h)]
    all_goals rw [hz250_ne _ (by decide), hz249_ne _ (by decide), hz248_ne _ (by decide), hz247_ne _ (by decide),
                  hz246_ne _ (by decide), hz245_ne _ (by decide), hz244_ne _ (by decide) (by decide) (by decide) (by decide),
                  hz240_ne _ (by decide) (by decide) (by decide) (by decide), hz235_ne _ (by decide),
                  hz234_keep _ (by decide), hz198_keep _ (by decide)]
  have hOutLo : Zmm32 t250 11 (fun j => permt2d_32F fwdPermt2dLo lo7 hi7 j) := fun j hj => by
    rw [hz250_ne 11 (by decide), hz249_11]
    exact lane32_permt2d _ _ _ lo7 fwdPermt2dLo hi7 (fun j hj => by rw [hz248_11]; exact hLo7 j hj) (Zmm32.of_zmm_eq hz2 (by rw [hz248_ne 2 (by decide), hz247_ne 2 (by decide), hz246_ne 2 (by decide), hz245_ne 2 (by decide), hz244_ne 2 (by decide) (by decide) (by decide) (by decide), hz240_ne 2 (by decide) (by decide) (by decide) (by decide), hz235_ne 2 (by decide), hz234_keep 2 (by omega), hz198_keep 2 (by omega)])) (Zmm32.of_zmm_eq hHi7 (hz248_ne 7 (by decide))) j hj
  have hOutHi : Zmm32 t250 9 (fun j => permt2d_32F fwdPermt2dHi lo7 hi7 j) := fun j hj => by
    rw [hz250_9]
    exact lane32_permt2d _ _ _ lo7 fwdPermt2dHi hi7 (Zmm32.of_zmm_eq hLo7 (by rw [hz249_ne 9 (by decide), hz248_ne 9 (by decide)])) (Zmm32.of_zmm_eq hz3 (by rw [hz249_ne 3 (by decide), hz248_ne 3 (by decide), hz247_ne 3 (by decide), hz246_ne 3 (by decide), hz245_ne 3 (by decide), hz244_ne 3 (by decide) (by decide) (by decide) (by decide), hz240_ne 3 (by decide) (by decide) (by decide) (by decide), hz235_ne 3 (by decide), hz234_keep 3 (by omega), hz198_keep 3 (by omega)])) (Zmm32.of_zmm_eq hHi7 (by rw [hz249_ne 7 (by decide), hz248_ne 7 (by decide)])) j hj
  -- 251-258: reduce_canonical_out (zmm11 -> zmm7)
  obtain ⟨t258, ht258, hrip258, hm258, hr258, hRC1, hz258_ne⟩ :=
    exec_reduce_canonical_out (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip250)
      (fetch_windowNttPtr 1687) decodeNttPtr_244 (fetch_windowNttPtr 1693) decodeNttPtr_245
      (fetch_windowNttPtr 1700) decodeNttPtr_246 (fetch_windowNttPtr 1706) decodeNttPtr_247
      (fetch_windowNttPtr 1712) decodeNttPtr_248 (fetch_windowNttPtr 1718) decodeNttPtr_249
      (fetch_windowNttPtr 1724) decodeNttPtr_250 (fetch_windowNttPtr 1730) decodeNttPtr_251
      (by decide) (by decide) (by decide) (by decide)
      hOutLo (Zmm32.of_zmm_eq hz4 (hz250_keep 4 (by omega))) (by rw [hz250_keep 5 (by omega), hz5])
      (Zmm32.of_zmm_eq hz6 (hz250_keep 6 (by omega))) (Zmm32.of_zmm_eq hz1 (hz250_keep 1 (by omega)))
  -- 259-266: reduce_canonical_inplace (zmm9 -> zmm9, tmp = zmm11)
  obtain ⟨t266, ht266, hrip266, hm266, hr266, hRC2, hz266_ne⟩ :=
    exec_reduce_canonical_inplace (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip258)
      (fetch_windowNttPtr 1736) decodeNttPtr_252 (fetch_windowNttPtr 1742) decodeNttPtr_253
      (fetch_windowNttPtr 1749) decodeNttPtr_254 (fetch_windowNttPtr 1755) decodeNttPtr_255
      (fetch_windowNttPtr 1761) decodeNttPtr_256 (fetch_windowNttPtr 1767) decodeNttPtr_257
      (fetch_windowNttPtr 1773) decodeNttPtr_258 (fetch_windowNttPtr 1779) decodeNttPtr_259
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hOutHi (hz258_ne 9 (by decide) (by decide)))
      (Zmm32.of_zmm_eq hz4 (by rw [hz258_ne 4 (by decide) (by decide), hz250_keep 4 (by omega)]))
      (by rw [hz258_ne 5 (by decide) (by decide), hz250_keep 5 (by omega), hz5])
      (Zmm32.of_zmm_eq hz6 (by rw [hz258_ne 6 (by decide) (by decide), hz250_keep 6 (by omega)]))
      (Zmm32.of_zmm_eq hz1 (by rw [hz258_ne 1 (by decide) (by decide), hz250_keep 1 (by omega)]))
  refine ⟨t266, ?_, rip_norm hrip266, by rw [hm266, hm258, hm250, hm249, hm248, hm247, hm246, hm245, hm244, hm240_eq],
          by rw [hr266, hr258, hr250, hr249, hr248, hr247, hr246, hr245, hr244, hr240_eq], ?_, ?_, ?_⟩
  · simpa only [nttPass2L3bShort1BTrace, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc, show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl] using ht223.trans ht224 |>.trans ht229
      |>.trans ht232 |>.trans ht233 |>.trans ht234 |>.trans ht235 |>.trans ht240 |>.trans ht244
      |>.trans ht245 |>.trans ht246 |>.trans ht247 |>.trans ht248 |>.trans ht249 |>.trans ht250
      |>.trans ht258 |>.trans ht266
  · intro m hm
    rw [hz266_ne m (by omega) (by omega), hz258_ne m (by omega) (by omega), hz250_keep m hm]
  · exact Zmm32.of_zmm_eq hRC1 (hz266_ne 7 (by decide) (by decide))
  · exact hRC2


private theorem ntt_pass2_l3b_short1
    (s0 : State) (k : Nat) (f : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseNttPtr + 1221))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 (4 * k))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz2 : Zmm32 s0 2 fwdPermt2dLo)
    (hz3 : Zmm32 s0 3 fwdPermt2dHi)
    (hz4 : Zmm32 s0 4 (fun _ => half23))
    (hz5 : s0.zmm 5 = 0)
    (hz6 : Zmm32 s0 6 (fun _ => posQ32))
    (hz7 : Zmm32 s0 7 (fun j => fwdL2 f (64 * k + 32 + j)))
    (hz9 : Zmm32 s0 9 (fun j => fwdL2 f (64 * k + 48 + j))) :
    ∃ s1, ExecTo 83 s0 s1 (nttPass2L3bShort1Trace k) ∧
      s1.rip = BitVec.ofNat 64 (baseNttPtr + 1785) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m, m < 7 ∨ m = 8 ∨ m = 10 → s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 7 (fun j => scalarFwdNtt256 f (64 * k + 32 + j)) ∧
      Zmm32 s1 9 (fun j => scalarFwdNtt256 f (64 * k + 48 + j)) := by
  let p := 2 * k + 1
  let z4 : Nat → BitVec 32 := fun b => mlDsaZetaStd (16 + 2 * p + b)
  let z4b : Nat → BitVec 32 := fun b => mlDsaZetaBar (16 + 2 * p + b)
  let z5 : Nat → BitVec 32 := fun b => mlDsaZetaStd (32 + 4 * p + b)
  let z5b : Nat → BitVec 32 := fun b => mlDsaZetaBar (32 + 4 * p + b)
  let z6 : Nat → BitVec 32 := fun b => mlDsaZetaStd (64 + 8 * p + b)
  let z6b : Nat → BitVec 32 := fun b => mlDsaZetaBar (64 + 8 * p + b)
  let z7 : Nat → BitVec 32 := fun b => mlDsaZetaStd (128 + 16 * p + b)
  let z7b : Nat → BitVec 32 := fun b => mlDsaZetaBar (128 + 16 * p + b)
  let lo0 : Nat → BitVec 32 := fun j => fwdL3 f (64 * k + 32 + j)
  obtain ⟨sM, htA, hripM, hmM, hrM, hzM, hLo5, hHi5, hZB6, hZB7⟩ :=
    ntt_pass2_l3b_short1_a s0 k f hk hrip hr0 hr1 hro hz0 hz1 hz7 hz9
  obtain ⟨s1, htB, hrip1, hm1, hr1', hz1', h7, h9⟩ :=
    ntt_pass2_l3b_short1_b sM k _ _ hk hripM (by rw [hrM, hr1]) (by rw [hmM]; exact hro)
      (by unfold ZmmHi32Mask; rw [hzM 0 (by omega)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (hzM 1 (by omega))) (Zmm32.of_zmm_eq hz2 (hzM 2 (by omega)))
      (Zmm32.of_zmm_eq hz3 (hzM 3 (by omega))) (Zmm32.of_zmm_eq hz4 (hzM 4 (by omega)))
      (by rw [hzM 5 (by omega), hz5]) (Zmm32.of_zmm_eq hz6 (hzM 6 (by omega)))
      hLo5 hHi5 hZB6 hZB7
  obtain ⟨hShort1, hShort2⟩ := fwdShortPair_defs_eq z4 z4b z5 z5b z6 z6b z7 z7b lo0
  refine ⟨s1, ?_, hrip1, hm1.trans hmM, hr1'.trans hrM, fun m hm => (hz1' m hm).trans (hzM m hm), ?_, ?_⟩
  · exact htA.trans htB
  · intro j hj
    rw [h7 j hj]; dsimp only; rw [scalarFwdNtt256_eq_layers]
    congr 3
    exact (hShort1 j hj).trans (by
      have hs := fwdL3_slice32 f p j (by omega)
      simpa only [p, lo0, show 32 * (2 * k + 1) = 64 * k + 32 by omega, z4, z4b, z5, z5b, z6, z6b, z7, z7b] using hs.symm)
  · intro j hj
    rw [h9 j hj]; dsimp only; rw [scalarFwdNtt256_eq_layers]
    congr 3
    exact (hShort2 j hj).trans (by
      have hs := fwdL3_slice32 f p (16 + j) (by omega)
      simpa only [p, lo0, show 32 * (2 * k + 1) = 64 * k + 32 by omega, show 64 * k + 32 + (16 + j) = 64 * k + 48 + j by omega, z4, z4b, z5, z5b, z6, z6b, z7, z7b] using hs.symm)

private theorem ntt_pass2_stores_branch
    (s0 : State) (Pout k : Nat) (f : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseNttPtr + 1785))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 (4 * k))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hz8  : Zmm32 s0 8  (fun j => scalarFwdNtt256 f (64 * k + j)))
    (hz10 : Zmm32 s0 10 (fun j => scalarFwdNtt256 f (64 * k + 16 + j)))
    (hz7  : Zmm32 s0 7  (fun j => scalarFwdNtt256 f (64 * k + 32 + j)))
    (hz9  : Zmm32 s0 9  (fun j => scalarFwdNtt256 f (64 * k + 48 + j)))
    (hDone : ∀ c < 4 * k, MemChunk32 s0.mem Pout c (fun j => scalarFwdNtt256 f (16 * c + j)))
    (hRest : ∀ c < 16, 4 * (k + 1) ≤ c → MemChunk32 s0.mem Pout c (fun j => fwdL1 f (16 * c + j))) :
    ∃ s1, ExecTo 8 s0 s1 (nttPass2StoresBranchTrace Pout k) ∧
      s1.rip = BitVec.ofNat 64 (if k + 1 < 4 then baseNttPtr + 480 else baseNttPtr + 1834) ∧
      OutOnlyMod s0.mem s1.mem Pout ∧
      s1.regs 0 = BitVec.ofNat 64 (4 * (k + 1)) ∧
      s1.regs 1 = BitVec.ofNat 64 (128 * (k + 1)) ∧
      (∀ r, r ≠ 0 → r ≠ 1 → s1.regs r = s0.regs r) ∧
      (∀ m < 7, s1.zmm m = s0.zmm m) ∧
      (∀ c < 4 * (k + 1), MemChunk32 s1.mem Pout c (fun j => scalarFwdNtt256 f (16 * c + j))) ∧
      (∀ c < 16, 4 * (k + 1) ≤ c → MemChunk32 s1.mem Pout c (fun j => fwdL1 f (16 * c + j))) := by
  obtain ⟨t267, ht267, hrip267, hm267, hr267, hk267, hz267⟩ :=
    exec_evex_store64 (addrVal := Pout + 256 * k) (by decide) (by decide) hrip (fetch_windowNttPtr 1785) decodeNttPtr_260
      (eaNat_base_idx_scale1_disp s0 _ 6 1 Pout (128 * k) 0 hrsi hr1 (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (accessible_sub _ hPout_r (by omega) (by omega)) (accessible_sub _ hPout_w (by omega) (by omega))
  obtain ⟨t268, ht268, hrip268, hm268, hr268, hk268, hz268⟩ :=
    exec_evex_store64 (addrVal := Pout + 256 * k + 64) (by decide) (by decide) (rip_norm hrip267) (fetch_windowNttPtr 1792) decodeNttPtr_261
      (eaNat_base_idx_scale1_disp t267 _ 6 1 Pout (128 * k) 64 (by rw [hr267, hrsi]) (by rw [hr267, hr1]) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm267, accessible_writeLE]; exact accessible_sub _ hPout_r (by omega) (by omega)) (by rw [hm267, accessible_writeLE]; exact accessible_sub _ hPout_w (by omega) (by omega))
  obtain ⟨t269, ht269, hrip269, hm269, hr269, hk269, hz269⟩ :=
    exec_evex_store64 (addrVal := Pout + 256 * k + 128) (by decide) (by decide) (rip_norm hrip268) (fetch_windowNttPtr 1800) decodeNttPtr_262
      (eaNat_base_idx_scale1_disp t268 _ 6 1 Pout (128 * k) 128 (by rw [hr268, hr267, hrsi]) (by rw [hr268, hr267, hr1]) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm268, accessible_writeLE, hm267, accessible_writeLE]; exact accessible_sub _ hPout_r (by omega) (by omega)) (by rw [hm268, accessible_writeLE, hm267, accessible_writeLE]; exact accessible_sub _ hPout_w (by omega) (by omega))
  obtain ⟨t270, ht270, hrip270, hm270, hr270, hk270, hz270⟩ :=
    exec_evex_store64 (addrVal := Pout + 256 * k + 192) (by decide) (by decide) (rip_norm hrip269) (fetch_windowNttPtr 1808) decodeNttPtr_263
      (eaNat_base_idx_scale1_disp t269 _ 6 1 Pout (128 * k) 192 (by rw [hr269, hr268, hr267, hrsi]) (by rw [hr269, hr268, hr267, hr1]) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm269, accessible_writeLE, hm268, accessible_writeLE, hm267, accessible_writeLE]; exact accessible_sub _ hPout_r (by omega) (by omega)) (by rw [hm269, accessible_writeLE, hm268, accessible_writeLE, hm267, accessible_writeLE]; exact accessible_sub _ hPout_w (by omega) (by omega))
  obtain ⟨t271, ht271, hrip271, hm271, hk271, hr271_1, hr271_ne, hz271⟩ :=
    exec_sub64_imm (by decide) (by decide) (rip_norm hrip270) (fetch_windowNttPtr 1816) decodeNttPtr_264
  have hr271_1v : t271.regs 1 = BitVec.ofNat 64 (128 * (k + 1)) := by
    rw [hr271_1, hr270, hr269, hr268, hr267, hr1]; exact bv64_sub_neg128 k hk
  obtain ⟨t272, ht272, hrip272, hm272, hk272, hr272_0, hr272_ne, hz272⟩ :=
    exec_add64_imm (by decide) (by decide) (rip_norm hrip271) (fetch_windowNttPtr 1820) decodeNttPtr_265
  have hr272_0v : t272.regs 0 = BitVec.ofNat 64 (4 * (k + 1)) := by
    rw [hr272_0, hr271_ne 0 (by decide), hr270, hr269, hr268, hr267, hr0]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨t274, ht274, hrip274, hm274, hr274, hk274, hz274⟩ :=
    exec_cmp64_jne (target := baseNttPtr + 480) (by decide) (by decide) (by decide)
      (rip_norm hrip272) (fetch_windowNttPtr 1824) decodeNttPtr_266 (fetch_windowNttPtr 1828) decodeNttPtr_267 (by decide)
  have hrip274_eq : t274.rip = BitVec.ofNat 64 (if k + 1 < 4 then baseNttPtr + 480 else baseNttPtr + 1834) := by
    rw [hrip274, hr272_0v]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hm274_eq : t274.mem = (((s0.mem.writeLE (Pout + 64 * (4 * k)) 64 (s0.zmm 8)).writeLE (Pout + 64 * (4 * k + 1)) 64 (s0.zmm 10)).writeLE (Pout + 64 * (4 * k + 2)) 64 (s0.zmm 7)).writeLE (Pout + 64 * (4 * k + 3)) 64 (s0.zmm 9) := by
    rw [hm274, hm272, hm271, hm270, hm269, hm268, hm267, hz269 9, hz268 9, hz267 9, hz268 7, hz267 7, hz267 10]
    simp only [show 64 * (4 * k) = 256 * k by omega, show 64 * (4 * k + 1) = 256 * k + 64 by omega,
               show 64 * (4 * k + 2) = 256 * k + 128 by omega, show 64 * (4 * k + 3) = 256 * k + 192 by omega, Nat.add_assoc]
  refine ⟨t274, ?_, hrip274_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [nttPass2StoresBranchTrace, List.cons_append, List.nil_append, List.append_assoc] using ht267.trans ht268 |>.trans ht269 |>.trans ht270 |>.trans ht271 |>.trans ht272 |>.trans ht274
  · rw [hm274_eq]
    exact (((OutOnlyMod.refl s0.mem Pout).of_write64 (by omega)).of_write64 (by omega)).of_write64 (by omega) |>.of_write64 (by omega)
  · rw [hr274]; exact hr272_0v
  · rw [hr274, hr272_ne 1 (by decide)]; exact hr271_1v
  · intro r h0 h1; rw [hr274, hr272_ne r h0, hr271_ne r h1, hr270, hr269, hr268, hr267]
  · intro m hm; rw [hz274 m, hz272 m, hz271 m, hz270 m, hz269 m, hz268 m, hz267 m]
  · intro c hc; rw [hm274_eq]
    by_cases hlt : c < 4 * k
    · exact memChunk32_of_write_disjoint (by omega) (memChunk32_of_write_disjoint (by omega)
        (memChunk32_of_write_disjoint (by omega) (memChunk32_of_write_disjoint (by omega) (hDone c hlt))))
    · have hcases : c = 4 * k ∨ c = 4 * k + 1 ∨ c = 4 * k + 2 ∨ c = 4 * k + 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact memChunk32_of_write_disjoint (by omega) (memChunk32_of_write_disjoint (by omega)
          (memChunk32_of_write_disjoint (by omega) (by simpa only [show 16 * (4 * k) = 64 * k by omega] using memChunk32_of_write64_zmm hz8)))
      · exact memChunk32_of_write_disjoint (by omega) (memChunk32_of_write_disjoint (by omega)
          (by simpa only [show 16 * (4 * k + 1) = 64 * k + 16 by omega] using memChunk32_of_write64_zmm hz10))
      · exact memChunk32_of_write_disjoint (by omega)
          (by simpa only [show 16 * (4 * k + 2) = 64 * k + 32 by omega] using memChunk32_of_write64_zmm hz7)
      · simpa only [show 16 * (4 * k + 3) = 64 * k + 48 by omega] using memChunk32_of_write64_zmm hz9
  · intro c hc hge; rw [hm274_eq]
    exact memChunk32_of_write_disjoint (by omega) (memChunk32_of_write_disjoint (by omega)
      (memChunk32_of_write_disjoint (by omega) (memChunk32_of_write_disjoint (by omega) (hRest c hc hge))))

private theorem ntt_pass2_iter
    (s0 : State) (Pout k : Nat) (f : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseNttPtr + 480))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 (4 * k))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz2 : Zmm32 s0 2 fwdPermt2dLo)
    (hz3 : Zmm32 s0 3 fwdPermt2dHi)
    (hz4 : Zmm32 s0 4 (fun _ => half23))
    (hz5 : s0.zmm 5 = 0)
    (hz6 : Zmm32 s0 6 (fun _ => posQ32))
    (hDone : ∀ c < 4 * k, MemChunk32 s0.mem Pout c (fun j => scalarFwdNtt256 f (16 * c + j)))
    (hRest : ∀ c < 16, 4 * k ≤ c → MemChunk32 s0.mem Pout c (fun j => fwdL1 f (16 * c + j))) :
    ∃ s1, ExecTo 200 s0 s1 (nttPass2IterTrace Pout k) ∧
      s1.rip = BitVec.ofNat 64 (if k + 1 < 4 then baseNttPtr + 480 else baseNttPtr + 1834) ∧
      OutOnlyMod s0.mem s1.mem Pout ∧
      s1.regs 0 = BitVec.ofNat 64 (4 * (k + 1)) ∧
      s1.regs 1 = BitVec.ofNat 64 (128 * (k + 1)) ∧
      (∀ r, r ≠ 0 → r ≠ 1 → s1.regs r = s0.regs r) ∧
      (∀ m < 7, s1.zmm m = s0.zmm m) ∧
      (∀ c < 4 * (k + 1), MemChunk32 s1.mem Pout c (fun j => scalarFwdNtt256 f (16 * c + j))) ∧
      (∀ c < 16, 4 * (k + 1) ≤ c → MemChunk32 s1.mem Pout c (fun j => fwdL1 f (16 * c + j))) := by
  obtain ⟨s1, ht1, hrip1, hm1, hr1_eq, hz1_lt7, h10, h8, h7, h9⟩ :=
    ntt_pass2_l2_l3a s0 Pout k f hk hrip hr0 hr1 hrsi hPout_hi hPout_r hro hz0 hz1 (fun c hc => hRest (4 * k + c) (by omega) (by omega))
  obtain ⟨s2, ht2, hrip2, hm2, hr2_eq, hz2_keep, h8_out, h10_out⟩ :=
    ntt_pass2_short0 s1 k f hk hrip1 (by rw [hr1_eq, hr1]) (by rw [hm1]; exact hro)
      (by unfold ZmmHi32Mask; rw [hz1_lt7 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (hz1_lt7 1 (by decide))) (Zmm32.of_zmm_eq hz2 (hz1_lt7 2 (by decide)))
      (Zmm32.of_zmm_eq hz3 (hz1_lt7 3 (by decide))) (Zmm32.of_zmm_eq hz4 (hz1_lt7 4 (by decide)))
      (by rw [hz1_lt7 5 (by decide), hz5]) (Zmm32.of_zmm_eq hz6 (hz1_lt7 6 (by decide))) h10 h8
  obtain ⟨s3, ht3, hrip3, hm3, hr3_eq, hz3_keep, h7_out, h9_out⟩ :=
    ntt_pass2_l3b_short1 s2 k f hk hrip2 (by rw [hr2_eq, hr1_eq, hr0]) (by rw [hr2_eq, hr1_eq, hr1])
      (by rw [hm2, hm1]; exact hro)
      (by unfold ZmmHi32Mask; rw [hz2_keep 0 (by omega), hz1_lt7 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (by rw [hz2_keep 1 (by omega), hz1_lt7 1 (by decide)]))
      (Zmm32.of_zmm_eq hz2 (by rw [hz2_keep 2 (by omega), hz1_lt7 2 (by decide)]))
      (Zmm32.of_zmm_eq hz3 (by rw [hz2_keep 3 (by omega), hz1_lt7 3 (by decide)]))
      (Zmm32.of_zmm_eq hz4 (by rw [hz2_keep 4 (by omega), hz1_lt7 4 (by decide)]))
      (by rw [hz2_keep 5 (by omega), hz1_lt7 5 (by decide), hz5])
      (Zmm32.of_zmm_eq hz6 (by rw [hz2_keep 6 (by omega), hz1_lt7 6 (by decide)]))
      (Zmm32.of_zmm_eq h7 (hz2_keep 7 (by omega))) (Zmm32.of_zmm_eq h9 (hz2_keep 9 (by omega)))
  obtain ⟨s4, ht4, hrip4, hm4, hr4_0, hr4_1, hr4_ne, hz4_lt7, hDone4, hRest4⟩ :=
    ntt_pass2_stores_branch s3 Pout k f hk hrip3
      (by rw [hr3_eq, hr2_eq, hr1_eq, hr0]) (by rw [hr3_eq, hr2_eq, hr1_eq, hr1])
      (by rw [hr3_eq, hr2_eq, hr1_eq, hrsi]) hPout_hi (by rw [hm3, hm2, hm1]; exact hPout_r) (by rw [hm3, hm2, hm1]; exact hPout_w)
      (Zmm32.of_zmm_eq h8_out (hz3_keep 8 (by omega))) (Zmm32.of_zmm_eq h10_out (hz3_keep 10 (by omega)))
      h7_out h9_out (by rw [hm3, hm2, hm1]; exact hDone) (fun c hc hge => by rw [hm3, hm2, hm1]; exact hRest c hc (by omega))
  refine ⟨s4, ?_, hrip4, by rw [← hm1, ← hm2, ← hm3]; exact hm4, hr4_0, hr4_1, ?_, ?_, hDone4, hRest4⟩
  · simpa only [nttPass2IterTrace, List.append_assoc] using ht1.trans ht2 |>.trans ht3 |>.trans ht4
  · intro r h0 h1; rw [hr4_ne r h0 h1, hr3_eq, hr2_eq, hr1_eq]
  · intro m hm; rw [hz4_lt7 m hm, hz3_keep m (by omega), hz2_keep m (by omega), hz1_lt7 m hm]

private theorem ntt_pass2_loop
    (s0 : State) (Pout : Nat) (f : Nat → BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 (baseNttPtr + 480))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 0)
    (hr1 : s0.regs 1 = BitVec.ofNat 64 0)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hro : RodataLoaded s0.mem)
    (hPout_ro : Pout + 1024 ≤ roBase ∨ roBase + roLen ≤ Pout)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz2 : Zmm32 s0 2 fwdPermt2dLo)
    (hz3 : Zmm32 s0 3 fwdPermt2dHi)
    (hz4 : Zmm32 s0 4 (fun _ => half23))
    (hz5 : s0.zmm 5 = 0)
    (hz6 : Zmm32 s0 6 (fun _ => posQ32))
    (hArr : MemArray32 s0.mem Pout (fwdL1 f)) :
    ∃ s1, ExecTo 800 s0 s1
      (nttPass2IterTrace Pout 0 ++ nttPass2IterTrace Pout 1 ++
       nttPass2IterTrace Pout 2 ++ nttPass2IterTrace Pout 3) ∧
      s1.rip = BitVec.ofNat 64 (baseNttPtr + 1834) ∧
      OutOnlyMod s0.mem s1.mem Pout ∧
      (∀ r, r ≠ 0 → r ≠ 1 → s1.regs r = s0.regs r) ∧
      MemArray32 s1.mem Pout (scalarFwdNtt256 f) := by
  obtain ⟨s1, ht1, hrip1, hm1, hr1_0, hr1_1, hr1_ne, hz1_lt7, hD1, hR1⟩ :=
    ntt_pass2_iter s0 Pout 0 f (by decide) hrip hr0 hr1 hrsi hPout_hi hPout_r hPout_w hro
      hz0 hz1 hz2 hz3 hz4 hz5 hz6 (fun _ h => by omega) (fun c hc _ => hArr c hc)
  obtain ⟨s2, ht2, hrip2, hm2, hr2_0, hr2_1, hr2_ne, hz2_lt7, hD2, hR2⟩ :=
    ntt_pass2_iter s1 Pout 1 f (by decide) (by simpa using hrip1) hr1_0 hr1_1
      (by rw [hr1_ne 6 (by decide) (by decide), hrsi]) hPout_hi
      (by rw [hm1.1]; exact hPout_r) (by rw [hm1.1]; exact hPout_w) (hm1.rodata hro hPout_ro)
      (by unfold ZmmHi32Mask; rw [hz1_lt7 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (hz1_lt7 1 (by decide))) (Zmm32.of_zmm_eq hz2 (hz1_lt7 2 (by decide)))
      (Zmm32.of_zmm_eq hz3 (hz1_lt7 3 (by decide))) (Zmm32.of_zmm_eq hz4 (hz1_lt7 4 (by decide)))
      (by rw [hz1_lt7 5 (by decide), hz5]) (Zmm32.of_zmm_eq hz6 (hz1_lt7 6 (by decide))) hD1 hR1
  obtain ⟨s3, ht3, hrip3, hm3, hr3_0, hr3_1, hr3_ne, hz3_lt7, hD3, hR3⟩ :=
    ntt_pass2_iter s2 Pout 2 f (by decide) (by simpa using hrip2) hr2_0 hr2_1
      (by rw [hr2_ne 6 (by decide) (by decide), hr1_ne 6 (by decide) (by decide), hrsi]) hPout_hi
      (by rw [hm2.1, hm1.1]; exact hPout_r) (by rw [hm2.1, hm1.1]; exact hPout_w) ((hm1.trans hm2).rodata hro hPout_ro)
      (by unfold ZmmHi32Mask; rw [hz2_lt7 0 (by decide), hz1_lt7 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (by rw [hz2_lt7 1 (by decide), hz1_lt7 1 (by decide)]))
      (Zmm32.of_zmm_eq hz2 (by rw [hz2_lt7 2 (by decide), hz1_lt7 2 (by decide)]))
      (Zmm32.of_zmm_eq hz3 (by rw [hz2_lt7 3 (by decide), hz1_lt7 3 (by decide)]))
      (Zmm32.of_zmm_eq hz4 (by rw [hz2_lt7 4 (by decide), hz1_lt7 4 (by decide)]))
      (by rw [hz2_lt7 5 (by decide), hz1_lt7 5 (by decide), hz5])
      (Zmm32.of_zmm_eq hz6 (by rw [hz2_lt7 6 (by decide), hz1_lt7 6 (by decide)])) hD2 hR2
  obtain ⟨s4, ht4, hrip4, hm4, _, _, hr4_ne, _, hD4, _⟩ :=
    ntt_pass2_iter s3 Pout 3 f (by decide) (by simpa using hrip3) hr3_0 hr3_1
      (by rw [hr3_ne 6 (by decide) (by decide), hr2_ne 6 (by decide) (by decide), hr1_ne 6 (by decide) (by decide), hrsi]) hPout_hi
      (by rw [hm3.1, hm2.1, hm1.1]; exact hPout_r) (by rw [hm3.1, hm2.1, hm1.1]; exact hPout_w) ((hm1.trans hm2 |>.trans hm3).rodata hro hPout_ro)
      (by unfold ZmmHi32Mask; rw [hz3_lt7 0 (by decide), hz2_lt7 0 (by decide), hz1_lt7 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (by rw [hz3_lt7 1 (by decide), hz2_lt7 1 (by decide), hz1_lt7 1 (by decide)]))
      (Zmm32.of_zmm_eq hz2 (by rw [hz3_lt7 2 (by decide), hz2_lt7 2 (by decide), hz1_lt7 2 (by decide)]))
      (Zmm32.of_zmm_eq hz3 (by rw [hz3_lt7 3 (by decide), hz2_lt7 3 (by decide), hz1_lt7 3 (by decide)]))
      (Zmm32.of_zmm_eq hz4 (by rw [hz3_lt7 4 (by decide), hz2_lt7 4 (by decide), hz1_lt7 4 (by decide)]))
      (by rw [hz3_lt7 5 (by decide), hz2_lt7 5 (by decide), hz1_lt7 5 (by decide), hz5])
      (Zmm32.of_zmm_eq hz6 (by rw [hz3_lt7 6 (by decide), hz2_lt7 6 (by decide), hz1_lt7 6 (by decide)])) hD3 hR3
  refine ⟨s4, ?_, by simpa using hrip4, hm1.trans hm2 |>.trans hm3 |>.trans hm4, ?_, fun c hc => hD4 c hc⟩
  · simpa only [List.append_assoc] using ht1.trans ht2 |>.trans ht3 |>.trans ht4
  · intro r h0 h1; rw [hr4_ne r h0 h1, hr3_ne r h0 h1, hr2_ne r h0 h1, hr1_ne r h0 h1]

/-! ## Epilogue: vzeroupper + ret 0 (2 steps) -/

private theorem ntt_epilogue
    (s0 : State) (SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 (baseNttPtr + 1834))
    (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ sF, ExecTo 2 s0 sF (nttEpilogueTrace SP) ∧
      sF.rip = BitVec.ofNat 64 0 ∧ sF.mem = s0.mem ∧
      sF.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ r, r ≠ 4 → sF.regs r = s0.regs r) := by
  obtain ⟨t275, ht275, hrip275, hm275, hr275⟩ :=
    exec_vzeroupper (by decide) (by decide) hrip (fetch_windowNttPtr 1834) decodeNttPtr_268
  have ht276 :=
    exec_ret0 (SP := SP) (by decide) (by decide) (rip_norm hrip275) (fetch_windowNttPtr 1837) decodeNttPtr_269
      (by rw [hr275, hrsp]) hSP_hi (by rw [hm275]; exact hSP_r) (by rw [hm275]; exact hra)
  refine ⟨(t275.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip 0#64, ht275.trans ht276, rfl, hm275, ?_, ?_⟩
  · simp [State.setRip, State.setReg]
  · intro r hr; simp [State.setRip, State.setReg, hr, hr275]

/-! ## Master execution theorem and headline correctness + CT-trace theorems -/

private theorem mldsa_ntt_avx512_exec
    (s0 : State) (Pin Pout SP : Nat) (f : Nat → BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 baseNtt)
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPin_hi : Pin + 1024 ≤ 2 ^ 47)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPin_r : s0.mem.accessible Pin 1024 false = true)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hro : RodataLoaded s0.mem)
    (hdisj : Pin = Pout ∨ Pin + 1024 ≤ Pout ∨ Pout + 1024 ≤ Pin)
    (hPout_ro : Pout + 1024 ≤ roBase ∨ roBase + roLen ≤ Pout)
    (hPout_SP : SP + 8 ≤ Pout ∨ Pout + 1024 ≤ SP)
    (hArr : MemArray32 s0.mem Pin f)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ sF, ExecTo 1021 s0 sF (fwdNttExpectedTrace Pin Pout SP) ∧
      sF.rip = BitVec.ofNat 64 0 ∧
      MemArray32 sF.mem Pout (scalarFwdNtt256 f) ∧
      sF.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ addr, (addr < Pout ∨ Pout + 1024 ≤ addr) → sF.mem.bytes addr = s0.mem.bytes addr) ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), sF.regs r = s0.regs r) := by
  obtain ⟨sT, htT, hripT, hmT, hrT, _, _⟩ := ntt_trampoline s0 hrip
  obtain ⟨sP1, htP1, hripP1, hmP1, hrP1_0, hrP1_ne, _, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7⟩ :=
    ntt_pass1_prologue sT hripT (by rw [hmT]; exact hro)
  obtain ⟨sL1, htL1, hripL1, hmL1, hrL1_ne, hzL1_0, hzL1_1, hArrL1⟩ :=
    ntt_pass1_loop sP1 Pin Pout f hripP1 hrP1_0
      (by rw [hrP1_ne 7 (by decide), hrT, hrdi]) (by rw [hrP1_ne 6 (by decide), hrT, hrsi])
      hPin_hi hPout_hi (by rw [hmP1, hmT]; exact hPin_r) (by rw [hmP1, hmT]; exact hPout_r) (by rw [hmP1, hmT]; exact hPout_w) hdisj
      hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 (by rw [hmP1, hmT]; exact hArr)
  have hmL1_0 : OutOnlyMod s0.mem sL1.mem Pout := by rw [← hmT, ← hmP1]; exact hmL1
  obtain ⟨sP2, htP2, hripP2, hmP2, hrP2_0, hrP2_1, hrP2_ne, hzP2_0, hzP2_1, hzP2_2, hzP2_3, hzP2_4, hzP2_5, hzP2_6⟩ :=
    ntt_pass2_prologue sL1 hripL1 (hmL1_0.rodata hro hPout_ro) hzL1_0 hzL1_1
  obtain ⟨sL2, htL2, hripL2, hmL2, hrL2_ne, hArrL2⟩ :=
    ntt_pass2_loop sP2 Pout f hripP2 hrP2_0 hrP2_1
      (by rw [hrP2_ne 6 (by decide) (by decide), hrL1_ne 6 (by decide), hrP1_ne 6 (by decide), hrT, hrsi])
      hPout_hi (by rw [hmP2, hmL1_0.1]; exact hPout_r) (by rw [hmP2, hmL1_0.1]; exact hPout_w)
      (by rw [hmP2]; exact hmL1_0.rodata hro hPout_ro) hPout_ro
      hzP2_0 hzP2_1 hzP2_2 hzP2_3 hzP2_4 hzP2_5 hzP2_6 (by rw [hmP2]; exact hArrL1)
  have hmL2_0 : OutOnlyMod s0.mem sL2.mem Pout := hmL1_0.trans (by rw [← hmP2]; exact hmL2)
  obtain ⟨sF, htE, hripF, hmF, hrF4, hrF_ne⟩ :=
    ntt_epilogue sL2 SP hripL2
      (by rw [hrL2_ne 4 (by decide) (by decide), hrP2_ne 4 (by decide) (by decide), hrL1_ne 4 (by decide), hrP1_ne 4 (by decide), hrT, hrsp])
      hSP_hi (by rw [hmL2_0.1]; exact hSP_r) (by rw [hmL2_0.readLE_disjoint hPout_SP]; exact hra)
  refine ⟨sF, ?_, hripF, by rw [hmF]; exact hArrL2, hrF4, fun addr haddr => by rw [hmF]; exact hmL2_0.2 addr haddr, ?_⟩
  · have hAll := htT.trans htP1 |>.trans htL1 |>.trans htP2 |>.trans htL2 |>.trans htE
    simpa only [fwdNttExpectedTrace, nttPrologueTrace, List.cons_append, List.nil_append, List.append_assoc] using hAll
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [hrF_ne _ (by decide), hrL2_ne _ (by decide) (by decide), hrP2_ne _ (by decide) (by decide),
          hrL1_ne _ (by decide), hrP1_ne _ (by decide), hrT]

/-- **Headline binary correctness theorem for live-linked `mldsa_ntt_avx512`
    (1,838 bytes across trampoline `0x203ef0` + `ntt_ptr` `0x204f60`, 270 static instructions,
    1,021 dynamic instructions):**
    for any 256-coefficient polynomial `f` at `Pin` (supporting both out-of-place and in-place
    `Pin = Pout`), running `program.run 1022 s0` returns cleanly with `Pout` holding the exact
    8-layer forward ML-DSA NTT `scalarFwdNtt256 f`, restoring `RSP` to `SP + 8`, preserving
    all callee-saved registers and all memory outside `[Pout, Pout + 1024)`. -/
theorem mldsa_ntt_avx512_correct
    (s0 : State) (Pin Pout SP : Nat) (f : Nat → BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 baseNtt)
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPin_hi : Pin + 1024 ≤ 2 ^ 47)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPin_r : s0.mem.accessible Pin 1024 false = true)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hro : RodataLoaded s0.mem)
    (hdisj : Pin = Pout ∨ Pin + 1024 ≤ Pout ∨ Pout + 1024 ≤ Pin)
    (hPout_ro : Pout + 1024 ≤ roBase ∨ roBase + roLen ≤ Pout)
    (hPout_SP : SP + 8 ≤ Pout ∨ Pout + 1024 ≤ SP)
    (hf : ∀ i < 256, BitVec.ofNat 32 (s0.mem.readLE (Pin + 4 * i) 4) = f i)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ sF, program.run 1022 s0 = .ok (.returned sF) ∧
      (∀ i < 256, BitVec.ofNat 32 (sF.mem.readLE (Pout + 4 * i) 4) = scalarFwdNtt256 f i) ∧
      sF.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ addr, (addr < Pout ∨ Pout + 1024 ≤ addr) → sF.mem.bytes addr = s0.mem.bytes addr) ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), sF.regs r = s0.regs r) := by
  obtain ⟨sF, hex, hripF, hArrF, hrF4, hMemF, hcs⟩ :=
    mldsa_ntt_avx512_exec s0 Pin Pout SP f hrip hrdi hrsi hrsp
      hPin_hi hPout_hi hSP_hi hPin_r hPout_r hPout_w hSP_r
      hro hdisj hPout_ro hPout_SP (memArray32_of_coeff_eq hf) hra
  exact ⟨sF, hex.finish_run hripF, coeff_eq_of_memArray32 hArrF, hrF4, hMemF, hcs⟩

/-- **Headline constant-time trace theorem for live-linked `mldsa_ntt_avx512`:**
    coupled directly with live `Janus.Amd64.exec` / `execTrace` and `eaNat`, the full
    1,021-step PC + memory-address observation trace equals `fwdNttExpectedTrace Pin Pout SP`,
    independent of all 256 input polynomial coefficients. -/
theorem mldsa_ntt_avx512_ct_trace
    (s0 : State) (Pin Pout SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 baseNtt)
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPin_hi : Pin + 1024 ≤ 2 ^ 47)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPin_r : s0.mem.accessible Pin 1024 false = true)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hro : RodataLoaded s0.mem)
    (hdisj : Pin = Pout ∨ Pin + 1024 ≤ Pout ∨ Pout + 1024 ≤ Pin)
    (hPout_ro : Pout + 1024 ≤ roBase ∨ roBase + roLen ≤ Pout)
    (hPout_SP : SP + 8 ≤ Pout ∨ Pout + 1024 ≤ SP)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ sF, execTrace 1021 s0 = some (sF, fwdNttExpectedTrace Pin Pout SP) := by
  let f : Nat → BitVec 32 := fun i => BitVec.ofNat 32 (s0.mem.readLE (Pin + 4 * i) 4)
  obtain ⟨sF, hex, _⟩ :=
    mldsa_ntt_avx512_exec s0 Pin Pout SP f hrip hrdi hrsi hrsp
      hPin_hi hPout_hi hSP_hi hPin_r hPout_r hPout_w hSP_r
      hro hdisj hPout_ro hPout_SP (memArray32_of_coeff_eq (fun _ _ => rfl)) hra
  exact ⟨sF, hex.finish_trace⟩

end MldsaAvx512X86
