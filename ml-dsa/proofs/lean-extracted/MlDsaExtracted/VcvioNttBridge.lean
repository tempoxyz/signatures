module
public import LatticeCrypto.MLDSA.Arithmetic
public import LatticeCrypto.MLDSA.Concrete.NTT
import all LatticeCrypto.MLDSA.Concrete.NTT
import all LatticeCrypto.Ring.NTTCert
import all LatticeCrypto.Ring.NTTLoop
import all LatticeCrypto.Ring.NTTSplitCert

/-!
# VCVio NTT Bridge

Module bridge exposing the 8-stage Cooley-Tukey (`vcvioForwardStage`) and Gentleman-Sande
(`vcvioInverseStage`) characterizations of `MLDSA.Concrete.ntt` and `MLDSA.Concrete.invNTT`
without editing VCVio.
-/

public section

namespace MlDsaExtracted.VcvioNttBridge

open MLDSA MLDSA.Concrete LatticeCrypto.NTTCert

/-- The `k`-th ML-DSA NTT twiddle factor `ζ^(brv(k))` in `ZMod 8380417`. -/
def vcvioZeta (k : Nat) : Coeff :=
  MLDSA.zeta ^ bitRev8 k

private theorem vcvioZeta_eq_getZ (k : Nat) (hk : k < 256) :
    getZ zetaTable k = vcvioZeta k := by
  simp [getZ, zetaTable, vcvioZeta, hk]

/-- Forward Cooley-Tukey stage `s ∈ Fin 8` on a 256-coefficient vector in `ZMod 8380417`. -/
def vcvioForwardStage (s : Fin 8) (a : Fin 256 → Coeff) : Fin 256 → Coeff :=
  (nttStage s).forward a

/-- Inverse Gentleman-Sande stage `s ∈ Fin 8` on a 256-coefficient vector in `ZMod 8380417`. -/
def vcvioInverseStage (s : Fin 8) (a : Fin 256 → Coeff) : Fin 256 → Coeff :=
  (nttStage s).inverse a

theorem stage_idx_lt_256 (s : Fin 8) (g : Nat) (hg : g < 2 ^ s.val)
    (r : Nat) (hr : r < 2 ^ (7 - s.val)) :
    let len := 2 ^ (7 - s.val)
    g * (2 * len) + r < 256 ∧ g * (2 * len) + len + r < 256 := by
  intro len
  have hsh := ctLayer_shape 8 s
  change 2 ^ s.val * (2 * len) = 256 at hsh
  have hle : (g + 1) * (2 * len) ≤ 2 ^ s.val * (2 * len) := Nat.mul_le_mul_right _ hg
  rw [Nat.add_mul, one_mul] at hle
  constructor <;> omega

/-- Coordinate `g * (2 * len) + r` of `vcvioForwardStage s a` is `u + z * v`. -/
theorem vcvioForwardStage_left (s : Fin 8) (a : Fin 256 → Coeff)
    (g : Nat) (hg : g < 2 ^ s.val) (r : Nat) (hr : r < 2 ^ (7 - s.val)) :
    let len := 2 ^ (7 - s.val)
    have h1 : g * (2 * len) + r < 256 := (stage_idx_lt_256 s g hg r hr).1
    have h2 : g * (2 * len) + len + r < 256 := (stage_idx_lt_256 s g hg r hr).2
    vcvioForwardStage s a ⟨g * (2 * len) + r, h1⟩ =
      a ⟨g * (2 * len) + r, h1⟩ + vcvioZeta (2 ^ s.val + g) * a ⟨g * (2 * len) + len + r, h2⟩ := by
  intro len h1 h2
  have htw_lt : 2 ^ s.val + g < 256 := (layer_twiddle_index_bounds s ⟨g, hg⟩).1
  have hsh : 2 ^ s.val * (2 * 2 ^ (7 - s.val)) = 256 := ctLayer_shape 8 s
  have h := coeffAt_forwardStage_ctLayout_left (R := Coeff) hsh
    (fun grp => getZ zetaTable (2 ^ s.val + grp.val)) a ⟨g, hg⟩ (r := r) hr
  dsimp only [len] at h1 h2 ⊢
  simp only [coeffAt, h1, h2, ↓reduceDIte] at h
  rw [vcvioZeta_eq_getZ _ htw_lt] at h
  exact h

/-- Coordinate `g * (2 * len) + len + r` of `vcvioForwardStage s a` is `u - z * v`. -/
theorem vcvioForwardStage_right (s : Fin 8) (a : Fin 256 → Coeff)
    (g : Nat) (hg : g < 2 ^ s.val) (r : Nat) (hr : r < 2 ^ (7 - s.val)) :
    let len := 2 ^ (7 - s.val)
    have h1 : g * (2 * len) + r < 256 := (stage_idx_lt_256 s g hg r hr).1
    have h2 : g * (2 * len) + len + r < 256 := (stage_idx_lt_256 s g hg r hr).2
    vcvioForwardStage s a ⟨g * (2 * len) + len + r, h2⟩ =
      a ⟨g * (2 * len) + r, h1⟩ - vcvioZeta (2 ^ s.val + g) * a ⟨g * (2 * len) + len + r, h2⟩ := by
  intro len h1 h2
  have htw_lt : 2 ^ s.val + g < 256 := (layer_twiddle_index_bounds s ⟨g, hg⟩).1
  have hsh : 2 ^ s.val * (2 * 2 ^ (7 - s.val)) = 256 := ctLayer_shape 8 s
  have h := coeffAt_forwardStage_ctLayout_right (R := Coeff) hsh
    (fun grp => getZ zetaTable (2 ^ s.val + grp.val)) a ⟨g, hg⟩ (r := r) hr
  dsimp only [len] at h1 h2 ⊢
  simp only [coeffAt, h1, h2, ↓reduceDIte] at h
  rw [vcvioZeta_eq_getZ _ htw_lt] at h
  exact h

/-- Coordinate `g * (2 * len) + r` of `vcvioInverseStage s a` is `u + v`. -/
theorem vcvioInverseStage_left (s : Fin 8) (a : Fin 256 → Coeff)
    (g : Nat) (hg : g < 2 ^ s.val) (r : Nat) (hr : r < 2 ^ (7 - s.val)) :
    let len := 2 ^ (7 - s.val)
    have h1 : g * (2 * len) + r < 256 := (stage_idx_lt_256 s g hg r hr).1
    have h2 : g * (2 * len) + len + r < 256 := (stage_idx_lt_256 s g hg r hr).2
    vcvioInverseStage s a ⟨g * (2 * len) + r, h1⟩ =
      a ⟨g * (2 * len) + r, h1⟩ + a ⟨g * (2 * len) + len + r, h2⟩ := by
  intro len h1 h2
  have hsh : 2 ^ s.val * (2 * 2 ^ (7 - s.val)) = 256 := ctLayer_shape 8 s
  have h := coeffAt_inverseStage_ctLayout_left (R := Coeff) hsh
    (fun grp => -getZ zetaTable (2 ^ (s.val + 1) - 1 - grp.val)) a ⟨g, hg⟩ (r := r) hr
  dsimp only [len] at h1 h2 ⊢
  simp only [coeffAt, h1, h2, ↓reduceDIte] at h
  exact h

/-- Coordinate `g * (2 * len) + len + r` of `vcvioInverseStage s a` is `(-z) * (u - v) = z * (v - u)`. -/
theorem vcvioInverseStage_right (s : Fin 8) (a : Fin 256 → Coeff)
    (g : Nat) (hg : g < 2 ^ s.val) (r : Nat) (hr : r < 2 ^ (7 - s.val)) :
    let len := 2 ^ (7 - s.val)
    have h1 : g * (2 * len) + r < 256 := (stage_idx_lt_256 s g hg r hr).1
    have h2 : g * (2 * len) + len + r < 256 := (stage_idx_lt_256 s g hg r hr).2
    vcvioInverseStage s a ⟨g * (2 * len) + len + r, h2⟩ =
      vcvioZeta (2 ^ (s.val + 1) - 1 - g) * (a ⟨g * (2 * len) + len + r, h2⟩ - a ⟨g * (2 * len) + r, h1⟩) := by
  intro len h1 h2
  have htw_lt : 2 ^ (s.val + 1) - 1 - g < 256 := (layer_twiddle_index_bounds s ⟨g, hg⟩).2
  have hsh : 2 ^ s.val * (2 * 2 ^ (7 - s.val)) = 256 := ctLayer_shape 8 s
  have h := coeffAt_inverseStage_ctLayout_right (R := Coeff) hsh
    (fun grp => -getZ zetaTable (2 ^ (s.val + 1) - 1 - grp.val)) a ⟨g, hg⟩ (r := r) hr
  dsimp only [len] at h1 h2 ⊢
  simp only [coeffAt, h1, h2, ↓reduceDIte] at h
  change vcvioInverseStage s a ⟨g * (2 * 2 ^ (7 - s.val)) + 2 ^ (7 - s.val) + r, h2⟩ =
    -getZ zetaTable (2 ^ (s.val + 1) - 1 - g) *
      (a ⟨g * (2 * 2 ^ (7 - s.val)) + r, h1⟩ - a ⟨g * (2 * 2 ^ (7 - s.val)) + 2 ^ (7 - s.val) + r, h2⟩) at h
  rw [h, vcvioZeta_eq_getZ _ htw_lt]
  ring

/-- `MLDSA.Concrete.ntt f` equals the composition of the 8 forward stages. -/
theorem vcvioNtt_eq_stages (f : Rq) (i : Fin 256) :
    (MLDSA.Concrete.ntt f).coeffs.get i =
      vcvioForwardStage 7 (vcvioForwardStage 6 (vcvioForwardStage 5 (vcvioForwardStage 4
        (vcvioForwardStage 3 (vcvioForwardStage 2 (vcvioForwardStage 1 (vcvioForwardStage 0
          (fun j => f.get j)))))))) i := by
  rw [ntt_eq]
  have h := LatticeCrypto.PolyBackend.coeff_build_apply (backend := polyBackend)
    (nttCoeffs (polyBackend.coeff f)) (i : Fin polyBackend.degree)
  exact h

/-- `MLDSA.Concrete.invNTT fHat` equals `nInv` times the composition of the 8 inverse stages. -/
theorem vcvioInvNtt_eq_stages (fHat : Tq) (i : Fin 256) :
    (MLDSA.Concrete.invNTT fHat).get i =
      nInv * vcvioInverseStage 0 (vcvioInverseStage 1 (vcvioInverseStage 2 (vcvioInverseStage 3
        (vcvioInverseStage 4 (vcvioInverseStage 5 (vcvioInverseStage 6 (vcvioInverseStage 7
          (fun j => fHat.coeffs.get j)))))))) i := by
  rw [invNTT_eq]
  have h := LatticeCrypto.PolyBackend.coeff_build_apply (backend := polyBackend)
    (invNTTCoeffs (polyBackend.coeff fHat.coeffs)) (i : Fin polyBackend.degree)
  exact h

end MlDsaExtracted.VcvioNttBridge
