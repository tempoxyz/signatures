/-
Coefficient definitions adapted from VCVio, LatticeCrypto/MLDSA/Concrete/Rounding.lean.
Copyright (c) 2026 Quang Dao. Released under Apache 2.0 license.
-/
module

@[expose] public section
namespace MlDsaSpec

/-- Algorithm 36 on the canonical representative of a coefficient. Keeping
this part independent of ZMod lets the AVX-512 and VCVio projects share it.
See `useHintNat_eq_useHintCoeff` in Spec.Rounding for the definitional bridge. -/
def decomposeNat (x gamma2 : Nat) : Nat × Int :=
  let alpha := 2 * gamma2
  let t := x % alpha
  if _h : t ≤ alpha / 2 then
    let r1 := x / alpha
    let r0 : Int := t
    if alpha * r1 = 8380417 - 1 then (0, r0 - 1) else (r1, r0)
  else
    let r1 := x / alpha + 1
    let r0 : Int := (t : Int) - alpha
    if alpha * r1 = 8380417 - 1 then (0, r0 - 1) else (r1, r0)

/-- Algorithm 40 with the same parameter order as MLDSA.Concrete.useHintCoeff. -/
def useHintNat (h : Bool) (x gamma2 : Nat) : Nat :=
  let m := (8380417 - 1) / (2 * gamma2)
  let (r1, r0) := decomposeNat x gamma2
  if h then
    if r0 > 0 then (r1 + 1) % m else (r1 + m - 1) % m
  else r1

end MlDsaSpec
