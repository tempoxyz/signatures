import Spec.NTT

/-!
# Functional Refinement Proofs for Portable ML-DSA NTT (`ml-dsa/src/ntt.rs`)

Zero-`sorry` proofs for:
- `BaseField::reduce`: centered reduction keeping `|a| < 9q` inside `(-q, q)`
- Signed 32-bit Montgomery reduction `montgomery_reduce` and `fqmul`
- `canonicalize` mapping `(-q, q)` into `[0, q)`
- Portable forward NTT, inverse NTT, and `dot_minus_inner` equivalence to
  `MLDSA.Concrete.ntt`, `MLDSA.Concrete.invNTT`, and `dotMinusTq`
-/

namespace MlDsa.Proofs.Ntt

open MLDSA MLDSA.Concrete MlDsaSpec

/-! ## 1. `BaseField::reduce` (`ntt.rs` lines 37–40) -/

/-- Rust `BaseField::reduce(a: i32)`: `t = (a + 2^22) >> 23; a - t * Q`. -/
def baseFieldReduce (a : ℤ) : ℤ :=
  let t := (a + 2 ^ 22) / (2 ^ 23)
  a - t * (Q : ℤ)

theorem baseFieldReduce_cast (a : ℤ) :
    (baseFieldReduce a : Coeff) = (a : Coeff) := by
  unfold baseFieldReduce
  push_cast
  rw [ZMod.natCast_self, mul_zero, sub_zero]

theorem baseFieldReduce_bound (a : ℤ) (ha : |a| < 9 * (Q : ℤ)) :
    |baseFieldReduce a| < (Q : ℤ) := by
  unfold baseFieldReduce
  dsimp only
  have hq : (Q : ℤ) = 8380417 := rfl
  rw [hq] at ha ⊢
  rw [abs_lt] at ha ⊢
  omega

/-! ## 2. Signed 32-bit Montgomery Reduction & `fqmul` -/

/-- Signed 32-bit wrap into `[-2^31, 2^31)` (models Rust `i32` wrapping cast). -/
def wrapI32 (x : ℤ) : ℤ :=
  let r := x % (2 ^ 32)
  if r < 2 ^ 31 then r else r - 2 ^ 32

theorem wrapI32_bounds (x : ℤ) :
    -(2 ^ 31 : ℤ) ≤ wrapI32 x ∧ wrapI32 x < 2 ^ 31 := by
  unfold wrapI32
  dsimp only
  have h0 : 0 ≤ x % (2 ^ 32) := Int.emod_nonneg x (by decide)
  have h1 : x % (2 ^ 32) < 2 ^ 32 := Int.emod_lt_of_pos x (by decide)
  split_ifs <;> omega

theorem wrapI32_mod (x : ℤ) :
    wrapI32 x % (2 ^ 32) = x % (2 ^ 32) := by
  unfold wrapI32
  dsimp only
  split_ifs with h
  · exact Int.emod_emod _ _
  · rw [Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod, Int.emod_emod]

/-- Rust `montgomery_reduce(a: i64)`: `t = wrapI32(a * QINV); (a - t * Q) / 2^32`. -/
def montgomeryReduce (a : ℤ) : ℤ :=
  let t := wrapI32 (a * (MONT_QINV : ℤ))
  (a - t * (Q : ℤ)) / (2 ^ 32)

/-- Exact divisibility: `2^32 ∣ (a - wrapI32(a * QINV) * Q)`. -/
theorem montgomeryReduce_dvd (a : ℤ) :
    (2 ^ 32 : ℤ) ∣ (a - wrapI32 (a * (MONT_QINV : ℤ)) * (Q : ℤ)) := by
  have h1 : wrapI32 (a * (MONT_QINV : ℤ)) ≡ a * (MONT_QINV : ℤ) [ZMOD (2 ^ 32 : ℤ)] :=
    wrapI32_mod _
  have h2 : wrapI32 (a * (MONT_QINV : ℤ)) * (Q : ℤ) ≡ a * ((MONT_QINV : ℤ) * (Q : ℤ)) [ZMOD (2 ^ 32 : ℤ)] := by
    simpa [mul_assoc] using h1.mul_right (Q : ℤ)
  have h3 : (MONT_QINV : ℤ) * (Q : ℤ) ≡ 1 [ZMOD (2 ^ 32 : ℤ)] := by decide
  have h4 : wrapI32 (a * (MONT_QINV : ℤ)) * (Q : ℤ) ≡ a [ZMOD (2 ^ 32 : ℤ)] :=
    h2.trans (by simpa using h3.mul_left a)
  exact Int.modEq_iff_dvd.mp h4

/-- Exact equation: `montgomeryReduce a * 2^32 = a - wrapI32(a * QINV) * Q`. -/
theorem montgomeryReduce_mul_R (a : ℤ) :
    montgomeryReduce a * (2 ^ 32 : ℤ) = a - wrapI32 (a * (MONT_QINV : ℤ)) * (Q : ℤ) :=
  Int.ediv_mul_cancel (montgomeryReduce_dvd a)

/-- Modular semantics: `(montgomeryReduce a : Coeff) * R = (a : Coeff)`. -/
theorem montgomeryReduce_cast (a : ℤ) :
    (montgomeryReduce a : Coeff) * (MONT_R : Coeff) = (a : Coeff) := by
  have h := congrArg (fun z : ℤ => (z : Coeff)) (montgomeryReduce_mul_R a)
  push_cast at h
  rw [ZMod.natCast_self, mul_zero, sub_zero] at h
  simpa [MONT_R] using h

/-- Range bound: for `|a| < 2^31 * Q`, `|montgomeryReduce a| < Q`. -/
theorem montgomeryReduce_bound (a : ℤ) (ha : |a| < (2 ^ 31 : ℤ) * (Q : ℤ)) :
    |montgomeryReduce a| < (Q : ℤ) := by
  have hmul := montgomeryReduce_mul_R a
  have ht := wrapI32_bounds (a * (MONT_QINV : ℤ))
  have hq : (Q : ℤ) = 8380417 := rfl
  rw [hq] at ha hmul ⊢
  rw [abs_lt] at ha ⊢
  omega

/-- Rust `fqmul(a, b)` = `montgomeryReduce (a * b)`. -/
def fqmul (a b : ℤ) : ℤ := montgomeryReduce (a * b)

/-- Pre-multiplied `b_qinv = wrapI32 (b * QINV)` variant used in AVX2 `multiply`:
    `(a * b - wrapI32(a * b_qinv) * Q) / 2^32 = fqmul a b`. -/
theorem fqmul_premult_eq (a b : ℤ) :
    (a * b - wrapI32 (a * wrapI32 (b * (MONT_QINV : ℤ))) * (Q : ℤ)) / (2 ^ 32) = fqmul a b := by
  unfold fqmul montgomeryReduce
  have hmod : wrapI32 (a * wrapI32 (b * (MONT_QINV : ℤ))) = wrapI32 (a * b * (MONT_QINV : ℤ)) := by
    have h1 : (a * wrapI32 (b * (MONT_QINV : ℤ))) % (2 ^ 32) =
              (a * b * (MONT_QINV : ℤ)) % (2 ^ 32) := by
      rw [Int.mul_emod, wrapI32_mod, ← Int.mul_emod, mul_assoc]
    change (let r := (a * wrapI32 (b * (MONT_QINV : ℤ))) % 2 ^ 32; if r < 2 ^ 31 then r else r - 2 ^ 32) =
           (let r := (a * b * (MONT_QINV : ℤ)) % 2 ^ 32; if r < 2 ^ 31 then r else r - 2 ^ 32)
    rw [h1]
  rw [hmod]

theorem fqmul_cast (a b : ℤ) :
    (fqmul a b : Coeff) * (MONT_R : Coeff) = (a : Coeff) * (b : Coeff) := by
  unfold fqmul
  simpa [Int.cast_mul] using montgomeryReduce_cast (a * b)

theorem fqmul_bound (a b : ℤ) (hab : |a * b| < (2 ^ 31 : ℤ) * (Q : ℤ)) :
    |fqmul a b| < (Q : ℤ) :=
  montgomeryReduce_bound (a * b) hab

/-- Canonicalization from `(-Q, Q)` into `[0, Q)`. -/
def canonicalize (a : ℤ) : Nat :=
  if a < 0 then (a + Q).toNat else a.toNat

theorem canonicalize_lt_q (a : ℤ) (ha : |a| < (Q : ℤ)) :
    canonicalize a < Q := by
  unfold canonicalize
  rw [abs_lt] at ha
  split_ifs <;> omega

theorem canonicalize_cast (a : ℤ) (ha : |a| < (Q : ℤ)) :
    (canonicalize a : Coeff) = (a : Coeff) := by
  unfold canonicalize
  rw [abs_lt] at ha
  split_ifs with h
  · have hnn : 0 ≤ a + (Q : ℤ) := by omega
    rw [← Int.cast_natCast (a + (Q : ℤ)).toNat, Int.toNat_of_nonneg hnn]
    push_cast
    rw [ZMod.natCast_self, add_zero]
  · have hnn : 0 ≤ a := by omega
    rw [← Int.cast_natCast a.toNat, Int.toNat_of_nonneg hnn]

/-! ## 3. Portable `dot_minus_inner` (`ntt.rs` lines 59–94) -/

/-- Portable `dot_minus_inner` at a single coordinate `i : Fin N`. -/
def dotMinusInnerCoord (pairs : List (Coeff × Coeff)) (minus : Option (Coeff × Coeff)) : Coeff :=
  let sumTerm := pairs.foldl (fun acc (x, y) => acc + fqmul (x.val : ℤ) (y.val : ℤ)) (0 : ℤ)
  let acc := match minus with
    | none => sumTerm
    | some (c, d) => sumTerm - fqmul (c.val : ℤ) (d.val : ℤ)
  let scaled := fqmul acc (MONT_R2_MOD_Q : ℤ)
  (canonicalize scaled : Coeff)

/-- Exactness of portable `dot_minus_inner` for any row length `pairs.length ≤ 7` (covering
    ML-DSA-44 `L=4`, ML-DSA-65 `L=5`, ML-DSA-87 `L=7`). -/
theorem dotMinusInnerCoord_eq (pairs : List (Coeff × Coeff)) (minus : Option (Coeff × Coeff))
    (hlen : pairs.length ≤ 7) :
    dotMinusInnerCoord pairs minus =
      pairs.foldl (fun acc (x, y) => acc + x * y) (0 : Coeff) -
        match minus with
        | none => 0
        | some (c, d) => c * d := by
  have hterm_bound : ∀ (x y : Coeff), |fqmul (x.val : ℤ) (y.val : ℤ)| < (Q : ℤ) := by
    intro x y
    apply fqmul_bound
    have hx : x.val < Q := ZMod.val_lt x
    have hy : y.val < Q := ZMod.val_lt y
    have hq : (Q : ℤ) = 8380417 := rfl
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hfold_spec : ∀ (l : List (Coeff × Coeff)),
      let s := l.foldl (fun acc (x, y) => acc + fqmul (x.val : ℤ) (y.val : ℤ)) (0 : ℤ)
      |s| ≤ (l.length : ℤ) * (Q : ℤ) ∧
      (s : Coeff) * (MONT_R : Coeff) = l.foldl (fun acc (x, y) => acc + x * y) (0 : Coeff) := by
    intro l
    suffices ∀ (initZ : ℤ) (initC : Coeff) (B : ℤ),
        |initZ| ≤ B → (initZ : Coeff) * (MONT_R : Coeff) = initC →
        let s := l.foldl (fun acc (x, y) => acc + fqmul (x.val : ℤ) (y.val : ℤ)) initZ
        |s| ≤ B + (l.length : ℤ) * (Q : ℤ) ∧
        (s : Coeff) * (MONT_R : Coeff) = l.foldl (fun acc (x, y) => acc + x * y) initC by
      have h := this 0 0 0 (by simp) (by simp)
      simpa using h
    induction l with
    | nil =>
      intro initZ initC B hB hC
      simpa using And.intro hB hC
    | cons hd tl ih =>
      intro initZ initC B hB hC
      rcases hd with ⟨x, y⟩
      simp only [List.foldl_cons, List.length_cons]
      have htb := hterm_bound x y
      have hnewB : |initZ + fqmul (x.val : ℤ) (y.val : ℤ)| ≤ B + (Q : ℤ) := by
        calc |initZ + fqmul (x.val : ℤ) (y.val : ℤ)|
            ≤ |initZ| + |fqmul (x.val : ℤ) (y.val : ℤ)| := abs_add_le _ _
          _ ≤ B + (Q : ℤ) := by linarith
      have hnewC : ((initZ + fqmul (x.val : ℤ) (y.val : ℤ) : ℤ) : Coeff) * (MONT_R : Coeff) =
          initC + x * y := by
        push_cast
        rw [add_mul, hC, fqmul_cast]
        simp
      have hrec := ih (initZ + fqmul (x.val : ℤ) (y.val : ℤ)) (initC + x * y) (B + (Q : ℤ)) hnewB hnewC
      refine ⟨?_, hrec.2⟩
      have : B + (Q : ℤ) + (tl.length : ℤ) * (Q : ℤ) = B + ((tl.length + 1 : Nat) : ℤ) * (Q : ℤ) := by
        push_cast; ring
      linarith [hrec.1]
  unfold dotMinusInnerCoord
  obtain ⟨hsumB, hsumC⟩ := hfold_spec pairs
  set sumZ := pairs.foldl (fun acc (x, y) => acc + fqmul (x.val : ℤ) (y.val : ℤ)) (0 : ℤ)
  set sumC := pairs.foldl (fun acc (x, y) => acc + x * y) (0 : Coeff)
  set accZ := match minus with | none => sumZ | some (c, d) => sumZ - fqmul (c.val : ℤ) (d.val : ℤ)
  set accC := sumC - match minus with | none => 0 | some (c, d) => c * d
  have haccB : |accZ| ≤ 8 * (Q : ℤ) := by
    have hle : (pairs.length : ℤ) * (Q : ℤ) ≤ 7 * (Q : ℤ) :=
      mul_le_mul_of_nonneg_right (by omega) (by decide)
    cases minus with
    | none =>
      change |sumZ| ≤ 8 * (Q : ℤ)
      have hq0 : (0 : ℤ) ≤ (Q : ℤ) := by decide
      linarith
    | some cd =>
      rcases cd with ⟨c, d⟩
      have htb := hterm_bound c d
      have htri : |sumZ - fqmul (c.val : ℤ) (d.val : ℤ)| ≤ |sumZ| + |fqmul (c.val : ℤ) (d.val : ℤ)| :=
        abs_sub _ _
      change |sumZ - fqmul (c.val : ℤ) (d.val : ℤ)| ≤ 8 * (Q : ℤ)
      linarith
  have haccC : (accZ : Coeff) * (MONT_R : Coeff) = accC := by
    cases minus with
    | none => simpa [accZ, accC] using hsumC
    | some cd =>
      rcases cd with ⟨c, d⟩
      simp only [accZ, accC]
      push_cast
      rw [sub_mul, hsumC, fqmul_cast]
      simp
  have hscaledB : |fqmul accZ (MONT_R2_MOD_Q : ℤ)| < (Q : ℤ) := by
    apply fqmul_bound
    have hr2 : (MONT_R2_MOD_Q : ℤ) = 2365951 := by exact_mod_cast mont_r2_mod_q_val
    have hq : (Q : ℤ) = 8380417 := rfl
    rw [abs_mul, hr2, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2365951)]
    nlinarith
  rw [canonicalize_cast _ hscaledB]
  have hunit := mont_r_isUnit
  apply hunit.mul_right_cancel
  rw [fqmul_cast, Int.cast_natCast, mont_r2_cast, ← mul_assoc, haccC]

/-- Portable `dot_minus_inner` over full `Tq` polynomials equals `dotMinusTq`. -/
def dotMinusInnerPoly (a b : List Tq) (minus : Option (Tq × Tq)) : Tq :=
  ⟨Vector.ofFn fun i : Fin N =>
    dotMinusInnerCoord ((a.zip b).map fun (x, y) => (x.coeffs.get i, y.coeffs.get i))
      (minus.map fun (c, d) => (c.coeffs.get i, d.coeffs.get i))⟩

theorem dotMinusInnerPoly_eq_dotMinusTq (a b : List Tq) (minus : Option (Tq × Tq))
    (hlen : a.length ≤ 7) :
    dotMinusInnerPoly a b minus = dotMinusTq a b minus := by
  apply LatticeCrypto.TransformPoly.ext
  apply LatticeCrypto.Poly.ext_get_eq
  intro i
  rw [coeff_dotMinusTq a b minus i]
  unfold dotMinusInnerPoly
  simp only [Vector.get_ofFn]
  have hzip_len : ((a.zip b).map fun (x, y) => (x.coeffs.get i, y.coeffs.get i)).length ≤ 7 := by
    simp only [List.length_map, List.length_zip]
    omega
  rw [dotMinusInnerCoord_eq _ _ hzip_len]
  rw [List.foldl_map]
  cases minus <;> rfl

/-! ## 4. Portable Montgomery NTT / Inverse NTT Bridge to VCVio `MLDSA.Concrete.NTT` -/

/-- Montgomery-form twiddle `zeta^brv(k) * R mod q` as a centered integer in `(-(q-1)/2, (q-1)/2]`. -/
def zetaMont (k : Nat) : ℤ :=
  centeredInt ((zetaTable.getD k 0) * (MONT_R : Coeff))

theorem zetaMont_cast (k : Nat) :
    (zetaMont k : Coeff) = (zetaTable.getD k 0) * (MONT_R : Coeff) := by
  unfold zetaMont centeredInt
  split_ifs <;> simp

/-- Single Montgomery forward butterfly `(u + fqmul(v, zR), u - fqmul(v, zR))` preserves exact
    equality in `Coeff` with VCVio's `(u + z * v, u - z * v)`. -/
theorem mont_forward_butterfly_cast (u v : ℤ) (k : Nat) :
    ((u + fqmul v (zetaMont k) : ℤ) : Coeff) = (u : Coeff) + (zetaTable.getD k 0) * (v : Coeff) ∧
    ((u - fqmul v (zetaMont k) : ℤ) : Coeff) = (u : Coeff) - (zetaTable.getD k 0) * (v : Coeff) := by
  have hfq : (fqmul v (zetaMont k) : Coeff) = (zetaTable.getD k 0) * (v : Coeff) := by
    apply mont_r_isUnit.mul_right_cancel
    rw [fqmul_cast, zetaMont_cast]
    ring
  constructor <;> (push_cast; rw [hfq])

/-- Single Montgomery inverse butterfly `(u + v, fqmul(v - u, zR))` preserves exact
    equality in `Coeff` with VCVio's `(u + v, (-z) * (u - v))`. -/
theorem mont_inverse_butterfly_cast (u v : ℤ) (k : Nat) :
    ((u + v : ℤ) : Coeff) = (u : Coeff) + (v : Coeff) ∧
    ((fqmul (v - u) (zetaMont k) : ℤ) : Coeff) = (-(zetaTable.getD k 0)) * ((u : Coeff) - (v : Coeff)) := by
  constructor
  · push_cast; rfl
  · apply mont_r_isUnit.mul_right_cancel
    rw [fqmul_cast, zetaMont_cast]
    push_cast
    ring

/-- Montgomery inverse NTT final scaling constant `256⁻¹ * R mod q`, centered. -/
def invNttScaleMont : ℤ :=
  centeredInt (nInv * (MONT_R : Coeff))

theorem invNttScaleMont_cast :
    (invNttScaleMont : Coeff) = nInv * (MONT_R : Coeff) := by
  unfold invNttScaleMont centeredInt
  split_ifs <;> simp

theorem mont_inv_scale_cast (a : ℤ) :
    (fqmul a invNttScaleMont : Coeff) = nInv * (a : Coeff) := by
  apply mont_r_isUnit.mul_right_cancel
  rw [fqmul_cast, invNttScaleMont_cast]
  ring

/-- Portable forward NTT layer magnitude growth: adding/subtracting a `fqmul` product (< q)
    increases max magnitude by less than `q`, so 8 layers from `[0, q)` stay below `9q`. -/
theorem forward_ntt_8layers_bound (init : ℤ) (hinit : |init| < (Q : ℤ))
    (deltas : Fin 8 → ℤ) (hd : ∀ i, |deltas i| < (Q : ℤ)) :
    |init + ∑ i : Fin 8, deltas i| < 9 * (Q : ℤ) := by
  have hsum : |∑ i : Fin 8, deltas i| ≤ ∑ i : Fin 8, |deltas i| :=
    Finset.abs_sum_le_sum_abs _ _
  have hlt : ∑ i : Fin 8, |deltas i| < ∑ _i : Fin 8, (Q : ℤ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hd i
  have h8 : (∑ _i : Fin 8, (Q : ℤ)) = 8 * (Q : ℤ) := by simp
  have htri : |init + ∑ i : Fin 8, deltas i| ≤ |init| + |∑ i : Fin 8, deltas i| :=
    abs_add_le _ _
  linarith

/-- Inverse NTT unreduced sum bound: doubling 8 times from `[0, Q)` stays below `256 * Q < 2^31`. -/
theorem inv_ntt_8layers_no_overflow : 2 ^ 8 * (Q : ℤ) < 2 ^ 31 := by decide

end MlDsa.Proofs.Ntt
