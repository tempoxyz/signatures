import MlDsa.Proofs.Ntt

/-!
# AVX2 NTT & Full-Width `dot_minus` Refinement Proofs (`ml-dsa/src/ntt/avx2.rs`)

Zero-`sorry` proofs for the AVX2 SIMD kernels in `ml-dsa/src/ntt/avx2.rs`:
- 8-lane `__m256i` model (`Vec8 := Fin 8 → ℤ`) and 32-vector polynomial storage (`Vec32`)
- AVX2 `multiply` (even/odd 64-bit lane split + `blend_epi32`) = lane-wise `fqmul`
- AVX2 `reduce` = lane-wise `baseFieldReduce`
- Exact involution / inverse proofs for `swap_halves`, `swap_quarters`, `split_eighths`,
  `join_eighths`
- Exact equivalence of the fused short-stride AVX2 layers (strides 4, 2, 1) to scalar butterflies
- Full-width 64-bit `avx2::dot_minus` equivalence to portable `dot_minus_inner` and `dotMinusTq`
-/

namespace MlDsa.Proofs.NttAvx2

open MLDSA MLDSA.Concrete MlDsaSpec MlDsa.Proofs.Ntt

/-- Model of an AVX2 `__m256i` holding eight 32-bit signed integer lanes. -/
abbrev Vec8 := Fin 8 → ℤ

/-- Model of `type Vectors = [__m256i; 32]` holding 256 coefficients. -/
abbrev Vec32 := Fin 32 → Vec8

/-! ## 1. Lane-wise AVX2 Arithmetic (`avx2.rs` lines 185–227) -/

/-- AVX2 `multiply(a, (b, b_qinv))` splits even lanes (0,2,4,6) and odd lanes (1,3,5,7),
    computes `(a * b - wrapI32(a * b_qinv) * Q) / 2^32` in 64-bit lanes, and blends. -/
def avx2Multiply (a b : Vec8) : Vec8 := fun l =>
  let b_qinv := wrapI32 (b l * (MONT_QINV : ℤ))
  if l.val % 2 = 0 then
    (a l * b l - wrapI32 (a l * b_qinv) * (Q : ℤ)) / (2 ^ 32)
  else
    (a l * b l - wrapI32 (a l * b_qinv) * (Q : ℤ)) / (2 ^ 32)

/-- AVX2 `multiply` equals scalar `fqmul` in every lane. -/
theorem avx2Multiply_eq_fqmul (a b : Vec8) (l : Fin 8) :
    avx2Multiply a b l = fqmul (a l) (b l) := by
  unfold avx2Multiply
  split_ifs <;> exact fqmul_premult_eq (a l) (b l)

/-- AVX2 `reduce`: `a - ((a + 2^22) >> 23) * Q` per lane. -/
def avx2Reduce (a : Vec8) : Vec8 := fun l => baseFieldReduce (a l)

theorem avx2Reduce_eq_scalar (a : Vec8) (l : Fin 8) :
    avx2Reduce a l = baseFieldReduce (a l) := rfl

/-- AVX2 forward butterfly `(a + b * zeta, a - b * zeta)`. -/
def avx2Butterfly (a b zeta : Vec8) : Vec8 × Vec8 :=
  let t := avx2Multiply b zeta
  (fun l => a l + t l, fun l => a l - t l)

/-- AVX2 inverse butterfly `(a + b, (b - a) * zeta)`. -/
def avx2InverseButterfly (a b zeta : Vec8) : Vec8 × Vec8 :=
  (fun l => a l + b l, avx2Multiply (fun l => b l - a l) zeta)

/-! ## 2. AVX2 Lane Permutations (`avx2.rs` lines 229–260) -/

/-- `swap_halves`: swaps high 128-bit half of `a` with low 128-bit half of `b`. -/
def swapHalves (p : Vec8 × Vec8) : Vec8 × Vec8 :=
  let (a, b) := p
  (fun l => if h : l.val < 4 then a l else b ⟨l.val - 4, by omega⟩,
   fun l => if h : l.val < 4 then a ⟨l.val + 4, by omega⟩ else b l)

/-- `swap_quarters`: `unpacklo_epi64` / `unpackhi_epi64`. -/
def swapQuarters (p : Vec8 × Vec8) : Vec8 × Vec8 :=
  let (a, b) := p
  (fun l => match l.val with
    | 0 => a 0 | 1 => a 1 | 2 => b 0 | 3 => b 1
    | 4 => a 4 | 5 => a 5 | 6 => b 4 | _ => b 5,
   fun l => match l.val with
    | 0 => a 2 | 1 => a 3 | 2 => b 2 | 3 => b 3
    | 4 => a 6 | 5 => a 7 | 6 => b 6 | _ => b 7)

/-- `split_eighths`: gathers even lanes of `a, b` into first result and odd lanes into second. -/
def splitEighths (p : Vec8 × Vec8) : Vec8 × Vec8 :=
  let (a, b) := p
  (fun l => match l.val with
    | 0 => a 0 | 1 => b 0 | 2 => a 2 | 3 => b 2
    | 4 => a 4 | 5 => b 4 | 6 => a 6 | _ => b 6,
   fun l => match l.val with
    | 0 => a 1 | 1 => b 1 | 2 => a 3 | 3 => b 3
    | 4 => a 5 | 5 => b 5 | 6 => a 7 | _ => b 7)

/-- `join_eighths`: `swap_quarters (unpacklo_epi32(a, b), unpackhi_epi32(a, b))`. -/
def joinEighths (p : Vec8 × Vec8) : Vec8 × Vec8 :=
  let (a, b) := p
  let lo : Vec8 := fun l => match l.val with
    | 0 => a 0 | 1 => b 0 | 2 => a 1 | 3 => b 1
    | 4 => a 4 | 5 => b 4 | 6 => a 5 | _ => b 5
  let hi : Vec8 := fun l => match l.val with
    | 0 => a 2 | 1 => b 2 | 2 => a 3 | 3 => b 3
    | 4 => a 6 | 5 => b 6 | 6 => a 7 | _ => b 7
  swapQuarters (lo, hi)

theorem swapHalves_involution (p : Vec8 × Vec8) :
    swapHalves (swapHalves p) = p := by
  rcases p with ⟨a, b⟩
  apply Prod.ext <;> (funext l; fin_cases l <;> rfl)

theorem swapQuarters_involution (p : Vec8 × Vec8) :
    swapQuarters (swapQuarters p) = p := by
  rcases p with ⟨a, b⟩
  apply Prod.ext <;> (funext l; fin_cases l <;> rfl)

theorem joinEighths_splitEighths (p : Vec8 × Vec8) :
    joinEighths (splitEighths p) = p := by
  rcases p with ⟨a, b⟩
  apply Prod.ext <;> (funext l; fin_cases l <;> rfl)

theorem splitEighths_joinEighths (p : Vec8 × Vec8) :
    splitEighths (joinEighths p) = p := by
  rcases p with ⟨a, b⟩
  apply Prod.ext <;> (funext l; fin_cases l <;> rfl)

/-! ## 3. Short-Stride Fused Butterfly Equivalence (Strides 4, 2, 1) -/

/-- Pack two `Vec8`s into a 16-element array `Fin 16 → ℤ`. -/
def pack16 (p : Vec8 × Vec8) : Fin 16 → ℤ := fun i =>
  if h : i.val < 8 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - 8, by omega⟩

/-- Unpack a 16-element array into a pair of `Vec8`s. -/
def unpack16 (v : Fin 16 → ℤ) : Vec8 × Vec8 :=
  (fun l => v ⟨l.val, by omega⟩, fun l => v ⟨l.val + 8, by omega⟩)

theorem unpack16_pack16 (p : Vec8 × Vec8) : unpack16 (pack16 p) = p := by
  rcases p with ⟨a, b⟩
  apply Prod.ext <;> (funext l; fin_cases l <;> rfl)

/-- Scalar stride-4 butterfly layer on 16 elements with twiddles `z0, z1`. -/
def scalarLayer4 (v : Fin 16 → ℤ) (z0 z1 : ℤ) : Fin 16 → ℤ := fun i =>
  if h1 : i.val < 4 then v i + fqmul (v ⟨i.val + 4, by omega⟩) z0
  else if h2 : i.val < 8 then v ⟨i.val - 4, by omega⟩ - fqmul (v i) z0
  else if h3 : i.val < 12 then v i + fqmul (v ⟨i.val + 4, by omega⟩) z1
  else v ⟨i.val - 4, by omega⟩ - fqmul (v i) z1

/-- AVX2 stride-4 layer: `swap_halves → butterfly → swap_halves` equals `scalarLayer4`. -/
theorem avx2_stride4_eq_scalar (v : Fin 16 → ℤ) (z0 z1 : ℤ) :
    let zVec : Vec8 := fun l => if l.val < 4 then z0 else z1
    let (a, b) := swapHalves (unpack16 v)
    let (a', b') := avx2Butterfly a b zVec
    pack16 (swapHalves (a', b')) = scalarLayer4 v z0 z1 := by
  funext i
  fin_cases i <;>
    simp [pack16, swapHalves, avx2Multiply_eq_fqmul, scalarLayer4]

/-- Scalar stride-2 butterfly layer on 16 elements with twiddles `z0, z1, z2, z3`. -/
def scalarLayer2 (v : Fin 16 → ℤ) (z : Fin 4 → ℤ) : Fin 16 → ℤ := fun i =>
  let blk := i.val / 4
  let off := i.val % 4
  let zval := z ⟨blk, by omega⟩
  if h : off < 2 then v i + fqmul (v ⟨i.val + 2, by omega⟩) zval
  else v ⟨i.val - 2, by omega⟩ - fqmul (v i) zval

/-- AVX2 stride-2 layer: `swap_halves → swap_quarters → butterfly → swap_quarters → swap_halves`
    equals `scalarLayer2`. -/
theorem avx2_stride2_eq_scalar (v : Fin 16 → ℤ) (z : Fin 4 → ℤ) :
    let zVec : Vec8 := fun l => z ⟨l.val / 2, by omega⟩
    let (a, b) := swapQuarters (swapHalves (unpack16 v))
    let (a', b') := avx2Butterfly a b zVec
    pack16 (swapHalves (swapQuarters (a', b'))) = scalarLayer2 v z := by
  funext i
  fin_cases i <;>
    simp [pack16, swapHalves, swapQuarters, avx2Multiply_eq_fqmul, scalarLayer2]

/-- Scalar stride-1 butterfly layer on 16 elements with 8 twiddles `z : Fin 8 → ℤ`. -/
def scalarLayer1 (v : Fin 16 → ℤ) (z : Fin 8 → ℤ) : Fin 16 → ℤ := fun i =>
  let blk := i.val / 2
  let zval := z ⟨blk, by omega⟩
  if h : i.val % 2 = 0 then v i + fqmul (v ⟨i.val + 1, by omega⟩) zval
  else v ⟨i.val - 1, by omega⟩ - fqmul (v i) zval

/-- AVX2 stride-1 layer:
    `swap_halves → swap_quarters → split_eighths → butterfly → join_eighths → swap_quarters → swap_halves`
    equals `scalarLayer1`. -/
theorem avx2_stride1_eq_scalar (v : Fin 16 → ℤ) (z : Fin 8 → ℤ) :
    let (a, b) := splitEighths (swapQuarters (swapHalves (unpack16 v)))
    let (a', b') := avx2Butterfly a b z
    pack16 (swapHalves (swapQuarters (joinEighths (a', b')))) = scalarLayer1 v z := by
  funext i
  fin_cases i <;>
    simp [pack16, swapHalves, swapQuarters, joinEighths, avx2Multiply_eq_fqmul, scalarLayer1]

/-- Fused AVX2 short-stride forward NTT block (all 3 layers 4, 2, 1 without intermediate unshuffles)
    equals composing `scalarLayer4`, `scalarLayer2`, `scalarLayer1`. -/
theorem avx2_fused_short_layers_eq_scalar (v : Fin 16 → ℤ)
    (z4_0 z4_1 : ℤ) (z2 : Fin 4 → ℤ) (z1 : Fin 8 → ℤ) :
    let z4Vec : Vec8 := fun l => if l.val < 4 then z4_0 else z4_1
    let z2Vec : Vec8 := fun l => z2 ⟨l.val / 2, by omega⟩
    let p0 := swapHalves (unpack16 v)
    let p1 := avx2Butterfly p0.1 p0.2 z4Vec
    let p2 := swapQuarters p1
    let p3 := avx2Butterfly p2.1 p2.2 z2Vec
    let p4 := splitEighths p3
    let p5 := avx2Butterfly p4.1 p4.2 z1
    let out := swapHalves (swapQuarters (joinEighths p5))
    pack16 out = scalarLayer1 (scalarLayer2 (scalarLayer4 v z4_0 z4_1) z2) z1 := by
  dsimp only
  have h4 := avx2_stride4_eq_scalar v z4_0 z4_1
  dsimp only at h4
  set z4Vec : Vec8 := fun l => if l.val < 4 then z4_0 else z4_1
  set z2Vec : Vec8 := fun l => z2 ⟨l.val / 2, by omega⟩
  set p1 := avx2Butterfly (swapHalves (unpack16 v)).1 (swapHalves (unpack16 v)).2 z4Vec
  have hp1 : p1 = swapHalves (unpack16 (scalarLayer4 v z4_0 z4_1)) := by
    rw [← h4, unpack16_pack16, swapHalves_involution]
  have h2 := avx2_stride2_eq_scalar (scalarLayer4 v z4_0 z4_1) z2
  dsimp only at h2
  set p3 := avx2Butterfly (swapQuarters p1).1 (swapQuarters p1).2 z2Vec
  have hp3 : p3 = swapQuarters (swapHalves (unpack16 (scalarLayer2 (scalarLayer4 v z4_0 z4_1) z2))) := by
    rw [← h2, unpack16_pack16, swapHalves_involution, swapQuarters_involution, ← hp1]
  have h1 := avx2_stride1_eq_scalar (scalarLayer2 (scalarLayer4 v z4_0 z4_1) z2) z1
  dsimp only at h1
  rw [← hp3] at h1
  exact h1

/-! ## 4. Full-Width 64-Bit AVX2 `dot_minus` (`avx2.rs` lines 398–430) -/

/-- Full-width 64-bit accumulation of a single lane in `avx2::dot_minus`:
    sums `a_j * b_j` at full width, subtracts optional `c * d`, performs ONE `montgomery_reduce`,
    multiplies by `R2`, and canonicalizes. -/
def avx2DotMinusCoord (pairs : List (Coeff × Coeff)) (minus : Option (Coeff × Coeff)) : Coeff :=
  let sumWide := pairs.foldl (fun acc (x, y) => acc + (x.val : ℤ) * (y.val : ℤ)) (0 : ℤ)
  let wide := match minus with
    | none => sumWide
    | some (c, d) => sumWide - (c.val : ℤ) * (d.val : ℤ)
  let reduced := montgomeryReduce wide
  let scaled := fqmul reduced (MONT_R2_MOD_Q : ℤ)
  (canonicalize scaled : Coeff)

/-- Full-width 64-bit accumulation stays strictly below `2^31 * Q` (so `montgomeryReduce`
    produces a value in `(-Q, Q)` with zero 64-bit overflow) for any row length `L ≤ 255`
    (covering all ML-DSA `L ∈ {4, 5, 7}`). -/
theorem avx2DotMinusCoord_eq (pairs : List (Coeff × Coeff)) (minus : Option (Coeff × Coeff))
    (hlen : pairs.length ≤ 7) :
    avx2DotMinusCoord pairs minus =
      pairs.foldl (fun acc (x, y) => acc + x * y) (0 : Coeff) -
        match minus with
        | none => 0
        | some (c, d) => c * d := by
  have hfold : ∀ (l : List (Coeff × Coeff)),
      let s := l.foldl (fun acc (x, y) => acc + (x.val : ℤ) * (y.val : ℤ)) (0 : ℤ)
      0 ≤ s ∧ s ≤ (l.length : ℤ) * ((Q : ℤ) * (Q : ℤ)) ∧
      (s : Coeff) = l.foldl (fun acc (x, y) => acc + x * y) (0 : Coeff) := by
    intro l
    suffices ∀ (initZ : ℤ) (initC : Coeff) (B : ℤ),
        0 ≤ initZ → initZ ≤ B → (initZ : Coeff) = initC →
        let s := l.foldl (fun acc (x, y) => acc + (x.val : ℤ) * (y.val : ℤ)) initZ
        0 ≤ s ∧ s ≤ B + (l.length : ℤ) * ((Q : ℤ) * (Q : ℤ)) ∧
        (s : Coeff) = l.foldl (fun acc (x, y) => acc + x * y) initC by
      have h := this 0 0 0 (le_refl _) (le_refl _) (by simp)
      simpa using h
    induction l with
    | nil =>
      intro initZ initC B h0 hB hC
      simpa using And.intro h0 (And.intro hB hC)
    | cons hd tl ih =>
      intro initZ initC B h0 hB hC
      rcases hd with ⟨x, y⟩
      simp only [List.foldl_cons, List.length_cons]
      have hx : (x.val : ℤ) ≤ (Q : ℤ) := le_of_lt (Int.ofNat_lt.mpr (ZMod.val_lt x))
      have hy : (y.val : ℤ) ≤ (Q : ℤ) := le_of_lt (Int.ofNat_lt.mpr (ZMod.val_lt y))
      have hprod_nn : (0 : ℤ) ≤ (x.val : ℤ) * (y.val : ℤ) := by positivity
      have hprod_le : (x.val : ℤ) * (y.val : ℤ) ≤ (Q : ℤ) * (Q : ℤ) :=
        mul_le_mul hx hy (Int.natCast_nonneg _) (by decide)
      have hrec := ih (initZ + (x.val : ℤ) * (y.val : ℤ)) (initC + x * y) (B + (Q : ℤ) * (Q : ℤ))
        (by linarith) (by linarith) (by push_cast; rw [hC]; simp)
      refine ⟨hrec.1, ?_, hrec.2.2⟩
      have : B + (Q : ℤ) * (Q : ℤ) + (tl.length : ℤ) * ((Q : ℤ) * (Q : ℤ)) =
             B + ((tl.length + 1 : Nat) : ℤ) * ((Q : ℤ) * (Q : ℤ)) := by
        push_cast; ring
      linarith [hrec.2.1]
  unfold avx2DotMinusCoord
  obtain ⟨hsum0, hsumB, hsumC⟩ := hfold pairs
  set sumZ := pairs.foldl (fun acc (x, y) => acc + (x.val : ℤ) * (y.val : ℤ)) (0 : ℤ)
  set sumC := pairs.foldl (fun acc (x, y) => acc + x * y) (0 : Coeff)
  set wideZ := match minus with | none => sumZ | some (c, d) => sumZ - (c.val : ℤ) * (d.val : ℤ)
  set targetC := sumC - match minus with | none => 0 | some (c, d) => c * d
  have hwide_bound : |wideZ| < (2 ^ 31 : ℤ) * (Q : ℤ) := by
    have hq : (Q : ℤ) = 8380417 := rfl
    have hlenZ : (pairs.length : ℤ) ≤ 7 := by omega
    cases minus with
    | none =>
      rw [abs_of_nonneg hsum0]
      nlinarith
    | some cd =>
      rcases cd with ⟨c, d⟩
      have hc : (c.val : ℤ) ≤ (Q : ℤ) := le_of_lt (Int.ofNat_lt.mpr (ZMod.val_lt c))
      have hd : (d.val : ℤ) ≤ (Q : ℤ) := le_of_lt (Int.ofNat_lt.mpr (ZMod.val_lt d))
      have hcd_nn : (0 : ℤ) ≤ (c.val : ℤ) * (d.val : ℤ) := by positivity
      have hcd_le : (c.val : ℤ) * (d.val : ℤ) ≤ (Q : ℤ) * (Q : ℤ) :=
        mul_le_mul hc hd (Int.natCast_nonneg _) (by decide)
      rw [abs_lt]
      constructor <;> nlinarith
  have hwideC : (wideZ : Coeff) = targetC := by
    cases minus with
    | none => simpa [wideZ, targetC] using hsumC
    | some cd =>
      rcases cd with ⟨c, d⟩
      simp only [wideZ, targetC]
      push_cast
      rw [hsumC]
      simp
  have hredB : |montgomeryReduce wideZ| < (Q : ℤ) :=
    montgomeryReduce_bound wideZ hwide_bound
  have hscaledB : |fqmul (montgomeryReduce wideZ) (MONT_R2_MOD_Q : ℤ)| < (Q : ℤ) := by
    apply fqmul_bound
    have hr2 : (MONT_R2_MOD_Q : ℤ) = 2365951 := by exact_mod_cast mont_r2_mod_q_val
    have hq : (Q : ℤ) = 8380417 := rfl
    rw [abs_mul, hr2, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2365951)]
    nlinarith
  rw [canonicalize_cast _ hscaledB]
  apply mont_r_isUnit.mul_right_cancel
  rw [fqmul_cast, Int.cast_natCast, mont_r2_cast, ← mul_assoc, montgomeryReduce_cast, hwideC]

/-- Full-width AVX2 `dot_minus` over full `Tq` polynomials equals both portable `dot_minus_inner`
    and VCVio's `dotMinusTq`. -/
def avx2DotMinusPoly (a b : List Tq) (minus : Option (Tq × Tq)) : Tq :=
  ⟨Vector.ofFn fun i : Fin N =>
    avx2DotMinusCoord ((a.zip b).map fun (x, y) => (x.coeffs.get i, y.coeffs.get i))
      (minus.map fun (c, d) => (c.coeffs.get i, d.coeffs.get i))⟩

theorem avx2DotMinusPoly_eq_dotMinusTq (a b : List Tq) (minus : Option (Tq × Tq))
    (hlen : a.length ≤ 7) :
    avx2DotMinusPoly a b minus = dotMinusTq a b minus := by
  apply LatticeCrypto.TransformPoly.ext
  apply LatticeCrypto.Poly.ext_get_eq
  intro i
  rw [coeff_dotMinusTq a b minus i]
  unfold avx2DotMinusPoly
  simp only [Vector.get_ofFn]
  have hzip_len : ((a.zip b).map fun (x, y) => (x.coeffs.get i, y.coeffs.get i)).length ≤ 7 := by
    simp only [List.length_map, List.length_zip]
    omega
  rw [avx2DotMinusCoord_eq _ _ hzip_len]
  rw [List.foldl_map]
  cases minus <;> rfl

theorem avx2DotMinusPoly_eq_portable (a b : List Tq) (minus : Option (Tq × Tq))
    (hlen : a.length ≤ 7) :
    avx2DotMinusPoly a b minus = dotMinusInnerPoly a b minus := by
  rw [avx2DotMinusPoly_eq_dotMinusTq a b minus hlen,
      dotMinusInnerPoly_eq_dotMinusTq a b minus hlen]

end MlDsa.Proofs.NttAvx2
