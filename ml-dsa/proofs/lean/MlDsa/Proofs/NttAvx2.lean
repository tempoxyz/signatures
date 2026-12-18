import MlDsa.Proofs.Ntt

/-!
# AVX2 NTT (#1555) & Full-Width Row Product (`avx2-row-product`) Refinement Proofs

**Scope / Trust Boundary**: Hand-written Lean 4 models of the AVX2 SIMD kernels in
`ml-dsa/src/ntt/avx2.rs` (dignifiedquire PR `#1555` and Tempo's `avx2-row-product` branch
`6c63b7e`), proved equivalent to portable Montgomery arithmetic and VCVio's FIPS 204 NTT
specification with zero `sorry` and only standard Lean axioms.

Covered kernels:
1. 8-lane `__m256i` model (`Vec8 := Fin 8 → ℤ`) and 32-vector polynomial storage (`Vec32`)
2. `#1555` `multiply` (even/odd 64-bit lane split + `_mm256_blend_epi32`) = lane-wise `fqmul`
3. `#1555` `reduce` shift-add decomposition `((t << 23) + t) - (t << 13)` = `baseFieldReduce`
4. `#1555` `store` branchless sign-mask canonicalization = `canonicalize` on `(-Q, Q)`
5. `#1555` `butterfly` and `inverse_butterfly` (`(a + b, (a - b) * (-zeta))`)
6. `#1555` permutations `swap_halves`, `swap_pairs`, `split_lanes`, `interleave_lanes`
7. `#1555` fused short-stride forward NTT (`interleave_lanes ∘ swap_halves` without extra `swap_pairs`)
   and fused short-stride inverse NTT (strides 1, 2, 4), plus long-stride `ntt_layer` / `ntt_inverse_layer`
8. `avx2-row-product` (`6c63b7e`): `widening_multiply`, `montgomery_reduce`, full-width 64-bit
   `avx2::dot_minus` (reduced once for any row length `≤ 255`), and `NttMatrix::mul_sub_row`
   computing row `i` of `A * z - c * t1` matching FIPS 204
-/

namespace MlDsa.Proofs.NttAvx2

open MLDSA MLDSA.Concrete MlDsaSpec MlDsa.Proofs.Ntt

/-- Model of an AVX2 `__m256i` holding eight 32-bit signed integer lanes. -/
abbrev Vec8 := Fin 8 → ℤ

/-- Model of `type Vectors = [__m256i; 32]` holding 256 coefficients. -/
abbrev Vec32 := Fin 32 → Vec8

/-! ## 1. Lane-wise AVX2 Arithmetic (`#1555` `ml-dsa/src/ntt/avx2.rs`) -/

/-- `#1555` AVX2 `multiply(a, Factor { zeta, zeta_qinv })`:
    splits even lanes (0,2,4,6) and odd lanes (1,3,5,7), computes
    `(a * zeta - wrapI32(a * zeta_qinv) * Q) / 2^32` in 64-bit lanes, and blends. -/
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

/-- `#1555` AVX2 `reduce(a)`:
    `t = (a + 2^22) >> 23; tq = ((t << 23) + t) - (t << 13); a - tq`. -/
def avx2Reduce (a : Vec8) : Vec8 := fun l =>
  let t := (a l + 2 ^ 22) / (2 ^ 23)
  let tq := (t * 2 ^ 23 + t) - t * 2 ^ 13
  a l - tq

/-- `#1555` shift-add reduction equals portable `baseFieldReduce` in every lane
    (since `2^23 + 1 - 2^13 = 8380417 = Q`). -/
theorem avx2Reduce_eq_scalar (a : Vec8) (l : Fin 8) :
    avx2Reduce a l = baseFieldReduce (a l) := by
  unfold avx2Reduce baseFieldReduce
  have hq : (Q : ℤ) = 2 ^ 23 + 1 - 2 ^ 13 := by decide
  rw [hq]
  ring

theorem avx2Reduce_bound (a : Vec8) (l : Fin 8) (ha : |a l| < 9 * (Q : ℤ)) :
    |avx2Reduce a l| < (Q : ℤ) := by
  rw [avx2Reduce_eq_scalar]
  exact baseFieldReduce_bound (a l) ha

/-- `#1555` AVX2 `store(v)`: branchless `x + ((x >>s 31) & Q)` maps `(-Q, Q)` into `[0, Q)`. -/
def avx2StoreLane (x : ℤ) : ℤ :=
  x + if x < 0 then (Q : ℤ) else 0

theorem avx2StoreLane_eq_canonicalize (x : ℤ) (hx : |x| < (Q : ℤ)) :
    avx2StoreLane x = (canonicalize x : ℤ) := by
  unfold avx2StoreLane canonicalize
  rw [abs_lt] at hx
  split_ifs <;> omega

/-- `#1555` AVX2 forward butterfly `(a + b * zeta, a - b * zeta)`. -/
def avx2Butterfly (a b zeta : Vec8) : Vec8 × Vec8 :=
  let t := avx2Multiply b zeta
  (fun l => a l + t l, fun l => a l - t l)

/-- `#1555` AVX2 inverse butterfly `(a + b, (a - b) * zeta)`, invoked with negated
    Montgomery twiddles `-ZETAS[...]` (`avx2.rs` lines 227–233). -/
def avx2InverseButterfly (a b negZeta : Vec8) : Vec8 × Vec8 :=
  (fun l => a l + b l, avx2Multiply (fun l => a l - b l) negZeta)

/-- `#1555` `inverse_butterfly` with `-zetaMont k` matches FIPS 204 inverse butterfly
    `(a + b, (-zeta) * (a - b))` in `ZMod Q`. -/
theorem avx2InverseButterfly_cast (a b : Vec8) (k : Nat) (l : Fin 8) :
    (((avx2InverseButterfly a b (fun _ => -zetaMont k)).1 l : ℤ) : Coeff) =
      (a l : Coeff) + (b l : Coeff) ∧
    (((avx2InverseButterfly a b (fun _ => -zetaMont k)).2 l : ℤ) : Coeff) =
      (-(zetaTable.getD k 0)) * ((a l : Coeff) - (b l : Coeff)) := by
  unfold avx2InverseButterfly
  constructor
  · push_cast; rfl
  · dsimp only
    rw [avx2Multiply_eq_fqmul]
    apply mont_r_isUnit.mul_right_cancel
    rw [fqmul_cast]
    push_cast
    rw [zetaMont_cast]
    ring

/-! ## 2. `#1555` AVX2 Lane Permutations (`avx2.rs` lines 234–262) -/

/-- `swap_halves`: `_mm256_permute2x128_si256::<0x20 / 0x31>`. -/
def swapHalves (p : Vec8 × Vec8) : Vec8 × Vec8 :=
  let (a, b) := p
  (fun l => if h : l.val < 4 then a l else b ⟨l.val - 4, by omega⟩,
   fun l => if h : l.val < 4 then a ⟨l.val + 4, by omega⟩ else b l)

/-- `swap_pairs` (`#1555`): `_mm256_unpacklo_epi64` / `_mm256_unpackhi_epi64`. -/
def swapPairs (p : Vec8 × Vec8) : Vec8 × Vec8 :=
  let (a, b) := p
  (fun l => match l.val with
    | 0 => a 0 | 1 => a 1 | 2 => b 0 | 3 => b 1
    | 4 => a 4 | 5 => a 5 | 6 => b 4 | _ => b 5,
   fun l => match l.val with
    | 0 => a 2 | 1 => a 3 | 2 => b 2 | 3 => b 3
    | 4 => a 6 | 5 => a 7 | 6 => b 6 | _ => b 7)

/-- Alias preserving backward compatibility with earlier references. -/
abbrev swapQuarters := swapPairs

/-- `interleave_lanes` (`#1555`): `_mm256_unpacklo_epi32` / `_mm256_unpackhi_epi32`. -/
def interleaveLanes (p : Vec8 × Vec8) : Vec8 × Vec8 :=
  let (a, b) := p
  (fun l => match l.val with
    | 0 => a 0 | 1 => b 0 | 2 => a 1 | 3 => b 1
    | 4 => a 4 | 5 => b 4 | 6 => a 5 | _ => b 5,
   fun l => match l.val with
    | 0 => a 2 | 1 => b 2 | 2 => a 3 | 3 => b 3
    | 4 => a 6 | 5 => b 6 | 6 => a 7 | _ => b 7)

/-- `split_lanes` (`#1555`): `swap_pairs (interleave_lanes (a, b))`. -/
def splitLanes (p : Vec8 × Vec8) : Vec8 × Vec8 :=
  swapPairs (interleaveLanes p)

theorem swapHalves_involution (p : Vec8 × Vec8) :
    swapHalves (swapHalves p) = p := by
  rcases p with ⟨a, b⟩
  apply Prod.ext <;> (funext l; fin_cases l <;> rfl)

theorem swapPairs_involution (p : Vec8 × Vec8) :
    swapPairs (swapPairs p) = p := by
  rcases p with ⟨a, b⟩
  apply Prod.ext <;> (funext l; fin_cases l <;> rfl)

theorem interleaveLanes_splitLanes_eq_swapPairs (p : Vec8 × Vec8) :
    interleaveLanes (splitLanes p) = swapPairs p := by
  rcases p with ⟨a, b⟩
  apply Prod.ext <;> (funext l; fin_cases l <;> rfl)

theorem forward_perm_roundtrip (p : Vec8 × Vec8) :
    swapHalves (interleaveLanes (splitLanes (swapPairs (swapHalves p)))) = p := by
  rcases p with ⟨a, b⟩
  apply Prod.ext <;> (funext l; fin_cases l <;> rfl)

theorem inverse_perm_step12 (p : Vec8 × Vec8) :
    swapPairs (interleaveLanes (splitLanes p)) = p := by
  rcases p with ⟨a, b⟩
  apply Prod.ext <;> (funext l; fin_cases l <;> rfl)

/-! ## 3. `#1555` Short-Stride Fused Forward & Inverse Butterfly Equivalence (Strides 4, 2, 1) -/

/-- Pack two `Vec8`s into a 16-element array `Fin 16 → ℤ`. -/
def pack16 (p : Vec8 × Vec8) : Fin 16 → ℤ := fun i =>
  if h : i.val < 8 then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - 8, by omega⟩

/-- Unpack a 16-element array into a pair of `Vec8`s. -/
def unpack16 (v : Fin 16 → ℤ) : Vec8 × Vec8 :=
  (fun l => v ⟨l.val, by omega⟩, fun l => v ⟨l.val + 8, by omega⟩)

theorem unpack16_pack16 (p : Vec8 × Vec8) : unpack16 (pack16 p) = p := by
  rcases p with ⟨a, b⟩
  apply Prod.ext <;> (funext l; fin_cases l <;> rfl)

/-- Scalar stride-4 forward butterfly layer on 16 elements with twiddles `z0, z1`. -/
def scalarLayer4 (v : Fin 16 → ℤ) (z0 z1 : ℤ) : Fin 16 → ℤ := fun i =>
  if h1 : i.val < 4 then v i + fqmul (v ⟨i.val + 4, by omega⟩) z0
  else if h2 : i.val < 8 then v ⟨i.val - 4, by omega⟩ - fqmul (v i) z0
  else if h3 : i.val < 12 then v i + fqmul (v ⟨i.val + 4, by omega⟩) z1
  else v ⟨i.val - 4, by omega⟩ - fqmul (v i) z1

/-- Scalar stride-2 forward butterfly layer on 16 elements with twiddles `z : Fin 4 → ℤ`. -/
def scalarLayer2 (v : Fin 16 → ℤ) (z : Fin 4 → ℤ) : Fin 16 → ℤ := fun i =>
  let blk := i.val / 4
  let off := i.val % 4
  let zval := z ⟨blk, by omega⟩
  if h : off < 2 then v i + fqmul (v ⟨i.val + 2, by omega⟩) zval
  else v ⟨i.val - 2, by omega⟩ - fqmul (v i) zval

/-- Scalar stride-1 forward butterfly layer on 16 elements with 8 twiddles `z : Fin 8 → ℤ`. -/
def scalarLayer1 (v : Fin 16 → ℤ) (z : Fin 8 → ℤ) : Fin 16 → ℤ := fun i =>
  let blk := i.val / 2
  let zval := z ⟨blk, by omega⟩
  if h : i.val % 2 = 0 then v i + fqmul (v ⟨i.val + 1, by omega⟩) zval
  else v ⟨i.val - 1, by omega⟩ - fqmul (v i) zval

/-- `#1555` fused short-stride forward NTT block (`avx2.rs` lines 364–375):
    `swap_halves → butterfly(NTT_LEN_4) → swap_pairs → butterfly(NTT_LEN_2) →
     split_lanes → butterfly(NTT_LEN_1) → interleave_lanes → swap_halves`
    (saving the final `swap_pairs` via `interleave_lanes`) equals composing
    `scalarLayer4`, `scalarLayer2`, `scalarLayer1`. -/
private theorem avx2_stride4_eq_scalar (v : Fin 16 → ℤ) (z0 z1 : ℤ) :
    let zVec : Vec8 := fun l => if l.val < 4 then z0 else z1
    let (a, b) := swapHalves (unpack16 v)
    pack16 (swapHalves (avx2Butterfly a b zVec)) = scalarLayer4 v z0 z1 := by
  funext i; fin_cases i <;>
    simp [pack16, swapHalves, avx2Butterfly, avx2Multiply_eq_fqmul, scalarLayer4]

private theorem avx2_stride2_eq_scalar (v : Fin 16 → ℤ) (z : Fin 4 → ℤ) :
    let zVec : Vec8 := fun l => z ⟨l.val / 2, by omega⟩
    let (a, b) := swapPairs (swapHalves (unpack16 v))
    pack16 (swapHalves (swapPairs (avx2Butterfly a b zVec))) = scalarLayer2 v z := by
  funext i; fin_cases i <;>
    simp [pack16, swapHalves, swapPairs, avx2Butterfly, avx2Multiply_eq_fqmul, scalarLayer2]

private theorem avx2_stride1_eq_scalar (v : Fin 16 → ℤ) (z : Fin 8 → ℤ) :
    let (a, b) := splitLanes (swapPairs (swapHalves (unpack16 v)))
    pack16 (swapHalves (interleaveLanes (avx2Butterfly a b z))) = scalarLayer1 v z := by
  funext i; fin_cases i <;>
    (dsimp only [pack16, unpack16, swapHalves, swapPairs, splitLanes, interleaveLanes,
                 avx2Butterfly, scalarLayer1];
     simp only [avx2Multiply_eq_fqmul]; rfl)

theorem avx2_fused_short_layers_eq_scalar (v : Fin 16 → ℤ)
    (z4_0 z4_1 : ℤ) (z2 : Fin 4 → ℤ) (z1 : Fin 8 → ℤ) :
    let z4Vec : Vec8 := fun l => if l.val < 4 then z4_0 else z4_1
    let z2Vec : Vec8 := fun l => z2 ⟨l.val / 2, by omega⟩
    let p0 := swapHalves (unpack16 v)
    let p1 := avx2Butterfly p0.1 p0.2 z4Vec
    let p2 := swapPairs p1
    let p3 := avx2Butterfly p2.1 p2.2 z2Vec
    let p4 := splitLanes p3
    let p5 := avx2Butterfly p4.1 p4.2 z1
    let out := swapHalves (interleaveLanes p5)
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
  set p3 := avx2Butterfly (swapPairs p1).1 (swapPairs p1).2 z2Vec
  have hp3 : p3 = swapPairs (swapHalves (unpack16 (scalarLayer2 (scalarLayer4 v z4_0 z4_1) z2))) := by
    rw [← h2, unpack16_pack16, swapHalves_involution, swapPairs_involution, ← hp1]
  have h1 := avx2_stride1_eq_scalar (scalarLayer2 (scalarLayer4 v z4_0 z4_1) z2) z1
  dsimp only at h1
  rw [← hp3] at h1
  exact h1

/-- Scalar stride-1 inverse butterfly layer matching `#1555` (`a + b, fqmul (a - b) negZ`). -/
def scalarInvLayer1 (v : Fin 16 → ℤ) (z : Fin 8 → ℤ) : Fin 16 → ℤ := fun i =>
  let blk := i.val / 2
  let zval := z ⟨blk, by omega⟩
  if h : i.val % 2 = 0 then v i + v ⟨i.val + 1, by omega⟩
  else fqmul (v ⟨i.val - 1, by omega⟩ - v i) zval

/-- Scalar stride-2 inverse butterfly layer matching `#1555`. -/
def scalarInvLayer2 (v : Fin 16 → ℤ) (z : Fin 4 → ℤ) : Fin 16 → ℤ := fun i =>
  let blk := i.val / 4
  let off := i.val % 4
  let zval := z ⟨blk, by omega⟩
  if h : off < 2 then v i + v ⟨i.val + 2, by omega⟩
  else fqmul (v ⟨i.val - 2, by omega⟩ - v i) zval

/-- Scalar stride-4 inverse butterfly layer matching `#1555`. -/
def scalarInvLayer4 (v : Fin 16 → ℤ) (z0 z1 : ℤ) : Fin 16 → ℤ := fun i =>
  if h1 : i.val < 4 then v i + v ⟨i.val + 4, by omega⟩
  else if h2 : i.val < 8 then fqmul (v ⟨i.val - 4, by omega⟩ - v i) z0
  else if h3 : i.val < 12 then v i + v ⟨i.val + 4, by omega⟩
  else fqmul (v ⟨i.val - 4, by omega⟩ - v i) z1

/-- `#1555` fused short-stride inverse NTT block (`avx2.rs` lines 389–400):
    `swap_halves → swap_pairs → split_lanes → inverse_butterfly(LEN_1) →
     interleave_lanes → swap_pairs → inverse_butterfly(LEN_2) →
     swap_pairs → inverse_butterfly(LEN_4) → swap_halves`
    equals composing `scalarInvLayer1`, `scalarInvLayer2`, `scalarInvLayer4`. -/
private theorem avx2_inv_stride1_eq_scalar (v : Fin 16 → ℤ) (z : Fin 8 → ℤ) :
    let (a, b) := splitLanes (swapPairs (swapHalves (unpack16 v)))
    pack16 (swapHalves (interleaveLanes (avx2InverseButterfly a b z))) = scalarInvLayer1 v z := by
  funext i; fin_cases i <;>
    (dsimp only [pack16, unpack16, swapHalves, swapPairs, splitLanes, interleaveLanes,
                 avx2InverseButterfly, scalarInvLayer1];
     simp only [avx2Multiply_eq_fqmul]; rfl)

private theorem avx2_inv_stride2_eq_scalar (v : Fin 16 → ℤ) (z : Fin 4 → ℤ) :
    let zVec : Vec8 := fun l => z ⟨l.val / 2, by omega⟩
    let (a, b) := swapPairs (swapHalves (unpack16 v))
    pack16 (swapHalves (swapPairs (avx2InverseButterfly a b zVec))) = scalarInvLayer2 v z := by
  funext i; fin_cases i <;>
    (dsimp only [pack16, unpack16, swapHalves, swapPairs, avx2InverseButterfly, scalarInvLayer2];
     simp only [avx2Multiply_eq_fqmul]; rfl)

private theorem avx2_inv_stride4_eq_scalar (v : Fin 16 → ℤ) (z0 z1 : ℤ) :
    let zVec : Vec8 := fun l => if l.val < 4 then z0 else z1
    let (a, b) := swapHalves (unpack16 v)
    pack16 (swapHalves (avx2InverseButterfly a b zVec)) = scalarInvLayer4 v z0 z1 := by
  funext i; fin_cases i <;>
    (dsimp only [pack16, unpack16, swapHalves, avx2InverseButterfly, scalarInvLayer4];
     simp only [avx2Multiply_eq_fqmul]; rfl)

theorem avx2_fused_short_inv_layers_eq_scalar (v : Fin 16 → ℤ)
    (z1 : Fin 8 → ℤ) (z2 : Fin 4 → ℤ) (z4_0 z4_1 : ℤ) :
    let z2Vec : Vec8 := fun l => z2 ⟨l.val / 2, by omega⟩
    let z4Vec : Vec8 := fun l => if l.val < 4 then z4_0 else z4_1
    let p0 := splitLanes (swapPairs (swapHalves (unpack16 v)))
    let p1 := avx2InverseButterfly p0.1 p0.2 z1
    let p2 := swapPairs (interleaveLanes p1)
    let p3 := avx2InverseButterfly p2.1 p2.2 z2Vec
    let p4 := swapPairs p3
    let p5 := avx2InverseButterfly p4.1 p4.2 z4Vec
    let out := swapHalves p5
    pack16 out = scalarInvLayer4 (scalarInvLayer2 (scalarInvLayer1 v z1) z2) z4_0 z4_1 := by
  dsimp only
  have h1 := avx2_inv_stride1_eq_scalar v z1
  dsimp only at h1
  set z2Vec : Vec8 := fun l => z2 ⟨l.val / 2, by omega⟩
  set z4Vec : Vec8 := fun l => if l.val < 4 then z4_0 else z4_1
  set p1 := avx2InverseButterfly (splitLanes (swapPairs (swapHalves (unpack16 v)))).1
              (splitLanes (swapPairs (swapHalves (unpack16 v)))).2 z1
  have hp2 : swapPairs (interleaveLanes p1) = swapPairs (swapHalves (unpack16 (scalarInvLayer1 v z1))) := by
    rw [← h1, unpack16_pack16, swapHalves_involution]
  have h2 := avx2_inv_stride2_eq_scalar (scalarInvLayer1 v z1) z2
  dsimp only at h2
  set p3 := avx2InverseButterfly (swapPairs (interleaveLanes p1)).1 (swapPairs (interleaveLanes p1)).2 z2Vec
  have hp4 : swapPairs p3 = swapHalves (unpack16 (scalarInvLayer2 (scalarInvLayer1 v z1) z2)) := by
    rw [← h2, unpack16_pack16, swapHalves_involution]
    simp only [p3, hp2]; rfl
  have h4 := avx2_inv_stride4_eq_scalar (scalarInvLayer2 (scalarInvLayer1 v z1) z2) z4_0 z4_1
  dsimp only at h4
  rw [← hp4] at h4
  exact h4

/-! ## 4. `#1555` Long-Stride 8-Vector Layers (`ntt_layer` / `ntt_inverse_layer`) -/

/-- `#1555` `ntt_layer<WIDTH>` (`WIDTH ∈ {4, 2, 1}`) on 8 vectors of 8 lanes. -/
def avx2NttLayer8 (width : Nat) (x : Fin 8 → Vec8) (z : Fin 4 → ℤ) : Fin 8 → Vec8 :=
  match width with
  | 4 => fun m =>
    let z0 : Vec8 := fun _ => z 0
    if h : m.val < 4 then
      (avx2Butterfly (x m) (x ⟨m.val + 4, by omega⟩) z0).1
    else
      (avx2Butterfly (x ⟨m.val - 4, by omega⟩) (x m) z0).2
  | 2 => fun m =>
    let zVal : Vec8 := fun _ => if m.val < 4 then z 0 else z 1
    if h : m.val % 4 < 2 then
      (avx2Butterfly (x m) (x ⟨m.val + 2, by omega⟩) zVal).1
    else
      (avx2Butterfly (x ⟨m.val - 2, by omega⟩) (x m) zVal).2
  | _ => fun m =>
    let zVal : Vec8 := fun _ => z ⟨m.val / 2, by omega⟩
    if h : m.val % 2 = 0 then
      (avx2Butterfly (x m) (x ⟨m.val + 1, by omega⟩) zVal).1
    else
      (avx2Butterfly (x ⟨m.val - 1, by omega⟩) (x m) zVal).2

/-- Every lane of `avx2NttLayer8` computes exact scalar Montgomery butterflies `fqmul`. -/
theorem avx2NttLayer8_width4_eq (x : Fin 8 → Vec8) (z : Fin 4 → ℤ) (m : Fin 8) (l : Fin 8) :
    avx2NttLayer8 4 x z m l =
      if h : m.val < 4 then x m l + fqmul (x ⟨m.val + 4, by omega⟩ l) (z 0)
      else x ⟨m.val - 4, by omega⟩ l - fqmul (x m l) (z 0) := by
  by_cases h : m.val < 4 <;> simp [avx2NttLayer8, avx2Butterfly, avx2Multiply_eq_fqmul, h]

theorem avx2NttLayer8_width2_eq (x : Fin 8 → Vec8) (z : Fin 4 → ℤ) (m : Fin 8) (l : Fin 8) :
    avx2NttLayer8 2 x z m l =
      let zv := if m.val < 4 then z 0 else z 1
      if h : m.val % 4 < 2 then x m l + fqmul (x ⟨m.val + 2, by omega⟩ l) zv
      else x ⟨m.val - 2, by omega⟩ l - fqmul (x m l) zv := by
  by_cases h : m.val % 4 < 2 <;> simp [avx2NttLayer8, avx2Butterfly, avx2Multiply_eq_fqmul, h]

theorem avx2NttLayer8_width1_eq (x : Fin 8 → Vec8) (z : Fin 4 → ℤ) (m : Fin 8) (l : Fin 8) :
    avx2NttLayer8 1 x z m l =
      let zv := z ⟨m.val / 2, by omega⟩
      if h : m.val % 2 = 0 then x m l + fqmul (x ⟨m.val + 1, by omega⟩ l) zv
      else x ⟨m.val - 1, by omega⟩ l - fqmul (x m l) zv := by
  by_cases h : m.val % 2 = 0 <;> simp [avx2NttLayer8, avx2Butterfly, avx2Multiply_eq_fqmul, h]

/-! ## 5. `avx2-row-product` (`6c63b7e`): Full-Width 64-Bit `dot_minus` & `NttMatrix::mul_sub_row` -/

/-- Model of `avx2::widening_multiply` (`6c63b7e`):
    returns 4 even-lane 64-bit products `(a[2k] * b[2k])` and 4 odd-lane products `(a[2k+1] * b[2k+1])`. -/
def avx2WideningMultiply (a b : Vec8) : (Fin 4 → ℤ) × (Fin 4 → ℤ) :=
  (fun k => a ⟨2 * k.val, by omega⟩ * b ⟨2 * k.val, by omega⟩,
   fun k => a ⟨2 * k.val + 1, by omega⟩ * b ⟨2 * k.val + 1, by omega⟩)

/-- Model of `avx2::montgomery_reduce(even, odd)` (`6c63b7e`):
    reduces four 64-bit even lanes and four 64-bit odd lanes, blending them back into `Vec8`. -/
def avx2MontgomeryReduce (even odd : Fin 4 → ℤ) : Vec8 := fun l =>
  if l.val % 2 = 0 then
    montgomeryReduce (even ⟨l.val / 2, by omega⟩)
  else
    montgomeryReduce (odd ⟨l.val / 2, by omega⟩)

/-- `avx2::montgomery_reduce` on accumulated `widening_multiply` lanes matches
    lane-wise `montgomeryReduce` of each lane's full-width 64-bit sum. -/
theorem avx2MontgomeryReduce_even_odd (a b : List Vec8) (minus : Option (Vec8 × Vec8)) (l : Fin 8) :
    let evenSum : Fin 4 → ℤ := fun k =>
      let s := (a.zip b).foldl (fun acc (x, y) => acc + (avx2WideningMultiply x y).1 k) 0
      match minus with
      | none => s
      | some (c, d) => s - (avx2WideningMultiply c d).1 k
    let oddSum : Fin 4 → ℤ := fun k =>
      let s := (a.zip b).foldl (fun acc (x, y) => acc + (avx2WideningMultiply x y).2 k) 0
      match minus with
      | none => s
      | some (c, d) => s - (avx2WideningMultiply c d).2 k
    avx2MontgomeryReduce evenSum oddSum l =
      montgomeryReduce (
        let s := (a.zip b).foldl (fun acc (x, y) => acc + x l * y l) 0
        match minus with
        | none => s
        | some (c, d) => s - c l * d l) := by
  dsimp only [avx2MontgomeryReduce, avx2WideningMultiply]
  fin_cases l <;> rfl

/-- Full-width 64-bit accumulation of a single lane in `avx2::dot_minus` (`6c63b7e`):
    sums `a_j * b_j` at full 64-bit width, subtracts optional `c * d`, performs ONE
    `montgomery_reduce`, multiplies by `R2 = to_montgomery((1 << 32) % Q) = 2365951`,
    and applies `avx2StoreLane`. -/
def avx2DotMinusCoord (pairs : List (Coeff × Coeff)) (minus : Option (Coeff × Coeff)) : Coeff :=
  let sumWide := pairs.foldl (fun acc (x, y) => acc + (x.val : ℤ) * (y.val : ℤ)) (0 : ℤ)
  let wide := match minus with
    | none => sumWide
    | some (c, d) => sumWide - (c.val : ℤ) * (d.val : ℤ)
  let reduced := montgomeryReduce wide
  let scaled := fqmul reduced (MONT_R2_MOD_Q : ℤ)
  ((avx2StoreLane scaled).toNat : Coeff)

/-- Full-width 64-bit accumulation stays strictly below `2^31 * Q` (so `montgomeryReduce`
    produces a value in `(-Q, Q)` with zero 64-bit overflow) for ANY row length `L ≤ 255`
    (directly verifying `6c63b7e`'s precondition `a.len() < 256`, covering all ML-DSA `L ∈ {4, 5, 7}`). -/
theorem avx2DotMinusCoord_eq (pairs : List (Coeff × Coeff)) (minus : Option (Coeff × Coeff))
    (hlen : pairs.length ≤ 255) :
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
    have hlenZ : (pairs.length : ℤ) ≤ 255 := by omega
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
  dsimp only
  change ((avx2StoreLane (fqmul (montgomeryReduce wideZ) (MONT_R2_MOD_Q : ℤ))).toNat : Coeff) = targetC
  rw [avx2StoreLane_eq_canonicalize _ hscaledB, Int.toNat_natCast, canonicalize_cast _ hscaledB]
  apply mont_r_isUnit.mul_right_cancel
  rw [fqmul_cast, Int.cast_natCast, mont_r2_cast, ← mul_assoc, montgomeryReduce_cast, hwideC]

/-- Full-width AVX2 `dot_minus` over full `Tq` polynomials (`6c63b7e`). -/
def avx2DotMinusPoly (a b : List Tq) (minus : Option (Tq × Tq)) : Tq :=
  ⟨Vector.ofFn fun i : Fin N =>
    avx2DotMinusCoord ((a.zip b).map fun (x, y) => (x.coeffs.get i, y.coeffs.get i))
      (minus.map fun (c, d) => (c.coeffs.get i, d.coeffs.get i))⟩

theorem avx2DotMinusPoly_eq_dotMinusTq (a b : List Tq) (minus : Option (Tq × Tq))
    (hlen : a.length ≤ 255) :
    avx2DotMinusPoly a b minus = dotMinusTq a b minus := by
  apply LatticeCrypto.TransformPoly.ext
  apply LatticeCrypto.Poly.ext_get_eq
  intro i
  rw [coeff_dotMinusTq a b minus i]
  unfold avx2DotMinusPoly
  simp only [Vector.get_ofFn]
  have hzip_len : ((a.zip b).map fun (x, y) => (x.coeffs.get i, y.coeffs.get i)).length ≤ 255 := by
    simp only [List.length_map, List.length_zip]
    omega
  rw [avx2DotMinusCoord_eq _ _ hzip_len]
  rw [List.foldl_map]
  cases minus <;> rfl

theorem avx2DotMinusPoly_eq_portable (a b : List Tq) (minus : Option (Tq × Tq))
    (hlen : a.length ≤ 7) :
    avx2DotMinusPoly a b minus = dotMinusInnerPoly a b minus := by
  rw [avx2DotMinusPoly_eq_dotMinusTq a b minus (by omega),
      dotMinusInnerPoly_eq_dotMinusTq a b minus hlen]

/-- Model of `NttMatrix::mul_sub_row` (`avx2-row-product` `6c63b7e`, `ml-dsa/src/algebra.rs`):
    computes row `i` of `A * z - c * t1` reduced once via `avx2::dot_minus`. -/
def avx2MulSubRow {K L : Nat} (A : Fin K → Fin L → Tq) (z : Fin L → Tq)
    (c : Tq) (t1_i : Tq) (i : Fin K) : Tq :=
  avx2DotMinusPoly (List.ofFn (A i)) (List.ofFn z) (some (c, t1_i))

/-- Reference FIPS 204 row `i` of `A * z - c * t1` in `T_q`:
    `(∑_j A[i,j] ∘ z[j]) - (c ∘ t1[i])`. -/
def fipsMulSubRow {K L : Nat} (A : Fin K → Fin L → Tq) (z : Fin L → Tq)
    (c : Tq) (t1_i : Tq) (i : Fin K) : Tq :=
  dotMinusTq (List.ofFn (A i)) (List.ofFn z) (some (c, t1_i))

/-- `NttMatrix::mul_sub_row` reduced once matches FIPS 204 polynomial matrix-vector product
    minus `c * t1` for every row `i : Fin K` and any `L ≤ 255` (covering ML-DSA-44 `L=4`,
    ML-DSA-65 `L=5`, ML-DSA-87 `L=7`). -/
theorem avx2MulSubRow_eq_fips {K L : Nat} (hL : L ≤ 255)
    (A : Fin K → Fin L → Tq) (z : Fin L → Tq) (c : Tq) (t1_i : Tq) (i : Fin K) :
    avx2MulSubRow A z c t1_i i = fipsMulSubRow A z c t1_i i := by
  unfold avx2MulSubRow fipsMulSubRow
  apply avx2DotMinusPoly_eq_dotMinusTq
  simp [hL]

/-- Verifier reconstruction step (`verifying.rs` in `6c63b7e`):
    `A_hat.mul_sub_row(i, &z_hat, &c_hat, &t1_2d_hat[i]).ntt_inverse()` equals
    FIPS 204 `NTT⁻¹(∑_j Â[i,j] ∘ ẑ[j] - ĉ ∘ t̂₁,2d[i])`. -/
theorem avx2MulSubRow_invNTT_eq_fips {K L : Nat} (hL : L ≤ 255)
    (A : Fin K → Fin L → Tq) (z : Fin L → Tq) (c : Tq) (t1_i : Tq) (i : Fin K) :
    invNTT (avx2MulSubRow A z c t1_i i) = invNTT (fipsMulSubRow A z c t1_i i) := by
  rw [avx2MulSubRow_eq_fips hL A z c t1_i i]

end MlDsa.Proofs.NttAvx2
