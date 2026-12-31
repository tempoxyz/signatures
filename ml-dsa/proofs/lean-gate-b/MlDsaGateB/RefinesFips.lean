import MlDsaGateB.SignCorrect

/-!
# The shipped Rust keygen and deterministic signing flow refines FIPS 204

This module models `ml-dsa/src/signing.rs` (`SigningKey::from_seed`,
`ExpandedSigningKey::try_raw_sign_mu`, `sign_internal`, `raw_sign_deterministic`,
`to_expanded`) and `ml-dsa/src/lib.rs` (`MuBuilder`), and proves byte-for-byte agreement
with `Spec.Fips204.keyGenInternal` / `Spec.Fips204.signInternal` on identical inputs.

## What is modeled exactly

* The **branch-free u32 coefficient code** of `algebra.rs` / `hint.rs`, as Nat-level
  models of the 32-bit lane arithmetic (`wrapping_sub`, sign-bit extraction `>> 31`,
  `& Q` correction, `^`, `wrapping_neg`):
  `add_assign_coefficients_inline`, `sub_assign_coefficients_inline`,
  `power2round_array_inline`, `decompose_array_inline` (low part), `norm_reaches_array_inline`,
  `hint_from_low_bits_inline`.
* The **signing attempt** in `try_raw_sign_mu` with its exact early-abort order:
  1. `z = cs₁ + y` (`steps::response`), reject if `norm_reaches(z, γ₁ - β)` — `cs₂` is not
     needed before this check;
  2. `r₀ = w₀ - cs₂` where `w₀` is the low part of `decompose(w)` (`steps::low_bits`), reject
     if `norm_reaches(r₀, γ₂ - β)`;
  3. `ct₀`, `r₀ + ct₀` (`steps::hint_polynomials`), hint via `Hint::from_low_bits` (the low-bits
     rule, not `MakeHint`);
  4. reject if `norm_reaches(ct₀, γ₂) || h.hamming_weight() > ω`.
* The **nonce schedule** `signing_nonces`: `κ ∈ (0..=u16::MAX - (L-1)).step_by(L)`, a finite loop
  that returns `Err` when exhausted (no `u16` wrap of `κ + r`).
* **Key generation** in `SigningKey::from_seed`: seed expansion, `t = NTT⁻¹(Â ∘ NTT(s₁)) + s₂`,
  `Power2Round`, `pk = encode_internal(ρ, t₁)`, `tr = H(pk)`, and `to_expanded`.
* `MuBuilder`: `μ = H(tr ‖ M')` (`internal`) and `μ = H(tr ‖ 0 ‖ |ctx| ‖ ctx ‖ M)` (`new`/`message`).

## Low-level kernels abstracted (by the corresponding `Spec` function)

* Keccak/SHAKE sponges, including incremental absorb/squeeze (`H::absorb`/`squeeze_new` is
  modeled as one-shot `shake256` of the concatenated input, sequential squeezes as slices of
  one output), and the multi-lane batched Keccak used to co-schedule independent samplers
  (`expand_a`, `expand_s_pair`, `expand_a_and_hash_tr`, `MaskPool`): each lane is modeled as
  its own single-lane call (lane separation is Gate A's `parSponge_lane_eq`).
* `expand_a` ↦ `expandA`; `expand_s_pair` ↦ `expandS`; `expand_mask` / `MaskPool::next_vector`
  ↦ `expandMask`; `sample_in_ball` ↦ `sampleInBall`.
* NTT / inverse NTT / Montgomery pointwise products (scalar, AVX2, AVX-512 backends) ↦
  `Spec.Ntt.ntt`, `invNtt`, `multiplyNTTs`; `NttMatrix::mul_ntt_inverse` ↦ `matVecInv`;
  `mul_ntt_inverse(ĉ, v̂)` ↦ `scalarVecInv`.
* The magic-constant `high_bits_array_inline` ↦ `Spec.Rounding.highBits` (its low part
  `x - r₁·2γ₂ (+q)` IS modeled and proven equal to `LowBits`).
* Byte encoders `encode_w1`, `Signature::encode`, `encode_internal`, `encode_s1/s2/t0` ↦
  `w1Encode`, `encodeSig`, `encodePk`, `encodeSk`.
-/

namespace MlDsaGateB.RefinesFips

open Spec.Ntt Spec.Fips204 Spec.Keccak MlDsaGateB.PolyAlg MlDsaGateB.Sampling
  MlDsaGateB.NttAlgebra MlDsaGateB.SignCorrect

/-! ## 32-bit lane arithmetic -/

/-- `2^32`. -/
def U32 : Nat := 4294967296

/-- `a.wrapping_sub(b)` on `u32`. -/
def wsub (a b : Nat) : Nat := (a % U32 + U32 - b % U32) % U32

/-- Sign bit of a `u32` lane: `((v as i32) >> 31) != 0`. -/
def top (v : Nat) : Bool := decide (2147483648 ≤ v % U32)

/-- `a.wrapping_neg()` on `u32`. -/
def wneg (a : Nat) : Nat := (U32 - a % U32) % U32

/-- Conditional `+ q` correction: `r.wrapping_add(((r as i32) >> 31) as u32 & Q)`. -/
def addQIfNeg (r : Nat) : Nat := if top r then (r + q) % U32 else r

/-- `add_assign_coefficients_inline`: `(a + b).wrapping_sub(Q)`, then `+ Q` if negative. -/
def rAdd (a b : Nat) : Nat := addQIfNeg (wsub (a + b) q)

/-- `sub_assign_coefficients_inline`: `a.wrapping_sub(b)`, then `+ Q` if negative. -/
def rSub (a b : Nat) : Nat := addQIfNeg (wsub a b)

/-- `power2round_array_inline`: `r₁ = (x + 2^12 - 1) >> 13`, `r₀ = x - (r₁ << 13)` (+ Q). -/
def rPower2Round (x : Nat) : Nat × Nat :=
  let r1 := (x + 4095) / 8192
  (r1, addQIfNeg (wsub x (r1 * 8192)))

/-- `decompose_array_inline`: `r₁` from the (abstracted) high-bits kernel, `r₀ = x - r₁·2γ₂` (+ Q). -/
def rDecompose (g x : Nat) : Nat × Nat :=
  let r1 := Spec.Rounding.highBits x g
  (r1, addQIfNeg (wsub x ((r1 * (2 * g)) % U32)))

/-- `norm_reaches_array_inline` per coefficient:
    `((bound - 1).wrapping_sub(x) & x.wrapping_sub(Q - bound + 1)) >> 31`. -/
def rNormReaches (b x : Nat) : Bool := top (wsub (b - 1) x &&& wsub x (q - b + 1))

/-- `hint_from_low_bits_inline` per coefficient:
    `outside = (γ₂.wrapping_sub(x) & x.wrapping_sub(Q - γ₂)) >> 31`,
    `edge = ((x ^ (Q - γ₂)).wrapping_sub(1) & w₁.wrapping_neg()) >> 31`, hint `= outside | edge`. -/
def rHint (g x w1 : Nat) : Bool :=
  top (wsub g x &&& wsub x (q - g)) || top (wsub (x ^^^ (q - g)) 1 &&& wneg w1)

theorem wsub_lt (a b : Nat) : wsub a b < U32 := Nat.mod_lt _ (by decide)

theorem wneg_lt (a : Nat) : wneg a < U32 := Nat.mod_lt _ (by decide)

theorem top_iff (v : Nat) (hv : v < U32) : top v = true ↔ 2147483648 ≤ v := by
  unfold top; rw [Nat.mod_eq_of_lt hv]; simp

theorem testBit31_iff (v : Nat) (hv : v < U32) : v.testBit 31 = true ↔ 2147483648 ≤ v := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold U32 at hv
  simp only [decide_eq_true_eq]
  omega

theorem top_and (a b : Nat) (ha : a < U32) (hb : b < U32) :
    top (a &&& b) = (top a && top b) := by
  have hab : a &&& b < U32 := Nat.lt_of_le_of_lt Nat.and_le_left ha
  apply Bool.eq_iff_iff.mpr
  rw [top_iff _ hab, Bool.and_eq_true, top_iff _ ha, top_iff _ hb, ← testBit31_iff _ hab,
    ← testBit31_iff _ ha, ← testBit31_iff _ hb, Nat.testBit_and, Bool.and_eq_true]

theorem rAdd_eq (a b : Nat) (ha : a < q) (hb : b < q) : rAdd a b = (a + b) % q := by
  unfold rAdd addQIfNeg wsub top U32
  rw [q_eq] at *
  split <;> simp_all <;> omega

theorem rSub_eq (a b : Nat) (ha : a < q) (hb : b < q) : rSub a b = (a + q - b) % q := by
  unfold rSub addQIfNeg wsub top U32
  rw [q_eq] at *
  split <;> simp_all <;> omega

theorem rPower2Round_eq (x : Nat) (hx : x < q) :
    rPower2Round x = ((Spec.Rounding.power2Round x).1, intToModQ (Spec.Rounding.power2Round x).2) := by
  have hx' : x % Spec.Rounding.q = x := Nat.mod_eq_of_lt hx
  unfold rPower2Round Spec.Rounding.power2Round
  simp only [hx', Spec.Rounding.twoPowD, Spec.Rounding.halfTwoPowD]
  unfold addQIfNeg wsub top U32 intToModQ
  rw [q_eq] at *
  by_cases hc : x % 8192 ≤ 4096
  · simp only [hc, ite_true, Prod.mk.injEq]
    constructor
    · omega
    · split <;> simp_all <;> omega
  · simp only [hc, ite_false, Prod.mk.injEq]
    constructor
    · omega
    · split <;> simp_all <;> omega

theorem rDecompose_eq (g : Nat) (hg : RoundingLemmas.ValidGamma2 g) (x : Nat) (hx : x < q) :
    rDecompose g x = (Spec.Rounding.highBits x g, intToModQ (Spec.Rounding.lowBits x g)) := by
  have hd := RoundingLemmas.isDecomp g hg x hx
  unfold rDecompose
  simp only [Prod.mk.injEq, true_and]
  generalize Spec.Rounding.highBits x g = h at hd ⊢
  generalize Spec.Rounding.lowBits x g = l at hd ⊢
  unfold RoundingLemmas.IsDecomp at hd
  unfold addQIfNeg wsub top U32 intToModQ
  rw [RoundingLemmas.q_eq] at hd
  rw [q_eq] at *
  rcases hg with rfl | rfl <;> split <;> simp_all <;> omega

theorem rNormReaches_eq (b x : Nat) (hx : x < q) (hb1 : 1 ≤ b) (hb2 : b ≤ (q - 1) / 2) :
    rNormReaches b x = !decide ((centeredModQ x).natAbs < b) := by
  unfold rNormReaches
  rw [top_and _ _ (wsub_lt _ _) (wsub_lt _ _)]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, top_iff _ (wsub_lt _ _), top_iff _ (wsub_lt _ _), Bool.not_eq_true',
    decide_eq_false_iff_not]
  unfold wsub centeredModQ U32
  rw [q_eq] at *
  split <;> omega

theorem xor_eq_zero_iff' (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have := congrArg (fun v => v.testBit i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all
  · intro h; subst h; exact Nat.xor_self a

theorem rHint_eq (g : Nat) (hg : RoundingLemmas.ValidGamma2 g) (x w1 : Nat) (hx : x < q)
    (hw1 : w1 < 2147483648) : rHint g x w1 = RoundingLemmas.rustHintCoeff g x w1 := by
  have hgq : g < q := by rcases hg with rfl | rfl <;> decide
  have hxor : x ^^^ (q - g) < 2 ^ 23 :=
    Nat.xor_lt_two_pow (by rw [q_eq] at hx; omega) (by rw [q_eq]; omega)
  have hxz := xor_eq_zero_iff' x (q - g)
  unfold rHint RoundingLemmas.rustHintCoeff
  rw [top_and _ _ (wsub_lt _ _) (wsub_lt _ _), top_and _ _ (wsub_lt _ _) (wneg_lt _)]
  generalize x ^^^ (q - g) = v at hxor hxz
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  rw [top_iff _ (wsub_lt _ _), top_iff _ (wsub_lt _ _), top_iff _ (wsub_lt _ _), top_iff _ (wneg_lt _)]
  unfold wsub wneg U32
  rw [RoundingLemmas.q_eq]
  rw [q_eq] at *
  have hv : v = 0 ↔ x = 8380417 - g := hxz
  rcases hg with rfl | rfl <;> omega

/-! ## Vector-level helpers -/

/-- Coefficientwise binary lane operation over two `n`-vectors (the Rust loops over
    `Vector<K>` and `[Elem; 256]`). -/
def zipVec (n : Nat) (f : Nat → Nat → Nat) (a b : Array Poly) : Array Poly :=
  Array.ofFn (n := n) fun i => Array.ofFn (n := 256) fun j => f a[i.val]![j.val]! b[i.val]![j.val]!

/-- `norm_reaches(v, bound)` (`algebra::norm_reaches`) over a vector. -/
def rNormReachesVec (v : Array Poly) (b : Nat) : Bool :=
  v.any fun poly => poly.any (rNormReaches b)

theorem any_all_rel {α β : Type} (A : Array α) (B : Array β) (f : α → Bool) (g : β → Bool)
    (hs : A.size = B.size) (h : ∀ i (hA : i < A.size) (hB : i < B.size), f A[i] = !g B[i]) :
    A.any f = !B.all g := by
  rw [Array.any_eq_not_all_not]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [Array.all_eq_true, Array.all_eq_true]
  constructor
  · intro H i hi
    have := H i (by omega)
    rw [h i (by omega) hi] at this
    simpa using this
  · intro H i hi
    have := H i (by omega)
    rw [h i hi (by omega)]
    simpa using this

theorem rNormReachesVec_eq_normLt (v : Array Poly) (b : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ (q - 1) / 2)
    (hv : ∀ i, i < v.size → ∀ j, j < v[i]!.size → v[i]![j]! < q) :
    rNormReachesVec v b = !normLt v b := by
  unfold rNormReachesVec normLt
  apply any_all_rel v v _ _ rfl
  intro i hA _
  apply any_all_rel _ _ _ _ rfl
  intro j hj _
  have := hv i hA j (by rw [getElem!_pos v i hA]; exact hj)
  rw [getElem!_pos v i hA, getElem!_pos v[i] j hj] at this
  rw [rNormReaches_eq b _ this hb1 hb2]

theorem rNormReachesVec_eq_intNormLt (A : Array Poly) (B : Array (Array Int)) (b : Nat)
    (hs : A.size = B.size) (hs2 : ∀ i, i < A.size → A[i]!.size = B[i]!.size)
    (h : ∀ i, i < A.size → ∀ j, j < A[i]!.size → rNormReaches b A[i]![j]! = !decide ((B[i]![j]!).natAbs < b)) :
    rNormReachesVec A b = !intNormLt B b := by
  unfold rNormReachesVec intNormLt
  apply any_all_rel A B _ _ hs
  intro i hA hB
  have e2 := hs2 i hA
  rw [getElem!_pos A i hA, getElem!_pos B i hB] at e2
  apply any_all_rel _ _ _ _ e2
  intro j hj hj'
  have := h i hA j (by rw [getElem!_pos A i hA]; exact hj)
  rw [getElem!_pos A i hA, getElem!_pos B i hB, getElem!_pos A[i] j hj, getElem!_pos B[i] j hj'] at this
  rw [this]

/-! ## Model of `SigningKey::from_seed` and `to_expanded` -/

/-- The fields of `ExpandedSigningKey` (`signing.rs`). -/
structure RustKey where
  rho : Bytes
  key : Bytes
  tr : Bytes
  s1 : Array Poly
  s2 : Array Poly
  t0 : Array Poly
  s1Hat : Array Poly
  s2Hat : Array Poly
  t0Hat : Array Poly
  aHat : Array (Array Poly)

/-- `SigningKey::from_seed(ξ)`, returning the encoded verifying key and the expanded key. -/
def rustFromSeed (p : Params) (xi : Bytes) : Option (Bytes × RustKey) :=
  -- `H(ξ ‖ K ‖ L)`, then `squeeze_new` 32 / 64 / 32 bytes
  let h := shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128
  let rho := slice h 0 32
  let rhop := slice h 32 64
  let key := slice h 96 32
  match expandA p rho, expandS p rhop with
  | some aHat, some (s1, s2) =>
    let s1Hat := s1.map ntt
    -- `let mut t = A_hat.mul_ntt_inverse(&s1_hat); add_assign(&mut t, &s2);`
    let t := zipVec p.k rAdd (matVecInv p aHat s1Hat) s2
    -- `t.power2round()`
    let t1 := t.map fun poly => poly.map fun x => (rPower2Round x).1
    let t0 := t.map fun poly => poly.map fun x => (rPower2Round x).2
    -- `VerifyingKey::encode_internal(&rho, &t1)` and `tr = H(enc)`
    let enc := encodePk p rho t1
    let tr := shake256 enc 64
    some (enc, { rho := rho, key := key, tr := tr, s1 := s1, s2 := s2, t0 := t0,
                 s1Hat := s1Hat, s2Hat := s2.map ntt, t0Hat := t0.map ntt, aHat := aHat })
  | _, _ => none

/-- `ExpandedSigningKey::to_expanded` (Algorithm 24 `skEncode`). -/
def rustToExpanded (p : Params) (k : RustKey) : Bytes :=
  encodeSk p k.rho k.key k.tr k.s1 k.s2 k.t0

/-! ## Model of one attempt of `try_raw_sign_mu` -/

/-- One iteration of the `for kappa in signing_nonces::<P>()` loop body. -/
def rustAttempt (p : Params) (k : RustKey) (mu rhopp : Bytes) (kappa : Nat) : Option Bytes :=
  -- `expand_mask` / `MaskPool::next_vector`
  let y := expandMask p rhopp kappa
  -- `let w = self.A_hat.mul_ntt_inverse(&y.ntt()); decompose(&mut w1, &mut w0)`
  let w := matVecInv p k.aHat (y.map ntt)
  let w1 := w.map fun poly => poly.map fun x => (rDecompose p.gamma2 x).1
  let w0 := w.map fun poly => poly.map fun x => (rDecompose p.gamma2 x).2
  -- `c_tilde = H(mu ‖ encode_w1(w1))`, `c = sample_in_ball(c_tilde, TAU)`
  let cTilde := shake256 (mu ++ w1Encode p w1) p.lambdaBytes
  match sampleInBall cTilde p.tau with
  | none => none
  | some c =>
    let cHat := ntt c
    -- `steps::response`: `z = mul_ntt_inverse(c_hat, s1_hat); add_assign(&mut z, &y)`
    let z := zipVec p.l rAdd (scalarVecInv cHat k.s1Hat) y
    if rNormReachesVec z (p.gamma1 - p.beta) then none else
    -- `steps::low_bits`: `w0 -= mul_ntt_inverse(c_hat, s2_hat)`
    let r0 := zipVec p.k rSub w0 (scalarVecInv cHat k.s2Hat)
    if rNormReachesVec r0 (p.gamma2 - p.beta) then none else
    -- `steps::hint_polynomials`: `ct0 = mul_ntt_inverse(c_hat, t0_hat); r0 += ct0`
    let ct0 := scalarVecInv cHat k.t0Hat
    let low := zipVec p.k rAdd r0 ct0
    -- `Hint::from_low_bits(&r0, &w1)`
    let h := Array.ofFn (n := p.k) fun i => Array.ofFn (n := 256) fun j =>
      rHint p.gamma2 low[i.val]![j.val]! w1[i.val]![j.val]!
    if rNormReachesVec ct0 p.gamma2 || decide (hintWeight h > p.omega) then none else
    some (encodeSig p cTilde (z.map fun poly => poly.map centeredModQ) h)

/-- Number of nonces produced by `signing_nonces`: `(0..=u16::MAX - (L-1)).step_by(L)`. -/
def rustAttempts (p : Params) : Nat := (65535 - (p.l - 1)) / p.l + 1

/-- `signing_nonces::<P>()`. -/
def rustNonces (p : Params) : List Nat := (List.range (rustAttempts p)).map (· * p.l)

/-- The rejection loop of `try_raw_sign_mu` (returns `Err` = `none` when nonces run out). -/
def rustSignLoop (p : Params) (k : RustKey) (mu rhopp : Bytes) : List Nat → Option Bytes
  | [] => none
  | kappa :: rest =>
    match rustAttempt p k mu rhopp kappa with
    | some sig => some sig
    | none => rustSignLoop p k mu rhopp rest

/-- `try_raw_sign_mu(mu, rnd)`: `rhopp = H(K ‖ rnd ‖ mu)` then the loop. -/
def rustTryRawSignMu (p : Params) (k : RustKey) (mu rnd : Bytes) : Option Bytes :=
  rustSignLoop p k mu (shake256 (k.key ++ rnd ++ mu) 64) (rustNonces p)

/-- `ExpandedSigningKey::sign_internal(&[M'], rnd)` with `MuBuilder::internal(tr, M')`. -/
def rustSignInternal (p : Params) (k : RustKey) (msg rnd : Bytes) : Option Bytes :=
  rustTryRawSignMu p k (shake256 (k.tr ++ msg) 64) rnd

/-- `ExpandedSigningKey::sign_deterministic(M, ctx)`: `ctx.len() > 255` is an error,
    `mu = MuBuilder::new(tr, ctx).message(&[M])`, `rnd = 0^32`. -/
def rustSignDeterministic (p : Params) (k : RustKey) (msg ctx : Bytes) : Option Bytes :=
  if ctx.length > 255 then none
  else rustTryRawSignMu p k (shake256 (k.tr ++ [0, UInt8.ofNat ctx.length] ++ ctx ++ msg) 64)
    (List.replicate 32 0)

/-! ## Nonce schedule -/

theorem rustNonces_no_wrap (p : Params) (hp : Shipped p) :
    ∀ kappa ∈ rustNonces p, kappa + (p.l - 1) ≤ 65535 := by
  intro kappa hk
  unfold rustNonces rustAttempts at hk
  simp only [List.mem_map, List.mem_range] at hk
  obtain ⟨a, ha, rfl⟩ := hk
  rcases hp with rfl | rfl | rfl <;> simp only [mlDsa44, mlDsa65, mlDsa87] at * <;> omega

/-- The loop sizes match the Rust unit test `check_signing_nonces` (last nonce, count). -/
theorem rustNonces_match_tests :
    rustAttempts mlDsa44 = 16384 ∧ (rustAttempts mlDsa44 - 1) * mlDsa44.l = 65532 ∧
    rustAttempts mlDsa65 = 13107 ∧ (rustAttempts mlDsa65 - 1) * mlDsa65.l = 65530 ∧
    rustAttempts mlDsa87 = 9362 ∧ (rustAttempts mlDsa87 - 1) * mlDsa87.l = 65527 := by
  decide

theorem rustSignLoop_eq (p : Params) (k : RustKey) (mu rhopp : Bytes)
    (aHat : Array (Array Poly)) (s1Hat s2Hat t0Hat : Array Poly)
    (hatt : ∀ kappa, rustAttempt p k mu rhopp kappa = signAttempt p aHat s1Hat s2Hat t0Hat mu rhopp kappa) :
    ∀ (n kappa0 : Nat), rustSignLoop p k mu rhopp ((List.range n).map (fun a => kappa0 + a * p.l)) =
      signLoop p aHat s1Hat s2Hat t0Hat mu rhopp n kappa0 := by
  intro n
  induction n with
  | zero => intro kappa0; rfl
  | succ n ih =>
    intro kappa0
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [rustSignLoop, signLoop, Nat.zero_mul, Nat.add_zero, hatt]
    cases signAttempt p aHat s1Hat s2Hat t0Hat mu rhopp kappa0 with
    | some s => rfl
    | none =>
      simp only []
      rw [← ih (kappa0 + p.l)]
      congr 1
      apply List.map_congr_left
      intro a _
      simp only [Function.comp, Nat.succ_mul]
      omega

/-! ## Entry bounds -/

theorem bang_lt (a : Poly) (h : ∀ v ∈ a, v < q) (x : Nat) : a[x]! < q := by
  by_cases hx : x < a.size
  · rw [getElem!_pos a x hx]; exact h _ (Array.getElem_mem hx)
  · rw [getElem!_neg a x hx]; decide

theorem bang2_lt (A : Array Poly) (h : ∀ P ∈ A, ∀ v ∈ P, v < q) (i x : Nat) : A[i]![x]! < q := by
  by_cases hi : i < A.size
  · rw [getElem!_pos A i hi]; exact bang_lt _ (h _ (Array.getElem_mem hi)) x
  · rw [getElem!_neg A i hi]
    show (#[] : Poly)[x]! < q
    rw [getElem!_neg (#[] : Poly) x (by simp)]
    decide

theorem mem_lt_of_canon (P : Poly) (hP : Canon P) : ∀ v ∈ P, v < q := by
  intro v hv
  obtain ⟨x, hx, hvx⟩ := Array.mem_iff_getElem.mp hv
  have h1 := hP.2 x (by rw [← hP.1]; exact hx)
  rw [getElem!_pos P x hx] at h1
  rw [← hvx]
  exact h1

theorem mem_invNtt_lt (f : Poly) : ∀ v ∈ invNtt f, v < q :=
  mem_lt_of_canon _ (canon_invNtt f)

theorem scalarVecInv_lt (cHat : Poly) (v : Array Poly) (i x : Nat) : (scalarVecInv cHat v)[i]![x]! < q := by
  apply bang2_lt
  intro P hP
  unfold scalarVecInv at hP
  obtain ⟨f, -, rfl⟩ := Array.mem_map.mp hP
  exact mem_invNtt_lt _

theorem matVecInv_lt (p : Params) (aHat : Array (Array Poly)) (v : Array Poly) (i x : Nat) :
    (matVecInv p aHat v)[i]![x]! < q := by
  apply bang2_lt
  intro P hP
  unfold matVecInv at hP
  obtain ⟨j, rfl⟩ := Array.mem_ofFn.mp hP
  exact mem_invNtt_lt _

theorem expandMask_lt (p : Params) (r : Bytes) (kappa i x : Nat) : (expandMask p r kappa)[i]![x]! < q := by
  apply bang2_lt
  intro P hP v hv
  unfold expandMask at hP
  obtain ⟨j, rfl⟩ := Array.mem_ofFn.mp hP
  simp only [List.mem_toArray, List.mem_map] at hv
  obtain ⟨c, -, rfl⟩ := hv
  exact intToModQ_lt _

theorem zipVec_size (n : Nat) (f : Nat → Nat → Nat) (a b : Array Poly) : (zipVec n f a b).size = n := by
  simp [zipVec]

theorem zipVec_get (n : Nat) (f : Nat → Nat → Nat) (a b : Array Poly) (i j : Nat) (hi : i < n) (hj : j < 256) :
    (zipVec n f a b)[i]![j]! = f a[i]![j]! b[i]![j]! := by
  unfold zipVec; rw [getElem!_ofFn _ _ i hi, getElem!_ofFn _ _ j hj]

theorem zipVec_inner_size (n : Nat) (f : Nat → Nat → Nat) (a b : Array Poly) (i : Nat) (hi : i < n) :
    (zipVec n f a b)[i]!.size = 256 := by
  unfold zipVec; rw [getElem!_ofFn _ _ i hi]; simp

/-- `add_assign` on vectors with canonical entries is the spec's `polyAdd`. -/
theorem zipVec_rAdd (n : Nat) (a b : Array Poly) (ha : ∀ i x : Nat, a[i]![x]! < q)
    (hb : ∀ i x : Nat, b[i]![x]! < q) :
    zipVec n rAdd a b = Array.ofFn (n := n) fun i => polyAdd a[i.val]! b[i.val]! := by
  unfold zipVec
  refine congrArg Array.ofFn (funext fun i => ?_)
  apply Array.ext
  · rw [Array.size_ofFn, PolyAlg.polyAdd_size]
  · intro x h1 h2
    have hx : x < 256 := by rw [Array.size_ofFn] at h1; exact h1
    have e := polyAdd_get a[i.val]! b[i.val]! x hx
    generalize polyAdd a[i.val]! b[i.val]! = P at h2 e ⊢
    rw [getElem!_pos P x h2] at e
    rw [e]
    simp only [Array.getElem_ofFn]
    exact rAdd_eq _ _ (ha _ _) (hb _ _)

theorem map_map_congr {β : Type} (A : Array Poly) (f g : Nat → β) (h : ∀ P ∈ A, ∀ v ∈ P, f v = g v) :
    (A.map fun poly => poly.map f) = A.map fun poly => poly.map g := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_map]
    apply Array.ext
    · simp
    · intro x hx1 hx2
      simp only [Array.getElem_map]
      have hi : i < A.size := by simpa using h1
      have hx : x < A[i].size := by simpa using hx1
      exact h _ (Array.getElem_mem hi) _ (Array.getElem_mem hx)

/-! ## Key generation refines `KeyGen_internal` -/

theorem rust_t_eq (p : Params) (aHat : Array (Array Poly)) (s1 s2 : Array Poly)
    (hs2 : ∀ i x : Nat, s2[i]![x]! < q) :
    zipVec p.k rAdd (matVecInv p aHat (s1.map ntt)) s2 =
      Array.ofFn (n := p.k) fun i => polyAdd (matVecInv p aHat (s1.map ntt))[i.val]! s2[i.val]! :=
  zipVec_rAdd _ _ _ (matVecInv_lt p aHat _) hs2

theorem s2_lt (p : Params) (s2 : Array Poly) (hs2 : s2.size = p.k)
    (hs2e : ∀ i, i < p.k → s2[i]!.size = 256 ∧ AllEntries (EtaBounded p.eta) s2[i]!) :
    ∀ i x : Nat, s2[i]![x]! < q := by
  apply bang2_lt
  intro P hP v hv
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hP
  obtain ⟨x, hx, rfl⟩ := Array.mem_iff_getElem.mp hv
  have := (hs2e i (by omega)).2 x (by rw [getElem!_pos s2 i hi]; exact hx)
  rw [getElem!_pos s2 i hi, getElem!_pos s2[i] x hx] at this
  exact this.1

theorem t_entries_lt (p : Params) (aHat : Array (Array Poly)) (s1 s2 : Array Poly) :
    ∀ P ∈ (Array.ofFn (n := p.k) fun i => polyAdd (matVecInv p aHat (s1.map ntt))[i.val]! s2[i.val]!),
      ∀ v ∈ P, v < q := by
  intro P hP
  obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hP
  exact mem_lt_of_canon _ (canon_polyAdd _ _)

/-- `SigningKey::from_seed` computes exactly the spec's `t₁`, `t₀`, `pk` and `tr`. -/
theorem rustFromSeed_eq (p : Params) (hp : Shipped p) (xi : Bytes) :
    rustFromSeed p xi =
      (let h := shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128
       match expandA p (slice h 0 32), expandS p (slice h 32 64) with
       | some aHat, some (s1, s2) =>
         let t := Array.ofFn (n := p.k) fun i => polyAdd (matVecInv p aHat (s1.map ntt))[i.val]! s2[i.val]!
         let pk := encodePk p (slice h 0 32) (power2RoundVec t).1
         some (pk, { rho := slice h 0 32, key := slice h 96 32, tr := shake256 pk 64, s1 := s1, s2 := s2,
                     t0 := (power2RoundVec t).2, s1Hat := s1.map ntt, s2Hat := s2.map ntt,
                     t0Hat := (power2RoundVec t).2.map ntt, aHat := aHat })
       | _, _ => none) := by
  obtain ⟨heta, -⟩ := shipped_facts p hp
  unfold rustFromSeed
  dsimp only
  split
  · rename_i aHat s1 s2 hA hS
    obtain ⟨-, hs2, -, hs2e⟩ := expandS_inv p heta _ s1 s2 hS
    rw [rust_t_eq p aHat s1 s2 (s2_lt p s2 hs2 hs2e)]
    have e1 := map_map_congr _ (fun x => (rPower2Round x).1) (fun c => (Spec.Rounding.power2Round c).1)
      (fun P hP v hv => by rw [rPower2Round_eq v (t_entries_lt p aHat s1 s2 P hP v hv)])
    have e2 := map_map_congr _ (fun x => (rPower2Round x).2) (fun c => intToModQ (Spec.Rounding.power2Round c).2)
      (fun P hP v hv => by rw [rPower2Round_eq v (t_entries_lt p aHat s1 s2 P hP v hv)])
    simp only [power2RoundVec]
    rw [e1, e2]
  · rfl

/-- **Key generation refinement**: the shipped `SigningKey::from_seed` followed by
    `verifying_key().encode()` / `to_expanded()` produces exactly
    `Spec.Fips204.keyGenInternal`'s `(pk, sk)` bytes. -/
theorem keygen_refines_fips (p : Params) (hp : Shipped p) (xi : Bytes) :
    (rustFromSeed p xi).map (fun r => (r.1, rustToExpanded p r.2)) = keyGenInternal p xi := by
  rw [rustFromSeed_eq p hp xi]
  unfold keyGenInternal rustToExpanded
  dsimp only
  generalize expandA p (slice (shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128) 0 32) = oA
  generalize expandS p (slice (shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128) 32 64) = oS
  rcases oA with _ | aHat <;> rcases oS with _ | ⟨s1, s2⟩ <;> rfl

/-! ## One signing attempt refines Algorithm 7's loop body -/

theorem polyAdd_comm (a b : Poly) : polyAdd a b = polyAdd b a := by
  apply canon_ext _ _ (canon_polyAdd a b) (canon_polyAdd b a)
  intro j hj
  rw [ev_polyAdd _ _ j hj, ev_polyAdd _ _ j hj]
  grind

theorem ofFn_canon_lt (n : Nat) (F : Fin n → Poly) (hF : ∀ i, Canon (F i)) :
    ∀ i x : Nat, (Array.ofFn F)[i]![x]! < q := by
  apply bang2_lt
  intro P hP
  obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hP
  exact mem_lt_of_canon _ (hF i)

theorem fq_toModQ (x : Int) : fq (RoundingLemmas.toModQ x) = zq x := rfl

theorem fq_inj (a b : Nat) (ha : a < q) (hb : b < q) (h : fq a = fq b) : a = b := by
  rw [fq_eq_iff, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; exact h

theorem toModQ_lt' (x : Int) : RoundingLemmas.toModQ x < q := RoundingLemmas.toModQ_lt x

/-- The Rust signer's `w₀ - cs₂` coefficient (`decompose` low part, then `sub_assign`). -/
theorem r0_coeff (g : Nat) (hg : RoundingLemmas.ValidGamma2 g) (beta : Nat) (_hbg : beta < g)
    (hgq : g + beta ≤ (q - 1) / 2) (w cs : Nat) (hw : w < q) (hcs : cs < q)
    (hcsb : (centeredModQ cs).natAbs ≤ beta) :
    rSub (rDecompose g w).2 cs < q ∧
    centeredModQ (rSub (rDecompose g w).2 cs) = Spec.Rounding.lowBits w g - centeredModQ cs := by
  rw [rDecompose_eq g hg w hw]
  simp only
  rw [rSub_eq _ _ (intToModQ_lt _) hcs]
  refine ⟨Nat.mod_lt _ (by decide), ?_⟩
  have hlb := RoundingLemmas.lowBits_bound g hg w hw
  apply centeredModQ_eq_of_zq _ _ (Nat.mod_lt _ (by decide)) (by omega)
  rw [show (intToModQ (Spec.Rounding.lowBits w g) + q - cs) % q =
      (intToModQ (Spec.Rounding.lowBits w g) % q + q - cs % q) % q by
    rw [Nat.mod_eq_of_lt (intToModQ_lt _), Nat.mod_eq_of_lt hcs], fq_sub, fq_intToModQ,
    ← centeredModQ_zq cs, Int.sub_eq_add_neg, zq_add, zq_neg]
  grind

theorem rustAttempt_eq (p : Params) (hp : Shipped p) (k : RustKey) (hs2 : k.s2Hat = k.s2.map ntt)
    (hs2k : k.s2.size = p.k)
    (hs2e : ∀ i, i < p.k → k.s2[i]!.size = 256 ∧ AllEntries (EtaBounded p.eta) k.s2[i]!)
    (ht0k : k.t0Hat.size = p.k) (mu rhopp : Bytes) (kappa : Nat) :
    rustAttempt p k mu rhopp kappa = signAttempt p k.aHat k.s1Hat k.s2Hat k.t0Hat mu rhopp kappa := by
  obtain ⟨heta, hg2, hbg, htb, hbq, hb1, hbg1, hg2q, hg1q⟩ := shipped_facts p hp
  have hgb : p.gamma2 + p.beta ≤ (q - 1) / 2 := by rcases hp with rfl | rfl | rfl <;> decide
  have hg1h : p.gamma1 ≤ (q - 1) / 2 := by rcases hp with rfl | rfl | rfl <;> decide
  have h44 : (Spec.Rounding.q - 1) / (2 * p.gamma2) ≤ 44 := by
    rcases hg2 with h | h <;> rw [h] <;> decide
  unfold rustAttempt signAttempt
  dsimp only
  generalize hy : expandMask p rhopp kappa = y
  generalize hw : matVecInv p k.aHat (y.map ntt) = w
  have hw1 : (w.map fun poly => poly.map fun x => (rDecompose p.gamma2 x).1) = highBitsVec p w := rfl
  rw [hw1]
  generalize hcT : shake256 (mu ++ w1Encode p (highBitsVec p w)) p.lambdaBytes = cTilde
  cases hc : sampleInBall cTilde p.tau with
  | none => rfl
  | some c =>
    simp only []
    have hwk : w.size = p.k := by rw [← hw]; simp [matVecInv]
    have hwi : ∀ i, i < p.k → Canon w[i]! := by
      intro i hi; rw [← hw]; unfold matVecInv; rw [getElem!_ofFn _ _ i hi]; exact canon_invNtt _
    have hwlt : ∀ i x : Nat, w[i]![x]! < q := by rw [← hw]; exact matVecInv_lt _ _ _
    have hyl : ∀ i x : Nat, y[i]![x]! < q := by rw [← hy]; exact expandMask_lt p rhopp kappa
    generalize hcs1 : scalarVecInv (ntt c) k.s1Hat = cs1
    generalize hcs2 : scalarVecInv (ntt c) k.s2Hat = cs2
    generalize hct0 : scalarVecInv (ntt c) k.t0Hat = ct0
    have hcs1l : ∀ i x : Nat, cs1[i]![x]! < q := by rw [← hcs1]; exact scalarVecInv_lt _ _
    have hcs2l : ∀ i x : Nat, cs2[i]![x]! < q := by rw [← hcs2]; exact scalarVecInv_lt _ _
    have hct0l : ∀ i x : Nat, ct0[i]![x]! < q := by rw [← hct0]; exact scalarVecInv_lt _ _
    have hct0k : ct0.size = p.k := by rw [← hct0]; simp [scalarVecInv, ht0k]
    have hct0s : ∀ i, i < p.k → ct0[i]!.size = 256 := by
      intro i hi; rw [← hct0]; unfold scalarVecInv
      rw [getElem!_map _ _ i (by omega)]; exact invNtt_size _
    have hcs2b : ∀ i j, i < p.k → j < 256 → (centeredModQ cs2[i]![j]!).natAbs ≤ p.beta := by
      intro i j hi hj
      rw [← hcs2, hs2]; unfold scalarVecInv
      rw [getElem!_map _ _ i (by simp [hs2k, hi]), getElem!_map _ _ i (by simp [hs2k, hi])]
      exact cs_bound p hp cTilde c k.s2[i]! hc (hs2e i hi).1 (hs2e i hi).2 j hj
    -- the response z
    have hz : zipVec p.l rAdd cs1 y = Array.ofFn (n := p.l) fun j => polyAdd y[j.val]! cs1[j.val]! := by
      rw [zipVec_rAdd p.l cs1 y hcs1l hyl]
      refine congrArg Array.ofFn (funext fun j => ?_)
      exact polyAdd_comm _ _
    rw [hz]
    generalize hZ : (Array.ofFn (n := p.l) fun j => polyAdd y[j.val]! cs1[j.val]!) = z
    have hzl : ∀ i x : Nat, z[i]![x]! < q := by
      rw [← hZ]; exact ofFn_canon_lt _ _ (fun i => canon_polyAdd _ _)
    rw [rNormReachesVec_eq_normLt z _ (by omega) (by omega) (fun i _ x _ => hzl i x)]
    by_cases hzc : normLt z (p.gamma1 - p.beta) = true
    · simp only [hzc, Bool.not_true, Bool.false_or, Bool.false_eq_true, ite_false]
      generalize hW : (Array.ofFn (n := p.k) fun i => polySub w[i.val]! cs2[i.val]!) = wcs2
      have hwcs2k : wcs2.size = p.k := by rw [← hW]; simp
      have hwcs2v : ∀ i j, i < p.k → j < 256 → wcs2[i]![j]! = (w[i]![j]! + q - cs2[i]![j]!) % q := by
        intro i j hi hj
        rw [← hW, getElem!_ofFn _ _ i hi, polySub_get _ _ j hj, Nat.mod_eq_of_lt (hwlt i j),
          Nat.mod_eq_of_lt (hcs2l i j)]
      have hwcs2s : ∀ i, i < p.k → wcs2[i]!.size = 256 := by
        intro i hi; rw [← hW, getElem!_ofFn _ _ i hi]; exact PolyAlg.polySub_size _ _
      have hlowv : ∀ i j, i < p.k → j < 256 →
          (lowBitsVec p wcs2)[i]![j]! = Spec.Rounding.lowBits wcs2[i]![j]! p.gamma2 := by
        intro i j hi hj
        unfold lowBitsVec
        rw [getElem!_map _ _ i (by omega), getElem!_map _ _ j (by rw [hwcs2s i hi]; exact hj)]
      have hw0 : ∀ i j, i < p.k → j < 256 →
          (zipVec p.k rSub (w.map fun poly => poly.map fun x => (rDecompose p.gamma2 x).2) cs2)[i]![j]! =
            rSub (rDecompose p.gamma2 w[i]![j]!).2 cs2[i]![j]! := by
        intro i j hi hj
        rw [zipVec_get _ _ _ _ i j hi hj, getElem!_map _ _ i (by omega),
          getElem!_map _ _ j (by rw [(hwi i hi).1]; exact hj)]
      have hr0 : rNormReachesVec (zipVec p.k rSub (w.map fun poly => poly.map fun x => (rDecompose p.gamma2 x).2) cs2)
          (p.gamma2 - p.beta) = !intNormLt (lowBitsVec p wcs2) (p.gamma2 - p.beta) := by
        apply rNormReachesVec_eq_intNormLt
        · simp [zipVec_size, lowBitsVec, hwcs2k]
        · intro i hi
          rw [zipVec_size] at hi
          rw [zipVec_inner_size _ _ _ _ i hi]
          unfold lowBitsVec; rw [getElem!_map _ _ i (by omega)]; simp [hwcs2s i hi]
        · intro i hi j hj
          rw [zipVec_size] at hi
          rw [zipVec_inner_size _ _ _ _ i hi] at hj
          obtain ⟨hlt, hcen⟩ := r0_coeff p.gamma2 hg2 p.beta hbg hgb w[i]![j]! cs2[i]![j]!
            (hwlt i j) (hcs2l i j) (hcs2b i j hi hj)
          rw [hw0 i j hi hj, rNormReaches_eq _ _ hlt (by omega) (by omega), hcen, hlowv i j hi hj,
            hwcs2v i j hi hj]
          have r3 := RoundingLemmas.rust_lowbits_check p.gamma2 hg2 p.beta hbg w[i]![j]! cs2[i]![j]!
            (hwlt i j) (hcs2l i j) (by rw [centered_eq]; exact hcs2b i j hi hj)
          rw [centered_eq, rq_eq] at r3
          simp only [Bool.not_inj_iff, decide_eq_decide]
          exact r3
      rw [hr0]
      by_cases hrc : intNormLt (lowBitsVec p wcs2) (p.gamma2 - p.beta) = true
      · simp only [hrc, Bool.not_true, Bool.false_eq_true, ite_false]
        rw [rNormReachesVec_eq_normLt ct0 _ (by omega) (by omega) (fun i _ x _ => hct0l i x)]
        by_cases hcc : normLt ct0 p.gamma2 = true
        · have hrn := intNormLt_spec _ _ hrc
          have hcn := normLt_spec _ _ hcc
          have hh : (Array.ofFn (n := p.k) fun i => Array.ofFn (n := 256) fun j =>
                rHint p.gamma2
                  (zipVec p.k rAdd (zipVec p.k rSub (w.map fun poly => poly.map fun x => (rDecompose p.gamma2 x).2) cs2)
                    ct0)[i.val]![j.val]!
                  (highBitsVec p w)[i.val]![j.val]!) =
              makeHintVec p (ct0.map fun poly => poly.map negModQ)
                (Array.ofFn (n := p.k) fun i => polyAdd wcs2[i.val]! ct0[i.val]!) := by
            unfold makeHintVec makeHintPoly
            refine congrArg Array.ofFn (funext fun i => ?_)
            refine congrArg Array.ofFn (funext fun j => ?_)
            have hi := i.isLt
            have hj := j.isLt
            obtain ⟨hlt, hcen⟩ := r0_coeff p.gamma2 hg2 p.beta hbg hgb w[i.val]![j.val]! cs2[i.val]![j.val]!
              (hwlt i j) (hcs2l i j) (hcs2b i j hi hj)
            have hlowb : (Spec.Rounding.lowBits wcs2[i.val]![j.val]! p.gamma2).natAbs < p.gamma2 - p.beta := by
              have := hrn i (by simp [lowBitsVec, hwcs2k]) j
                (by unfold lowBitsVec; rw [getElem!_map _ _ i (by omega)]; simp [hwcs2s i hi])
              rwa [hlowv i j hi hj] at this
            have hwv := hwcs2v i j hi hj
            have r3 := (RoundingLemmas.rust_lowbits_check p.gamma2 hg2 p.beta hbg w[i.val]![j.val]!
              cs2[i.val]![j.val]! (hwlt i j) (hcs2l i j) (by rw [centered_eq]; exact hcs2b i j hi hj)).mpr
              (by rw [rq_eq, ← hwv]; exact hlowb)
            have r3b := RoundingLemmas.rust_lowbits_eq p.gamma2 hg2 p.beta hbg w[i.val]![j.val]!
              cs2[i.val]![j.val]! (hwlt i j) (hcs2l i j) (by rw [centered_eq]; exact hcs2b i j hi hj) r3
            rw [rq_eq, ← hwv] at r3b
            have hctb : (centeredModQ ct0[i.val]![j.val]!).natAbs < p.gamma2 :=
              hcn i (by omega) j (by rw [hct0s i hi]; exact hj)
            -- the Rust low value
            have hlowR : (zipVec p.k rAdd (zipVec p.k rSub (w.map fun poly => poly.map fun x =>
                (rDecompose p.gamma2 x).2) cs2) ct0)[i.val]![j.val]! =
                RoundingLemmas.toModQ (Spec.Rounding.lowBits wcs2[i.val]![j.val]! p.gamma2 +
                  RoundingLemmas.centered ct0[i.val]![j.val]!) := by
              rw [zipVec_get _ _ _ _ i j hi hj, hw0 i j hi hj, rAdd_eq _ _ hlt (hct0l i j)]
              apply fq_inj _ _ (Nat.mod_lt _ (by decide)) (toModQ_lt' _)
              rw [fq_add, fq_toModQ, zq_add, r3b.1, centered_eq, centered_eq, ← hcen, centeredModQ_zq,
                centeredModQ_zq]
            have hwlt' : wcs2[i.val]![j.val]! < Spec.Rounding.q := by
              rw [hwv]; exact Nat.mod_lt _ (by decide)
            have e1 : (ct0.map fun poly => poly.map negModQ)[i.val]![j.val]! = negModQ ct0[i.val]![j.val]! := by
              rw [getElem!_map _ _ i (by rw [hct0k]; exact hi),
                getElem!_map _ _ j (by rw [hct0s i hi]; exact hj)]
            have e2 : (Array.ofFn (n := p.k) fun i => polyAdd wcs2[i.val]! ct0[i.val]!)[i.val]![j.val]! =
                (wcs2[i.val]![j.val]! + ct0[i.val]![j.val]!) % q := by
              rw [getElem!_ofFn _ _ i hi, polyAdd_get _ _ j hj]
            have e3 : (highBitsVec p w)[i.val]![j.val]! = Spec.Rounding.highBits w[i.val]![j.val]! p.gamma2 := by
              unfold highBitsVec
              rw [getElem!_map _ _ i (by rw [hwk]; exact hi), getElem!_map _ _ j (by rw [(hwi i hi).1]; exact hj)]
            have hhb := RoundingLemmas.highBits_lt p.gamma2 hg2 _ hwlt'
            rw [hlowR, e3, ← r3b.2, e1, e2]
            rw [rHint_eq p.gamma2 hg2 _ _ (toModQ_lt' _) (by omega)]
            rw [RoundingLemmas.rust_hint_eq p.gamma2 hg2 p.beta hbg _ _ hwlt' (hct0l i j) hlowb
              (by rw [centered_eq]; exact hctb)]
            unfold negModQ
            rw [Nat.mod_eq_of_lt (hct0l i j), rq_eq]
          simp only [hcc, Bool.not_true, Bool.false_or]
          rw [hh]
        · simp only [hcc, Bool.not_false, Bool.true_or, ite_true]
      · simp only [hrc, Bool.not_false, ite_true]
    · simp only [hzc, Bool.not_false, Bool.true_or, ite_true]

/-! ## Signing refines `Sign_internal` / deterministic `Sign` -/

/-- `sign_internal(&[M'], rnd)` on the key from `from_seed(ξ)` returns exactly the bytes of
    `Spec.Fips204.signInternal` on `keyGenInternal(ξ)`'s `sk`, with the loop bounded by the
    shipped nonce schedule (`rustAttempts p` attempts; `none` = the Rust `Err`/panic path). -/
theorem sign_internal_refines_fips (p : Params) (hp : Shipped p) (xi msg rnd : Bytes) :
    (rustFromSeed p xi).bind (fun r => rustSignInternal p r.2 msg rnd) =
      (keyGenInternal p xi).bind (fun r => signInternal p r.2 msg rnd (rustAttempts p)) := by
  obtain ⟨heta, -⟩ := shipped_facts p hp
  rw [rustFromSeed_eq p hp xi]
  unfold keyGenInternal
  dsimp only
  cases hA : expandA p (slice (shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128) 0 32) with
  | none => rfl
  | some aHat =>
    cases hS : expandS p (slice (shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128) 32 64) with
    | none => rfl
    | some s12 =>
      obtain ⟨s1, s2⟩ := s12
      simp only [Option.bind_some]
      obtain ⟨hs1, hs2, hs1e, hs2e⟩ := expandS_inv p heta _ s1 s2 hS
      have hseeds := shake256_length (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128
      have hrho : (slice (shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128) 0 32).length = 32 :=
        slice_length _ _ _ (by omega)
      have hkey : (slice (shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128) 96 32).length = 32 :=
        slice_length _ _ _ (by omega)
      generalize slice (shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128) 0 32 = rho at hrho hA ⊢
      generalize slice (shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128) 96 32 = key at hkey ⊢
      generalize ht : (Array.ofFn (n := p.k) fun i =>
          polyAdd (matVecInv p aHat (s1.map ntt))[i.val]! s2[i.val]!) = t
      have htk : t.size = p.k := by rw [← ht]; simp
      have htc : ∀ i, i < p.k → Canon t[i]! := by
        intro i hi; rw [← ht, getElem!_ofFn _ _ i hi]; exact canon_polyAdd _ _
      have ht0 : ∀ i, i < p.k → (power2RoundVec t).2[i]! =
          t[i]!.map fun c => intToModQ (Spec.Rounding.power2Round c).2 := by
        intro i hi; exact getElem!_map _ t i (by omega)
      generalize encodePk p rho (power2RoundVec t).1 = pk
      have hdec := Codec.decodeSk_encodeSk p hp rho key (shake256 pk 64) s1 s2 (power2RoundVec t).2
        hrho hkey (shake256_length _ _) hs1 hs2 (by simp [power2RoundVec, htk])
        (fun i hi => (hs1e i hi).1) (fun i hi => (hs2e i hi).1)
        (fun i hi => by rw [ht0 i hi]; simp [(htc i hi).1])
        (fun i j hi hj => ((hs1e i hi).2 j (by rw [(hs1e i hi).1]; exact hj)).1)
        (fun i j hi hj => ((hs2e i hi).2 j (by rw [(hs2e i hi).1]; exact hj)).1)
        (fun i j hi hj => by
          rw [ht0 i hi, getElem!_map _ _ j (by rw [(htc i hi).1]; exact hj)]; exact intToModQ_lt _)
        (fun i j hi hj => ((hs1e i hi).2 j (by rw [(hs1e i hi).1]; exact hj)).2)
        (fun i j hi hj => ((hs2e i hi).2 j (by rw [(hs2e i hi).1]; exact hj)).2)
        (fun i j hi hj => by
          rw [ht0 i hi, getElem!_map _ _ j (by rw [(htc i hi).1]; exact hj)]
          have hb := Spec.Rounding.power2Round_r0_bounds t[i]![j]!
          simp only [Spec.Rounding.halfTwoPowD] at hb
          rw [centeredModQ_intToModQ _ (by rw [q_eq]; omega)]
          omega)
      unfold signInternal
      rw [hdec]
      simp only [hA]
      unfold rustSignInternal rustTryRawSignMu rustNonces
      simp only []
      have hn : (List.range (rustAttempts p)).map (· * p.l) =
          (List.range (rustAttempts p)).map (fun a => 0 + a * p.l) := by
        apply List.map_congr_left; intro a _; simp
      rw [hn]
      apply rustSignLoop_eq
      intro kappa
      exact rustAttempt_eq p hp _ rfl hs2 hs2e (by simp [power2RoundVec, htk]) _ _ kappa

/-- **Signing refinement** (deterministic `ExpandedSigningKey::sign_deterministic(M, ctx)` on
    the key from `SigningKey::from_seed(ξ)`) agrees byte-for-byte with FIPS 204 deterministic
    `ML-DSA.Sign` on `keyGenInternal(ξ)`'s `sk`. -/
theorem sign_refines_fips (p : Params) (hp : Shipped p) (xi msg ctx : Bytes) :
    (rustFromSeed p xi).bind (fun r => rustSignDeterministic p r.2 msg ctx) =
      (keyGenInternal p xi).bind (fun r => signDeterministic p r.2 msg ctx (rustAttempts p)) := by
  unfold rustSignDeterministic signDeterministic sign
  by_cases hctx : ctx.length > 255
  · simp only [hctx, ite_true]
    cases rustFromSeed p xi <;> cases keyGenInternal p xi <;> rfl
  · simp only [hctx, ite_false]
    have e : ∀ r : Bytes × RustKey,
        rustTryRawSignMu p r.2 (shake256 (r.2.tr ++ [0, UInt8.ofNat ctx.length] ++ ctx ++ msg) 64)
          (List.replicate 32 0) =
        rustSignInternal p r.2 ([0x00, UInt8.ofNat ctx.length] ++ ctx ++ msg) (List.replicate 32 0) := by
      intro r; unfold rustSignInternal; simp only [List.append_assoc]
    simp only [e]
    exact sign_internal_refines_fips p hp xi _ _

/-- Shared-key corollary: the shipped deterministic signer only ever emits signatures that the
    FIPS 204 verifier accepts under the matching encoded verifying key. -/
theorem rust_sign_verifies (p : Params) (hp : Shipped p) (xi msg ctx : Bytes) (pk : Bytes) (k : RustKey)
    (sig : Bytes) (hk : rustFromSeed p xi = some (pk, k))
    (hs : rustSignDeterministic p k msg ctx = some sig) : verify p pk msg ctx sig = true := by
  have h1 := keygen_refines_fips p hp xi
  have h2 := sign_refines_fips p hp xi msg ctx
  rw [hk] at h1 h2
  simp only [Option.map_some] at h1
  rw [← h1] at h2
  simp only [Option.bind_some] at h2
  rw [hs] at h2
  exact sign_deterministic_correct p hp xi msg ctx _ pk _ sig h1.symm h2.symm

end MlDsaGateB.RefinesFips
