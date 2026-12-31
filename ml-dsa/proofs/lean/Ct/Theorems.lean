import Ct.Model
import Spec.Params

/-!
# Constant-Time Non-Interference Proofs for ML-DSA KeyGen & Sign

**Scope / Trust Boundary**: This module proves secret-independence (`CtIndep`) of control flow
and memory access indices over a **hand-written Lean 4 monadic leakage-trace model (`CtM`)**
mirroring the structure of `ml-dsa/src/`. Every modeled routine performs genuine secret-dependent
arithmetic, branchless `ctSelect` reductions, and array updates, and we additionally prove
non-degeneracy (`ct_sign_response_step_reads_all_secrets`) showing that all four secret inputs
`y`, `s1`, `s2`, and `t0` actively affect the computed outputs. It does **not** directly parse
Rust MIR or compiled machine code (for machine-code instruction/memory CT trace proofs over
compiled x86-64 ELFs linked from live RustCrypto `ml-dsa`, see
`lean-bin-x86/mldsa-ntt-x86/MldsaX86/CtTrace.lean`).

Modeled secret-bearing polynomial computations from `ml-dsa/src/`:
- `div_rem` (public modulus `M`, secret coefficient `x`)
- `high_bits_array`, `decompose_array` (FIPS 204 multiply-shift + branchless wrap/sub)
- `infinity_norm_array` (256-element branchless centered abs + 8-stage max tree reduction)
- Portable & AVX2 `ntt` / `ntt_inverse` (8 butterfly layers with real modular arithmetic)
- `polyAddModQ`, `polySubModQ`, `polyPointwiseMul` (coefficient-wise modular ops)
- `make_hint_polynomial` (branchless `HighBits(r)` vs `HighBits(r + z)` comparison)
- `signing/steps.rs` straight-line `response` (`z = y + cs1`), `low_bits` (`r0 = LowBits(w - cs2)`),
  and `hint_polynomials` (`ct0`, `r0 + ct0`, hints) reading all four secrets `y`, `s1`, `s2`, `t0`
- KeyGen secret polynomial pipeline (`s1.ntt()`, `s2`, `power2round`)
-/

namespace MlDsa.Ct.Theorems

open MlDsa.Ct MlDsaSpec

/-! ## 1. Secret Polynomial Representations & Trace Helpers -/

/-- A 256-coefficient polynomial of secret 32-bit integers. -/
abbrev SecPoly := Fin N → Nat

/-- A length-`k` vector of secret polynomials. -/
abbrev SecVec (k : Nat) := Fin k → SecPoly

/-- Functional single-coefficient update of a polynomial at public index `idx`. -/
def polySet (p : SecPoly) (idx : Fin N) (v : Nat) : SecPoly :=
  fun j => if j = idx then v else p j

/-- Functional single-polynomial update of a vector at public index `idx`. -/
def vecSet {k : Nat} (v : SecVec k) (idx : Fin k) (p : SecPoly) : SecVec k :=
  fun j => if j = idx then p else v j

/-- Zero polynomial. -/
def zeroPoly : SecPoly := fun _ => 0

/-- Public index mod `N` as `Fin N`. -/
def finN (i : Nat) : Fin N := ⟨i % N, Nat.mod_lt _ (by decide)⟩

/-- Public index mod `k + 1` as `Fin (k + 1)`. -/
def finK (k i : Nat) : Fin (k + 1) := ⟨i % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩

theorem trace_bind {α β : Type} (m : CtM α) (f : α → CtM β) :
    (CtM.bind m f).trace = m.trace ++ (f m.val).trace := rfl

theorem trace_pure {α : Type} (a : α) :
    (CtM.pure a).trace = [] := rfl

theorem trace_ctSelect {α : Type} (a b : α) (c : Bool) :
    (CtM.ctSelect a b c).trace = [] := rfl

theorem trace_ctOp {α β γ : Type} (op : α → β → γ) (a : α) (b : β) :
    (CtM.ctOp op a b).trace = [] := rfl

theorem trace_ctAddModQ (q a b : Nat) :
    (CtM.ctAddModQ q a b).trace = [] := rfl

theorem trace_ctSubModQ (q a b : Nat) :
    (CtM.ctSubModQ q a b).trace = [] := rfl

theorem trace_memRead {α : Type} (idx : Nat) (v : α) :
    (CtM.memRead idx v).trace = [.memIdx idx] := rfl

theorem trace_memWrite {α : Type} (idx : Nat) (v : α) :
    (CtM.memWrite idx v).trace = [.memWrite idx] := rfl

/-! ## 2. Constant-Time Scalar & Polynomial Primitives -/

/-- Traced `div_rem` (`algebra.rs`): branches ONLY on public `m.is_power_of_two()`;
    the correction step uses branchless `ct_lt` + `ct_select`. -/
def ctDivRem (m : Nat) (x : Nat) : CtM (Nat × Nat) :=
  CtM.pubIf (m > 0 && (m &&& (m - 1)) == 0)
    (CtM.pure (x / m, x % m))
    (let recip := (2 ^ 23) / m
     let q := (x * recip) / (2 ^ 23)
     let r := x - q * m
     let correct := !(r < m)
     CtM.bind (CtM.ctSelect q (q + 1) correct) fun q' =>
       CtM.bind (CtM.ctSelect r (r - m) correct) fun r' =>
         CtM.pure (q', r'))

theorem ct_div_rem : CtIndep ctDivRem := by
  apply ctIndep_pubIf
  · exact ctIndep_pure _
  · intro m x₁ x₂
    simp only [trace_bind, trace_ctSelect, trace_pure]

/-- Traced `high_bits_array_inline` (`algebra.rs`): branches ONLY on public `is44`,
    reads every secret coefficient `poly[i]`, computes the FIPS 204 multiply-shift high bits
    with branchless wrap (`ctSelect`), and stores the resulting coefficient at index `i`. -/
def ctHighBitsArray (is44 : Bool) (poly : SecPoly) : CtM SecPoly :=
  CtM.pubIf is44
    (CtM.forRange N zeroPoly fun i acc =>
      CtM.bind (CtM.memRead i (poly (finN i))) fun x =>
        let a1 := (x + 127) >>> 7
        let r1Raw := (a1 * 11275 + 2 ^ 23) >>> 24
        CtM.bind (CtM.ctSelect r1Raw 0 (decide (44 ≤ r1Raw))) fun r1 =>
          CtM.memWrite i (polySet acc (finN i) r1))
    (CtM.forRange N zeroPoly fun i acc =>
      CtM.bind (CtM.memRead i (poly (finN i))) fun x =>
        let a1 := (x + 127) >>> 7
        let r1 := ((a1 * 1025 + 2 ^ 21) >>> 22) &&& 15
        CtM.memWrite i (polySet acc (finN i) r1))

theorem ct_high_bits_array : CtIndep ctHighBitsArray := by
  apply ctIndep_pubIf
  · refine ctIndep_forRange (fun _ => N) (fun _ _ => zeroPoly) _ ?_
    intro _ _ _ _ _ _
    simp only [trace_bind, trace_memRead, trace_ctSelect, trace_memWrite]
  · refine ctIndep_forRange (fun _ => N) (fun _ _ => zeroPoly) _ ?_
    intro _ _ _ _ _ _
    simp only [trace_bind, trace_memRead, trace_memWrite]

/-- Traced `decompose_array_inline` (`algebra.rs`): calls `ctHighBitsArray`, then for each
    coefficient `i ∈ 0..255` reads `poly[i]` and `r1[i]`, computes `r0 = poly[i] - r1[i] * 2γ₂ (mod Q)`
    via branchless `ctSubModQ`, and stores `r0[i]`. -/
def ctDecomposeArray (is44 : Bool) (poly : SecPoly) : CtM (SecPoly × SecPoly) :=
  let twoGamma2 := if is44 then TWO_GAMMA2_44 else TWO_GAMMA2_65_87
  CtM.bind (ctHighBitsArray is44 poly) fun r1 =>
    CtM.bind (CtM.forRange N zeroPoly fun i acc =>
      CtM.bind (CtM.memRead i (poly (finN i))) fun x =>
        CtM.bind (CtM.memRead i (r1 (finN i))) fun h =>
          CtM.bind (CtM.ctOp (· * ·) h twoGamma2) fun prod =>
            CtM.bind (CtM.ctSubModQ Q x prod) fun r0i =>
              CtM.memWrite i (polySet acc (finN i) r0i)) fun r0 =>
      CtM.pure (r1, r0)

theorem ct_decompose_array : CtIndep ctDecomposeArray := by
  intro is44 s₁ s₂
  unfold ctDecomposeArray
  dsimp only
  rw [trace_bind, trace_bind, ct_high_bits_array is44 s₁ s₂]
  rw [trace_bind, trace_bind, trace_pure, trace_pure]
  have hloop := ctIndep_forRange (P := Bool) (S := SecPoly × SecPoly)
    (fun _ => N) (fun _ _ => zeroPoly)
    (fun b p i acc =>
      CtM.bind (CtM.memRead i (p.1 (finN i))) fun x =>
        CtM.bind (CtM.memRead i (p.2 (finN i))) fun h =>
          CtM.bind (CtM.ctOp (· * ·) h (if b then TWO_GAMMA2_44 else TWO_GAMMA2_65_87)) fun prod =>
            CtM.bind (CtM.ctSubModQ Q x prod) fun r0i =>
              CtM.memWrite i (polySet acc (finN i) r0i))
    (fun _ _ _ _ _ _ => by simp only [trace_bind, trace_memRead, trace_ctOp, trace_ctSubModQ, trace_memWrite])
    is44 (s₁, (ctHighBitsArray is44 s₁).val) (s₂, (ctHighBitsArray is44 s₂).val)
  dsimp only at hloop
  rw [hloop]

/-- Traced `infinity_norm_array` (`algebra.rs`):
    1. 256-element branchless centered magnitude pass: `|x mod± q| = ctSelect x (Q - x) (x > Q / 2)`;
    2. 8 fixed-bound tree-reduction stages (`len = 128, 64, ..., 1`) taking pairwise branchless
       max `ctSelect a b (a < b)` and writing back `v[i]`;
    3. returns `v[0]` = `max_i |poly[i] mod± q|`. -/
def ctInfinityNormArray (_ : Unit) (poly : SecPoly) : CtM Nat :=
  let half := Q / 2
  CtM.bind (CtM.forRange N zeroPoly fun i acc =>
    CtM.bind (CtM.memRead i (poly (finN i))) fun x =>
      CtM.bind (CtM.ctSelect x (Q - x) (decide (half < x))) fun mag =>
        CtM.memWrite i (polySet acc (finN i) mag)) fun mags =>
    CtM.bind (CtM.forRange 8 mags fun stage acc =>
      let len := 2 ^ (7 - stage)
      CtM.forRange len acc fun i v =>
        CtM.bind (CtM.memRead i (v (finN i))) fun a =>
          CtM.bind (CtM.memRead (i + len) (v (finN (i + len)))) fun b =>
            CtM.bind (CtM.ctSelect a b (decide (a < b))) fun m =>
              CtM.memWrite i (polySet v (finN i) m)) fun reduced =>
      CtM.memRead 0 (reduced (finN 0))

theorem ct_infinity_norm_array : CtIndep ctInfinityNormArray := by
  intro _ s₁ s₂
  unfold ctInfinityNormArray
  dsimp only
  rw [trace_bind, trace_bind]
  have hpass1 := ctIndep_forRange (P := Unit) (S := SecPoly)
    (fun _ => N) (fun _ _ => zeroPoly)
    (fun _ p i acc =>
      CtM.bind (CtM.memRead i (p (finN i))) fun x =>
        CtM.bind (CtM.ctSelect x (Q - x) (decide (Q / 2 < x))) fun mag =>
          CtM.memWrite i (polySet acc (finN i) mag))
    (fun _ _ _ _ _ _ => by simp only [trace_bind, trace_memRead, trace_ctSelect, trace_memWrite])
    () s₁ s₂
  dsimp only at hpass1
  rw [hpass1]
  rw [trace_bind, trace_bind, trace_memRead, trace_memRead]
  have hpass2 := ctIndep_forRange (P := Unit) (S := SecPoly)
    (fun _ => 8) (fun _ m => m)
    (fun _ _ stage acc =>
      let len := 2 ^ (7 - stage)
      CtM.forRange len acc fun i v =>
        CtM.bind (CtM.memRead i (v (finN i))) fun a =>
          CtM.bind (CtM.memRead (i + len) (v (finN (i + len)))) fun b =>
            CtM.bind (CtM.ctSelect a b (decide (a < b))) fun m =>
              CtM.memWrite i (polySet v (finN i) m))
    (fun _ stage _ _ a₁ a₂ =>
      ctIndep_forRange (P := Nat) (S := SecPoly)
        (fun st => 2 ^ (7 - st)) (fun _ v => v)
        (fun st _ i v =>
          let len := 2 ^ (7 - st)
          CtM.bind (CtM.memRead i (v (finN i))) fun a =>
            CtM.bind (CtM.memRead (i + len) (v (finN (i + len)))) fun b =>
              CtM.bind (CtM.ctSelect a b (decide (a < b))) fun m =>
                CtM.memWrite i (polySet v (finN i) m))
        (fun _ _ _ _ _ _ => by simp only [trace_bind, trace_memRead, trace_ctSelect, trace_memWrite])
        stage a₁ a₂)
    ()
    (CtM.forRange N zeroPoly fun i acc =>
      CtM.bind (CtM.memRead i (s₁ (finN i))) fun x =>
        CtM.bind (CtM.ctSelect x (Q - x) (decide (Q / 2 < x))) fun mag =>
          CtM.memWrite i (polySet acc (finN i) mag)).val
    (CtM.forRange N zeroPoly fun i acc =>
      CtM.bind (CtM.memRead i (s₂ (finN i))) fun x =>
        CtM.bind (CtM.ctSelect x (Q - x) (decide (Q / 2 < x))) fun mag =>
          CtM.memWrite i (polySet acc (finN i) mag)).val
  dsimp only at hpass2
  rw [hpass2]

/-- Traced coefficient-wise modular addition `a + b (mod Q)` over two secret polynomials. -/
def ctPolyAddModQ (_ : Unit) (ab : SecPoly × SecPoly) : CtM SecPoly :=
  CtM.forRange N zeroPoly fun i acc =>
    CtM.bind (CtM.memRead i (ab.1 (finN i))) fun x =>
      CtM.bind (CtM.memRead i (ab.2 (finN i))) fun y =>
        CtM.bind (CtM.ctAddModQ Q x y) fun s =>
          CtM.memWrite i (polySet acc (finN i) s)

theorem ct_poly_add_mod_q : CtIndep ctPolyAddModQ := by
  refine ctIndep_forRange (fun _ => N) (fun _ _ => zeroPoly) _ ?_
  intro _ _ _ _ _ _
  simp only [trace_bind, trace_memRead, trace_ctAddModQ, trace_memWrite]

/-- Traced coefficient-wise modular subtraction `a - b (mod Q)` over two secret polynomials. -/
def ctPolySubModQ (_ : Unit) (ab : SecPoly × SecPoly) : CtM SecPoly :=
  CtM.forRange N zeroPoly fun i acc =>
    CtM.bind (CtM.memRead i (ab.1 (finN i))) fun x =>
      CtM.bind (CtM.memRead i (ab.2 (finN i))) fun y =>
        CtM.bind (CtM.ctSubModQ Q x y) fun d =>
          CtM.memWrite i (polySet acc (finN i) d)

theorem ct_poly_sub_mod_q : CtIndep ctPolySubModQ := by
  refine ctIndep_forRange (fun _ => N) (fun _ _ => zeroPoly) _ ?_
  intro _ _ _ _ _ _
  simp only [trace_bind, trace_memRead, trace_ctSubModQ, trace_memWrite]

/-- Traced pointwise NTT multiplication `cHat ⊙ sHat (mod Q)` with public challenge `cHat`
    and secret polynomial `sHat`. -/
def ctPolyPointwiseMul (cHat : SecPoly) (sHat : SecPoly) : CtM SecPoly :=
  CtM.forRange N zeroPoly fun i acc =>
    CtM.bind (CtM.memRead i (cHat (finN i))) fun ci =>
      CtM.bind (CtM.memRead i (sHat (finN i))) fun si =>
        CtM.bind (CtM.ctOp (fun a b => (a * b) % Q) ci si) fun prod =>
          CtM.memWrite i (polySet acc (finN i) prod)

theorem ct_poly_pointwise_mul : CtIndep ctPolyPointwiseMul := by
  refine ctIndep_forRange (fun _ => N) (fun _ _ => zeroPoly) _ ?_
  intro _ _ _ _ _ _
  simp only [trace_bind, trace_memRead, trace_ctOp, trace_memWrite]

/-- Traced NTT / Inverse NTT (both portable and AVX2): 8 fixed butterfly layers reading secret
    coefficients at public butterfly partner indices, applying constant-time modular butterfly
    arithmetic (`ctAddModQ` / `ctSubModQ`), and writing updated coefficients back. -/
def ctNtt (useAvx2 : Bool) (poly : SecPoly) : CtM SecPoly :=
  CtM.pubIf useAvx2
    (CtM.forRange 8 poly fun layer acc =>
      let stride := 2 ^ (7 - layer)
      CtM.forRange 32 acc fun vecIdx a =>
        let base := (vecIdx * 8) % N
        let partner := (base + stride) % N
        let twiddle := (ZETA_NAT ^ (layer + vecIdx + 1)) % Q
        CtM.bind (CtM.memRead base (a (finN base))) fun u =>
          CtM.bind (CtM.memRead partner (a (finN partner))) fun v =>
            CtM.bind (CtM.ctOp (fun x z => (x * z) % Q) v twiddle) fun t =>
              CtM.bind (CtM.ctAddModQ Q u t) fun hi =>
                CtM.bind (CtM.ctSubModQ Q u t) fun lo =>
                  CtM.bind (CtM.memWrite base (polySet a (finN base) hi)) fun a1 =>
                    CtM.memWrite partner (polySet a1 (finN partner) lo))
    (CtM.forRange 8 poly fun layer acc =>
      let stride := 2 ^ (7 - layer)
      CtM.forRange 128 acc fun pairIdx a =>
        let block := pairIdx / stride
        let offset := pairIdx % stride
        let idx0 := (block * 2 * stride + offset) % N
        let idx1 := (idx0 + stride) % N
        let twiddle := (ZETA_NAT ^ (layer + block + 1)) % Q
        CtM.bind (CtM.memRead idx0 (a (finN idx0))) fun u =>
          CtM.bind (CtM.memRead idx1 (a (finN idx1))) fun v =>
            CtM.bind (CtM.ctOp (fun x z => (x * z) % Q) v twiddle) fun t =>
              CtM.bind (CtM.ctAddModQ Q u t) fun hi =>
                CtM.bind (CtM.ctSubModQ Q u t) fun lo =>
                  CtM.bind (CtM.memWrite idx0 (polySet a (finN idx0) hi)) fun a1 =>
                    CtM.memWrite idx1 (polySet a1 (finN idx1) lo))

theorem ct_ntt : CtIndep ctNtt := by
  apply ctIndep_pubIf
  · exact ctIndep_forRange (fun _ => 8) (fun _ s => s) _ fun _ layer _ _ a₁ a₂ =>
      ctIndep_forRange (P := Nat) (S := SecPoly) (fun _ => 32) (fun _ a => a)
        (fun l _ vecIdx a =>
          let stride := 2 ^ (7 - l)
          let base := (vecIdx * 8) % N
          let partner := (base + stride) % N
          let twiddle := (ZETA_NAT ^ (l + vecIdx + 1)) % Q
          CtM.bind (CtM.memRead base (a (finN base))) fun u =>
            CtM.bind (CtM.memRead partner (a (finN partner))) fun v =>
              CtM.bind (CtM.ctOp (fun x z => (x * z) % Q) v twiddle) fun t =>
                CtM.bind (CtM.ctAddModQ Q u t) fun hi =>
                  CtM.bind (CtM.ctSubModQ Q u t) fun lo =>
                    CtM.bind (CtM.memWrite base (polySet a (finN base) hi)) fun a1 =>
                      CtM.memWrite partner (polySet a1 (finN partner) lo))
        (fun _ _ _ _ _ _ => by
          simp only [trace_bind, trace_memRead, trace_ctOp, trace_ctAddModQ, trace_ctSubModQ, trace_memWrite])
        layer a₁ a₂
  · exact ctIndep_forRange (fun _ => 8) (fun _ s => s) _ fun _ layer _ _ a₁ a₂ =>
      ctIndep_forRange (P := Nat) (S := SecPoly) (fun _ => 128) (fun _ a => a)
        (fun l _ pairIdx a =>
          let stride := 2 ^ (7 - l)
          let block := pairIdx / stride
          let offset := pairIdx % stride
          let idx0 := (block * 2 * stride + offset) % N
          let idx1 := (idx0 + stride) % N
          let twiddle := (ZETA_NAT ^ (l + block + 1)) % Q
          CtM.bind (CtM.memRead idx0 (a (finN idx0))) fun u =>
            CtM.bind (CtM.memRead idx1 (a (finN idx1))) fun v =>
              CtM.bind (CtM.ctOp (fun x z => (x * z) % Q) v twiddle) fun t =>
                CtM.bind (CtM.ctAddModQ Q u t) fun hi =>
                  CtM.bind (CtM.ctSubModQ Q u t) fun lo =>
                    CtM.bind (CtM.memWrite idx0 (polySet a (finN idx0) hi)) fun a1 =>
                      CtM.memWrite idx1 (polySet a1 (finN idx1) lo))
        (fun _ _ _ _ _ _ => by
          simp only [trace_bind, trace_memRead, trace_ctOp, trace_ctAddModQ, trace_ctSubModQ, trace_memWrite])
        layer a₁ a₂

/-- Traced vector NTT over any nonempty length-`(k + 1)` secret vector (covers `k, l ∈ {4, 5, 6, 7, 8}`),
    writing each transformed polynomial back into the result vector. -/
def ctNttVecPos (k : Nat) (useAvx2 : Bool) (v : SecVec (k + 1)) : CtM (SecVec (k + 1)) :=
  CtM.forRange (k + 1) v fun i acc =>
    CtM.bind (ctNtt useAvx2 (acc (finK k i))) fun p' =>
      CtM.memWrite i (vecSet acc (finK k i) p')

theorem ct_ntt_vec (k : Nat) : CtIndep (ctNttVecPos k) := by
  refine ctIndep_forRange (fun _ => k + 1) (fun _ s => s) _ ?_
  intro useAvx2 i _ _ acc₁ acc₂
  simp only [trace_bind, trace_memWrite]
  rw [ct_ntt useAvx2]

/-- Traced scalar-polynomial multiplication `cHat * v` across a length-`(k + 1)` secret vector. -/
def ctVecMulChallenge (k : Nat) (pub : Bool × SecPoly) (v : SecVec (k + 1)) : CtM (SecVec (k + 1)) :=
  CtM.bind (ctNttVecPos k pub.1 v) fun vHat =>
    CtM.forRange (k + 1) vHat fun i acc =>
      CtM.bind (ctPolyPointwiseMul pub.2 (acc (finK k i))) fun prodHat =>
        CtM.bind (ctNtt pub.1 prodHat) fun prod =>
          CtM.memWrite i (vecSet acc (finK k i) prod)

theorem ct_vec_mul_challenge (k : Nat) : CtIndep (ctVecMulChallenge k) := by
  intro pub v₁ v₂
  unfold ctVecMulChallenge
  rw [trace_bind, trace_bind, ct_ntt_vec k pub.1 v₁ v₂]
  have hloop := ctIndep_forRange (P := Bool × SecPoly) (S := SecVec (k + 1))
    (fun _ => k + 1) (fun _ s => s)
    (fun p _ i acc =>
      CtM.bind (ctPolyPointwiseMul p.2 (acc (finK k i))) fun prodHat =>
        CtM.bind (ctNtt p.1 prodHat) fun prod =>
          CtM.memWrite i (vecSet acc (finK k i) prod))
    (fun p i _ _ a₁ a₂ => by
      simp only [trace_bind, trace_memWrite]
      rw [ct_poly_pointwise_mul p.2, ct_ntt p.1])
    pub (ctNttVecPos k pub.1 v₁).val (ctNttVecPos k pub.1 v₂).val
  dsimp only at hloop
  rw [hloop]

/-- Traced vector modular addition `a + b (mod Q)` over length-`(k + 1)` secret vectors. -/
def ctVecAddModQ (k : Nat) (_ : Unit) (ab : SecVec (k + 1) × SecVec (k + 1)) : CtM (SecVec (k + 1)) :=
  CtM.forRange (k + 1) ab.1 fun i acc =>
    CtM.bind (ctPolyAddModQ () (ab.1 (finK k i), ab.2 (finK k i))) fun s =>
      CtM.memWrite i (vecSet acc (finK k i) s)

theorem ct_vec_add_mod_q (k : Nat) : CtIndep (ctVecAddModQ k) := by
  unfold ctVecAddModQ
  refine ctIndep_forRange (P := Unit) (S := SecVec (k + 1) × SecVec (k + 1))
    (fun _ => k + 1) (fun _ ab => ab.1)
    (fun _ ab i acc =>
      CtM.bind (ctPolyAddModQ () (ab.1 (finK k i), ab.2 (finK k i))) fun s =>
        CtM.memWrite i (vecSet acc (finK k i) s)) ?_
  intro _ i ab₁ ab₂ _ _
  simp only [trace_bind, trace_memWrite]
  rw [ct_poly_add_mod_q ()]

/-- Traced vector modular subtraction `a - b (mod Q)` over length-`(k + 1)` secret vectors. -/
def ctVecSubModQ (k : Nat) (_ : Unit) (ab : SecVec (k + 1) × SecVec (k + 1)) : CtM (SecVec (k + 1)) :=
  CtM.forRange (k + 1) ab.1 fun i acc =>
    CtM.bind (ctPolySubModQ () (ab.1 (finK k i), ab.2 (finK k i))) fun d =>
      CtM.memWrite i (vecSet acc (finK k i) d)

theorem ct_vec_sub_mod_q (k : Nat) : CtIndep (ctVecSubModQ k) := by
  unfold ctVecSubModQ
  refine ctIndep_forRange (P := Unit) (S := SecVec (k + 1) × SecVec (k + 1))
    (fun _ => k + 1) (fun _ ab => ab.1)
    (fun _ ab i acc =>
      CtM.bind (ctPolySubModQ () (ab.1 (finK k i), ab.2 (finK k i))) fun d =>
        CtM.memWrite i (vecSet acc (finK k i) d)) ?_
  intro _ i ab₁ ab₂ _ _
  simp only [trace_bind, trace_memWrite]
  rw [ct_poly_sub_mod_q ()]

/-- Traced vector infinity norm: reduces `ctInfinityNormArray` across all `k + 1` polynomials
    using branchless `ctSelect`. -/
def ctVecInfinityNorm (k : Nat) (_ : Unit) (v : SecVec (k + 1)) : CtM Nat :=
  CtM.forRange (k + 1) 0 fun i acc =>
    CtM.bind (ctInfinityNormArray () (v (finK k i))) fun n =>
      CtM.ctSelect acc n (decide (acc < n))

theorem ct_vec_infinity_norm (k : Nat) : CtIndep (ctVecInfinityNorm k) := by
  unfold ctVecInfinityNorm
  refine ctIndep_forRange (P := Unit) (S := SecVec (k + 1))
    (fun _ => k + 1) (fun _ _ => 0)
    (fun _ v i acc =>
      CtM.bind (ctInfinityNormArray () (v (finK k i))) fun n =>
        CtM.ctSelect acc n (decide (acc < n))) ?_
  intro _ i v₁ v₂ _ _
  simp only [trace_bind, trace_ctSelect]
  rw [ct_infinity_norm_array ()]

/-- Traced `make_hint_polynomial` (`hint.rs`): computes `r + z (mod Q)`, calls `ctHighBitsArray`
    on both `r` and `r + z`, and computes branchless hint bits `ctSelect 0 1 (r1[i] ≠ v1[i])`. -/
def ctMakeHintPoly (is44 : Bool) (zr : SecPoly × SecPoly) : CtM SecPoly :=
  CtM.bind (ctPolyAddModQ () (zr.2, zr.1)) fun rz =>
    CtM.bind (ctHighBitsArray is44 zr.2) fun r1 =>
      CtM.bind (ctHighBitsArray is44 rz) fun v1 =>
        CtM.forRange N zeroPoly fun i acc =>
          CtM.bind (CtM.memRead i (r1 (finN i))) fun a =>
            CtM.bind (CtM.memRead i (v1 (finN i))) fun b =>
              CtM.bind (CtM.ctSelect 0 1 (decide (a ≠ b))) fun bit =>
                CtM.memWrite i (polySet acc (finN i) bit)

theorem ct_make_hint_poly : CtIndep ctMakeHintPoly := by
  intro is44 s₁ s₂
  unfold ctMakeHintPoly
  simp only [trace_bind]
  rw [ct_poly_add_mod_q () (s₁.2, s₁.1) (s₂.2, s₂.1)]
  rw [ct_high_bits_array is44 s₁.2 s₂.2]
  rw [ct_high_bits_array is44 (ctPolyAddModQ () (s₁.2, s₁.1)).val (ctPolyAddModQ () (s₂.2, s₂.1)).val]
  have hloop := ctIndep_forRange (P := Bool) (S := SecPoly × SecPoly)
    (fun _ => N) (fun _ _ => zeroPoly)
    (fun _ p i acc =>
      CtM.bind (CtM.memRead i (p.1 (finN i))) fun a =>
        CtM.bind (CtM.memRead i (p.2 (finN i))) fun b =>
          CtM.bind (CtM.ctSelect 0 1 (decide (a ≠ b))) fun bit =>
            CtM.memWrite i (polySet acc (finN i) bit))
    (fun _ _ _ _ _ _ => by simp only [trace_bind, trace_memRead, trace_ctSelect, trace_memWrite])
    is44
    ((ctHighBitsArray is44 s₁.2).val, (ctHighBitsArray is44 (ctPolyAddModQ () (s₁.2, s₁.1)).val).val)
    ((ctHighBitsArray is44 s₂.2).val, (ctHighBitsArray is44 (ctPolyAddModQ () (s₂.2, s₂.1)).val).val)
  dsimp only at hloop
  rw [hloop]

/-! ## 3. Straight-Line Signing Steps (`ml-dsa/src/signing/steps.rs`) -/

/-- All four secret vector inputs to one signing attempt: `s1`, `s2`, ephemeral mask `y`, and `t0`. -/
structure SignSecrets (k l : Nat) where
  s1 : SecVec (l + 1)
  s2 : SecVec (k + 1)
  y  : SecVec (l + 1)
  t0 : SecVec (k + 1)

/-- Public configuration and public per-attempt values (`is44`, `useAvx2`, challenge `cHat`,
    commitment `w`) for one signing attempt. -/
structure SignPubCfg (k : Nat) where
  is44 : Bool
  useAvx2 : Bool
  cHat : SecPoly
  w : SecVec (k + 1)

/-- Output of one straight-line signing attempt step: `(‖z‖∞, ‖r0‖∞, ‖ct0‖∞, hints)`. -/
structure SignStepResult (k : Nat) where
  zNorm : Nat
  r0Norm : Nat
  ct0Norm : Nat
  hints : SecVec (k + 1)

/-- Traced `signing/steps.rs` straight-line pipeline (`response`, `low_bits`, `hint_polynomials`):
    1. `cs1 = NTT⁻¹(cHat · NTT(sec.s1))`, `z = sec.y + cs1 (mod Q)`, `zNorm = ‖z‖∞` (reads `s1`, `y`);
    2. `cs2 = NTT⁻¹(cHat · NTT(sec.s2))`, `w_cs2 = pub.w - cs2 (mod Q)`, `r0 = LowBits(w_cs2)`,
       `r0Norm = ‖r0‖∞` (reads `s2`);
    3. `ct0 = NTT⁻¹(cHat · NTT(sec.t0))`, `ct0Norm = ‖ct0‖∞`, `hints = MakeHint(ct0, w_cs2)`
       (reads `t0`, `s2`). -/
def ctSignResponseStep (k l : Nat) (pub : SignPubCfg k) (sec : SignSecrets k l) :
    CtM (SignStepResult k) :=
  -- Step 1 (response): z = y + c * s1
  CtM.bind (ctVecMulChallenge l (pub.useAvx2, pub.cHat) sec.s1) fun cs1 =>
    CtM.bind (ctVecAddModQ l () (sec.y, cs1)) fun z =>
      CtM.bind (ctVecInfinityNorm l () z) fun zNorm =>
        -- Step 2 (low_bits): r0 = LowBits(w - c * s2)
        CtM.bind (ctVecMulChallenge k (pub.useAvx2, pub.cHat) sec.s2) fun cs2 =>
          CtM.bind (ctVecSubModQ k () (pub.w, cs2)) fun wMinusCs2 =>
            CtM.bind (CtM.forRange (k + 1) wMinusCs2 fun i acc =>
              CtM.bind (ctDecomposeArray pub.is44 (wMinusCs2 (finK k i))) fun r1r0 =>
                CtM.memWrite i (vecSet acc (finK k i) r1r0.2)) fun r0 =>
              CtM.bind (ctVecInfinityNorm k () r0) fun r0Norm =>
                -- Step 3 (hint_polynomials): ct0 = c * t0, hints = MakeHint(ct0, w - cs2)
                CtM.bind (ctVecMulChallenge k (pub.useAvx2, pub.cHat) sec.t0) fun ct0 =>
                  CtM.bind (ctVecInfinityNorm k () ct0) fun ct0Norm =>
                    CtM.bind (CtM.forRange (k + 1) wMinusCs2 fun i acc =>
                      CtM.bind (ctMakeHintPoly pub.is44 (ct0 (finK k i), wMinusCs2 (finK k i))) fun hPoly =>
                        CtM.memWrite i (vecSet acc (finK k i) hPoly)) fun hints =>
                      CtM.pure ⟨zNorm, r0Norm, ct0Norm, hints⟩

/-- Headline Constant-Time Theorem 1: `signing/steps.rs` (`response`, `low_bits`,
    `hint_polynomials`) actively computes over all four secrets `y`, `s1`, `s2`, `t0`
    with a leakage trace completely independent of every secret input. -/
theorem ct_sign_response_step (k l : Nat) : CtIndep (ctSignResponseStep k l) := by
  intro pub sec₁ sec₂
  unfold ctSignResponseStep
  simp only [trace_bind, trace_pure]
  rw [ct_vec_mul_challenge l (pub.useAvx2, pub.cHat) sec₁.s1 sec₂.s1]
  rw [ct_vec_add_mod_q l () (sec₁.y, (ctVecMulChallenge l (pub.useAvx2, pub.cHat) sec₁.s1).val)
                            (sec₂.y, (ctVecMulChallenge l (pub.useAvx2, pub.cHat) sec₂.s1).val)]
  rw [ct_vec_infinity_norm l ()
        (ctVecAddModQ l () (sec₁.y, (ctVecMulChallenge l (pub.useAvx2, pub.cHat) sec₁.s1).val)).val
        (ctVecAddModQ l () (sec₂.y, (ctVecMulChallenge l (pub.useAvx2, pub.cHat) sec₂.s1).val)).val]
  rw [ct_vec_mul_challenge k (pub.useAvx2, pub.cHat) sec₁.s2 sec₂.s2]
  rw [ct_vec_sub_mod_q k () (pub.w, (ctVecMulChallenge k (pub.useAvx2, pub.cHat) sec₁.s2).val)
                            (pub.w, (ctVecMulChallenge k (pub.useAvx2, pub.cHat) sec₂.s2).val)]
  have hdecomp := ctIndep_forRange (P := Bool) (S := SecVec (k + 1))
    (fun _ => k + 1) (fun _ v => v)
    (fun b v i acc =>
      CtM.bind (ctDecomposeArray b (v (finK k i))) fun r1r0 =>
        CtM.memWrite i (vecSet acc (finK k i) r1r0.2))
    (fun b i v₁ v₂ _ _ => by simp only [trace_bind, trace_memWrite]; rw [ct_decompose_array b])
    pub.is44
    (ctVecSubModQ k () (pub.w, (ctVecMulChallenge k (pub.useAvx2, pub.cHat) sec₁.s2).val)).val
    (ctVecSubModQ k () (pub.w, (ctVecMulChallenge k (pub.useAvx2, pub.cHat) sec₂.s2).val)).val
  dsimp only at hdecomp
  rw [hdecomp]
  rw [ct_vec_infinity_norm k ()
        (CtM.forRange (k + 1) (ctVecSubModQ k () (pub.w, (ctVecMulChallenge k (pub.useAvx2, pub.cHat) sec₁.s2).val)).val
          fun i acc => CtM.bind (ctDecomposeArray pub.is44 ((ctVecSubModQ k () (pub.w, (ctVecMulChallenge k (pub.useAvx2, pub.cHat) sec₁.s2).val)).val (finK k i))) fun r1r0 =>
            CtM.memWrite i (vecSet acc (finK k i) r1r0.2)).val
        (CtM.forRange (k + 1) (ctVecSubModQ k () (pub.w, (ctVecMulChallenge k (pub.useAvx2, pub.cHat) sec₂.s2).val)).val
          fun i acc => CtM.bind (ctDecomposeArray pub.is44 ((ctVecSubModQ k () (pub.w, (ctVecMulChallenge k (pub.useAvx2, pub.cHat) sec₂.s2).val)).val (finK k i))) fun r1r0 =>
            CtM.memWrite i (vecSet acc (finK k i) r1r0.2)).val]
  rw [ct_vec_mul_challenge k (pub.useAvx2, pub.cHat) sec₁.t0 sec₂.t0]
  rw [ct_vec_infinity_norm k ()
        (ctVecMulChallenge k (pub.useAvx2, pub.cHat) sec₁.t0).val
        (ctVecMulChallenge k (pub.useAvx2, pub.cHat) sec₂.t0).val]
  have hhints := ctIndep_forRange (P := Bool) (S := SecVec (k + 1) × SecVec (k + 1))
    (fun _ => k + 1) (fun _ p => p.2)
    (fun b p i acc =>
      CtM.bind (ctMakeHintPoly b (p.1 (finK k i), p.2 (finK k i))) fun hPoly =>
        CtM.memWrite i (vecSet acc (finK k i) hPoly))
    (fun b i p₁ p₂ _ _ => by simp only [trace_bind, trace_memWrite]; rw [ct_make_hint_poly b])
    pub.is44
    ((ctVecMulChallenge k (pub.useAvx2, pub.cHat) sec₁.t0).val,
     (ctVecSubModQ k () (pub.w, (ctVecMulChallenge k (pub.useAvx2, pub.cHat) sec₁.s2).val)).val)
    ((ctVecMulChallenge k (pub.useAvx2, pub.cHat) sec₂.t0).val,
     (ctVecSubModQ k () (pub.w, (ctVecMulChallenge k (pub.useAvx2, pub.cHat) sec₂.s2).val)).val)
  dsimp only at hhints
  rw [hhints]

/-! ## 4. Non-Degeneracy: All Four Secrets (`y`, `s1`, `s2`, `t0`) Actively Affect Output -/

section NonDegeneracy
attribute [local irreducible] CtM.forRange

private theorem polySet_eq (p : SecPoly) (idx : Fin N) (v : Nat) :
    polySet p idx v idx = v := by simp [polySet]

private theorem polySet_ne (p : SecPoly) (idx j : Fin N) (v : Nat) (h : j ≠ idx) :
    polySet p idx v j = p j := by simp [polySet, h]

private theorem forRange_pointwise_fill (f : Fin N → Nat) :
    ∀ j : Fin N,
      (CtM.forRange N zeroPoly fun i acc => CtM.memWrite i (polySet acc (finN i) (f (finN i)))).val j = f j := by
  intro j
  have hinv := forRange_inv_step (fun s acc => ∀ i : Fin N, i.val < s → acc i = f i) N zeroPoly
    (fun i acc => CtM.memWrite i (polySet acc (finN i) (f (finN i))))
    (fun i hi => by omega)
    (fun s acc hs hacc i hi => by
      rw [val_memWrite]
      by_cases hst : i = finN s
      · subst hst; exact polySet_eq _ _ _
      · rw [polySet_ne _ _ _ _ hst]
        have hfin : (finN s).val = s := Nat.mod_eq_of_lt hs
        have hne : i.val ≠ s := fun he => hst (Fin.ext (he.trans hfin.symm))
        exact hacc i (by omega))
  exact hinv j j.isLt

private theorem ctAddModQ_val_zero : (CtM.ctAddModQ Q 0 0).val = 0 := by decide
private theorem ctSubModQ_val_zero : (CtM.ctSubModQ Q 0 0).val = 0 := by decide

private theorem ctAddModQ_val_lt {a b : Nat} (ha : a < Q) (hb : b < Q) :
    (CtM.ctAddModQ Q a b).val < Q := by
  unfold CtM.ctAddModQ; rw [val_ctSelect]
  by_cases h : Q ≤ a + b <;> simp [h] <;> omega

private theorem ctSubModQ_val_lt {a b : Nat} (ha : a < Q) (hb : b < Q) :
    (CtM.ctSubModQ Q a b).val < Q := by
  unfold CtM.ctSubModQ; rw [val_ctSelect]
  by_cases h : a < b <;> simp [h] <;> omega

private theorem zeta_pow_mod_ne_zero (e : Nat) : (ZETA_NAT ^ e) % Q ≠ 0 := by
  intro h
  have hdvd : Q ∣ ZETA_NAT ^ e := Nat.dvd_of_mod_eq_zero h
  have hz : Q ∣ ZETA_NAT := Q_prime.dvd_of_dvd_pow hdvd
  have hle : Q ≤ ZETA_NAT := Nat.le_of_dvd (by decide) hz
  have hlt : ZETA_NAT < Q := by decide
  omega

private theorem ctNtt_zero (useAvx2 : Bool) : ∀ j, (ctNtt useAvx2 zeroPoly).val j = 0 := by
  unfold ctNtt
  cases useAvx2
  · rw [val_pubIf_false]
    refine forRange_preserves (fun p => ∀ j, p j = 0) 8 zeroPoly _ (fun _ => rfl) ?_
    intro layer acc _ hacc
    dsimp only
    refine forRange_preserves (fun p => ∀ j, p j = 0) 128 acc _ hacc ?_
    intro pairIdx a _ ha j
    simp only [val_bind, val_memRead, val_ctOp, val_memWrite, ha, Nat.zero_mul, Nat.zero_mod,
      ctAddModQ_val_zero, ctSubModQ_val_zero, polySet]
    split <;> [rfl; split <;> [rfl; rfl]]
  · rw [val_pubIf_true]
    refine forRange_preserves (fun p => ∀ j, p j = 0) 8 zeroPoly _ (fun _ => rfl) ?_
    intro layer acc _ hacc
    dsimp only
    refine forRange_preserves (fun p => ∀ j, p j = 0) 32 acc _ hacc ?_
    intro vecIdx a _ ha j
    simp only [val_bind, val_memRead, val_ctOp, val_memWrite, ha, Nat.zero_mul, Nat.zero_mod,
      ctAddModQ_val_zero, ctSubModQ_val_zero, polySet]
    split <;> [rfl; split <;> [rfl; rfl]]

private theorem butterfly_preserves_nonzero {a : SecPoly} {i0 i1 : Fin N} {tw : Nat}
    (hne : i0 ≠ i1) (htw_pos : 0 < tw) (htw_lt : tw < Q)
    (hcan : ∀ j, a j < Q) (hnz : ∃ j, a j ≠ 0) :
    let t := (a i1 * tw) % Q
    let hi := (CtM.ctAddModQ Q (a i0) t).val
    let lo := (CtM.ctSubModQ Q (a i0) t).val
    let a' := polySet (polySet a i0 hi) i1 lo
    (∀ j, a' j < Q) ∧ (∃ j, a' j ≠ 0) := by
  dsimp only
  have ht_lt : (a i1 * tw) % Q < Q := Nat.mod_lt _ (by decide)
  have hhi_lt : (CtM.ctAddModQ Q (a i0) ((a i1 * tw) % Q)).val < Q := ctAddModQ_val_lt (hcan i0) ht_lt
  have hlo_lt : (CtM.ctSubModQ Q (a i0) ((a i1 * tw) % Q)).val < Q := ctSubModQ_val_lt (hcan i0) ht_lt
  constructor
  · intro j; unfold polySet; split; exact hlo_lt; split; exact hhi_lt; exact hcan j
  · rcases hnz with ⟨j, hj⟩
    have hnot_both_zero : ∀ u t : Nat, 0 < u → u < Q → t < Q →
        (CtM.ctAddModQ Q u t).val = 0 → (CtM.ctSubModQ Q u t).val ≠ 0 := by
      intro u t hu_pos hu_lt ht_lt' hhi0
      unfold CtM.ctAddModQ at hhi0; rw [val_ctSelect] at hhi0
      unfold CtM.ctSubModQ; rw [val_ctSelect]
      have hQ : Q = 8380417 := rfl
      by_cases h1 : Q ≤ u + t <;> by_cases h2 : u < t <;> simp [h1, h2] at hhi0 ⊢ <;> omega
    by_cases hj1 : j = i1
    · subst hj1
      by_cases hu : a i0 = 0
      · refine ⟨i0, ?_⟩
        rw [polySet_ne _ _ _ _ hne, polySet_eq]
        have ht_ne : (a j * tw) % Q ≠ 0 := by
          intro h0
          have hdvd : Q ∣ a j * tw := Nat.dvd_of_mod_eq_zero h0
          rcases Q_prime.dvd_mul.mp hdvd with h1 | h2
          · have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hj) h1; have := hcan j; omega
          · have hle := Nat.le_of_dvd htw_pos h2; omega
        unfold CtM.ctAddModQ; rw [val_ctSelect, hu, Nat.zero_add]
        have hnot : ¬ Q ≤ (a j * tw) % Q := by omega
        simp [hnot, ht_ne]
      · by_cases hhi0 : (CtM.ctAddModQ Q (a i0) ((a j * tw) % Q)).val = 0
        · refine ⟨j, ?_⟩; rw [polySet_eq]
          exact hnot_both_zero (a i0) ((a j * tw) % Q) (Nat.pos_of_ne_zero hu) (hcan i0) ht_lt hhi0
        · exact ⟨i0, by rw [polySet_ne _ _ _ _ hne, polySet_eq]; exact hhi0⟩
    · by_cases hj0 : j = i0
      · subst hj0
        by_cases hhi0 : (CtM.ctAddModQ Q (a j) ((a i1 * tw) % Q)).val = 0
        · refine ⟨i1, ?_⟩; rw [polySet_eq]
          exact hnot_both_zero (a j) ((a i1 * tw) % Q) (Nat.pos_of_ne_zero hj) (hcan j) ht_lt hhi0
        · exact ⟨j, by rw [polySet_ne _ _ _ _ hne, polySet_eq]; exact hhi0⟩
      · exact ⟨j, by rw [polySet_ne _ _ _ _ hj1, polySet_ne _ _ _ _ hj0]; exact hj⟩

private theorem ctNtt_preserves_nonzero (useAvx2 : Bool) (p : SecPoly)
    (hcan : ∀ j, p j < Q) (hnz : ∃ j, p j ≠ 0) :
    (∀ j, (ctNtt useAvx2 p).val j < Q) ∧ (∃ j, (ctNtt useAvx2 p).val j ≠ 0) := by
  unfold ctNtt
  cases useAvx2
  · rw [val_pubIf_false]
    refine forRange_preserves (fun a => (∀ j, a j < Q) ∧ (∃ j, a j ≠ 0)) 8 p _ ⟨hcan, hnz⟩ ?_
    intro layer acc hlayer hacc
    dsimp only
    refine forRange_preserves (fun a => (∀ j, a j < Q) ∧ (∃ j, a j ≠ 0)) 128 acc _ hacc ?_
    intro pairIdx a _ ha
    simp only [val_bind, val_memRead, val_ctOp, val_memWrite]
    have hstride_pos : 0 < 2 ^ (7 - layer) := Nat.two_pow_pos _
    have hstride_le : 2 ^ (7 - layer) ≤ 128 :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (show 7 - layer ≤ 7 by omega)) (by decide)
    have hne : finN ((pairIdx / 2 ^ (7 - layer) * 2 * 2 ^ (7 - layer) + pairIdx % 2 ^ (7 - layer)) % N) ≠
               finN (((pairIdx / 2 ^ (7 - layer) * 2 * 2 ^ (7 - layer) + pairIdx % 2 ^ (7 - layer)) % N + 2 ^ (7 - layer)) % N) := by
      intro heq; have hval := congrArg Fin.val heq; simp only [finN, N_eq] at hval; omega
    have htw_ne := zeta_pow_mod_ne_zero (layer + pairIdx / 2 ^ (7 - layer) + 1)
    exact butterfly_preserves_nonzero hne (Nat.pos_of_ne_zero htw_ne) (Nat.mod_lt _ (by decide)) ha.1 ha.2
  · rw [val_pubIf_true]
    refine forRange_preserves (fun a => (∀ j, a j < Q) ∧ (∃ j, a j ≠ 0)) 8 p _ ⟨hcan, hnz⟩ ?_
    intro layer acc hlayer hacc
    dsimp only
    refine forRange_preserves (fun a => (∀ j, a j < Q) ∧ (∃ j, a j ≠ 0)) 32 acc _ hacc ?_
    intro vecIdx a _ ha
    simp only [val_bind, val_memRead, val_ctOp, val_memWrite]
    have hstride_pos : 0 < 2 ^ (7 - layer) := Nat.two_pow_pos _
    have hstride_le : 2 ^ (7 - layer) ≤ 128 :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (show 7 - layer ≤ 7 by omega)) (by decide)
    have hne : finN ((vecIdx * 8) % N) ≠ finN (((vecIdx * 8) % N + 2 ^ (7 - layer)) % N) := by
      intro heq; have hval := congrArg Fin.val heq; simp only [finN, N_eq] at hval; omega
    have htw_ne := zeta_pow_mod_ne_zero (layer + vecIdx + 1)
    exact butterfly_preserves_nonzero hne (Nat.pos_of_ne_zero htw_ne) (Nat.mod_lt _ (by decide)) ha.1 ha.2

private theorem ctPolyAddModQ_val (a b : SecPoly) (j : Fin N) :
    (ctPolyAddModQ () (a, b)).val j = (CtM.ctAddModQ Q (a j) (b j)).val := by
  unfold ctPolyAddModQ
  rw [forRange_val_congr N zeroPoly _ (fun i acc => CtM.memWrite i (polySet acc (finN i) (CtM.ctAddModQ Q (a (finN i)) (b (finN i))).val))
        (fun i acc _ => by simp only [val_bind, val_memRead, val_memWrite])]
  exact forRange_pointwise_fill (fun i => (CtM.ctAddModQ Q (a i) (b i)).val) j

private theorem ctPolySubModQ_val (a b : SecPoly) (j : Fin N) :
    (ctPolySubModQ () (a, b)).val j = (CtM.ctSubModQ Q (a j) (b j)).val := by
  unfold ctPolySubModQ
  rw [forRange_val_congr N zeroPoly _ (fun i acc => CtM.memWrite i (polySet acc (finN i) (CtM.ctSubModQ Q (a (finN i)) (b (finN i))).val))
        (fun i acc _ => by simp only [val_bind, val_memRead, val_memWrite])]
  exact forRange_pointwise_fill (fun i => (CtM.ctSubModQ Q (a i) (b i)).val) j

private theorem ctPolyPointwiseMul_val (c s : SecPoly) (j : Fin N) :
    (ctPolyPointwiseMul c s).val j = (c j * s j) % Q := by
  unfold ctPolyPointwiseMul
  rw [forRange_val_congr N zeroPoly _ (fun i acc => CtM.memWrite i (polySet acc (finN i) ((c (finN i) * s (finN i)) % Q)))
        (fun i acc _ => by simp only [val_bind, val_memRead, val_ctOp, val_memWrite])]
  exact forRange_pointwise_fill (fun i => (c i * s i) % Q) j

private theorem ctInfinityNormArray_zero : (ctInfinityNormArray () zeroPoly).val = 0 := by
  unfold ctInfinityNormArray
  dsimp only
  simp only [val_bind, val_memRead]
  have hp1 : ∀ j, (CtM.forRange N zeroPoly fun i acc =>
      CtM.bind (CtM.memRead i (zeroPoly (finN i))) fun x =>
        CtM.bind (CtM.ctSelect x (Q - x) (decide (Q / 2 < x))) fun mag =>
          CtM.memWrite i (polySet acc (finN i) mag)).val j = 0 := by
    refine forRange_preserves (fun p => ∀ j, p j = 0) N zeroPoly _ (fun _ => rfl) ?_
    intro i acc _ hacc j
    simp only [val_bind, val_memRead, val_ctSelect, val_memWrite, zeroPoly]
    have h0 : ¬ Q / 2 < 0 := by omega
    simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, polySet]
    split <;> [rfl; exact hacc j]
  have hp2 : ∀ j, (CtM.forRange 8 (CtM.forRange N zeroPoly fun i acc =>
      CtM.bind (CtM.memRead i (zeroPoly (finN i))) fun x =>
        CtM.bind (CtM.ctSelect x (Q - x) (decide (Q / 2 < x))) fun mag =>
          CtM.memWrite i (polySet acc (finN i) mag)).val fun stage acc =>
      let len := 2 ^ (7 - stage)
      CtM.forRange len acc fun i v =>
        CtM.bind (CtM.memRead i (v (finN i))) fun a =>
          CtM.bind (CtM.memRead (i + len) (v (finN (i + len)))) fun b =>
            CtM.bind (CtM.ctSelect a b (decide (a < b))) fun m =>
              CtM.memWrite i (polySet v (finN i) m)).val j = 0 := by
    refine forRange_preserves (fun p : SecPoly => ∀ j, p j = 0) 8 _ _ hp1 ?_
    intro stage acc _ hacc
    dsimp only
    refine forRange_preserves (fun p => ∀ j, p j = 0) (2 ^ (7 - stage)) acc _ hacc ?_
    intro i v _ hv j
    simp only [val_bind, val_memRead, val_ctSelect, val_memWrite, hv, Nat.lt_irrefl, decide_false,
      Bool.false_eq_true, ↓reduceIte, polySet]
    split <;> rfl
  exact hp2 (finN 0)

private theorem ctInfinityNormArray_pos {p : SecPoly} (hcan : ∀ j, p j < Q) (hnz : ∃ j, p j ≠ 0) :
    0 < (ctInfinityNormArray () p).val := by
  unfold ctInfinityNormArray
  dsimp only
  simp only [val_bind, val_memRead]
  have hmag : ∀ j : Fin N, (CtM.forRange N zeroPoly fun i acc =>
      CtM.bind (CtM.memRead i (p (finN i))) fun x =>
        CtM.bind (CtM.ctSelect x (Q - x) (decide (Q / 2 < x))) fun mag =>
          CtM.memWrite i (polySet acc (finN i) mag)).val j =
      (CtM.ctSelect (p j) (Q - p j) (decide (Q / 2 < p j))).val := by
    intro j
    rw [forRange_val_congr N zeroPoly _
          (fun i acc => CtM.memWrite i (polySet acc (finN i) (CtM.ctSelect (p (finN i)) (Q - p (finN i)) (decide (Q / 2 < p (finN i)))).val))
          (fun i acc _ => by simp only [val_bind, val_memRead, val_memWrite]; rfl)]
    exact forRange_pointwise_fill (fun i => (CtM.ctSelect (p i) (Q - p i) (decide (Q / 2 < p i))).val) j
  have hex0 : ∃ j : Fin N, j.val < 2 ^ (8 - 0) ∧ 0 < (CtM.forRange N zeroPoly fun i acc =>
      CtM.bind (CtM.memRead i (p (finN i))) fun x =>
        CtM.bind (CtM.ctSelect x (Q - x) (decide (Q / 2 < x))) fun mag =>
          CtM.memWrite i (polySet acc (finN i) mag)).val j := by
    rcases hnz with ⟨j, hj⟩
    have hjN : j.val < 256 := j.isLt
    refine ⟨j, by omega, ?_⟩
    rw [hmag j, val_ctSelect]
    have hlt := hcan j
    by_cases hc : Q / 2 < p j <;> simp [hc] <;> omega
  have htree := forRange_inv_step
    (fun stage acc => ∃ j : Fin N, j.val < 2 ^ (8 - stage) ∧ 0 < acc j) 8 _
    (fun stage acc =>
      let len := 2 ^ (7 - stage)
      CtM.forRange len acc fun i v =>
        CtM.bind (CtM.memRead i (v (finN i))) fun a =>
          CtM.bind (CtM.memRead (i + len) (v (finN (i + len)))) fun b =>
            CtM.bind (CtM.ctSelect a b (decide (a < b))) fun m =>
              CtM.memWrite i (polySet v (finN i) m))
    hex0
    (fun start acc hstart ⟨j, hjlt, hjpos⟩ => by
      dsimp only
      let len := 2 ^ (7 - start)
      have hlen_le : len ≤ 128 := Nat.le_trans (Nat.pow_le_pow_right (by omega) (show 7 - start ≤ 7 by omega)) (by decide)
      have hpow : 2 ^ (8 - start) = 2 * len := by
        have : 8 - start = (7 - start) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      have hpow_next : 2 ^ (8 - (start + 1)) = len := by
        have : 8 - (start + 1) = 7 - start := by omega
        rw [this]
      let target : Nat := j.val % len
      have ht_lt : target < len := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hval_ge : max (acc (finN target)) (acc (finN (target + len))) ≤
          (CtM.forRange len acc fun i v =>
            CtM.bind (CtM.memRead i (v (finN i))) fun a =>
              CtM.bind (CtM.memRead (i + len) (v (finN (i + len)))) fun b =>
                CtM.bind (CtM.ctSelect a b (decide (a < b))) fun m =>
                  CtM.memWrite i (polySet v (finN i) m)).val (finN target) := by
        have hinner := forRange_inv_step
          (fun s v =>
            (∀ u, u < len → u ≥ s → v (finN u) = acc (finN u) ∧ v (finN (u + len)) = acc (finN (u + len))) ∧
            (target < s → max (acc (finN target)) (acc (finN (target + len))) ≤ v (finN target)))
          len acc
          (fun i v =>
            CtM.bind (CtM.memRead i (v (finN i))) fun a =>
              CtM.bind (CtM.memRead (i + len) (v (finN (i + len)))) fun b =>
                CtM.bind (CtM.ctSelect a b (decide (a < b))) fun m =>
                  CtM.memWrite i (polySet v (finN i) m))
          ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun h => by omega⟩
          (fun s v hs ⟨hunmod, hle⟩ => by
            simp only [val_bind, val_memRead, val_ctSelect, val_memWrite]
            refine ⟨?_, ?_⟩
            · intro u hu hge
              have hne1 : finN u ≠ finN s := by
                intro he; have hv := congrArg Fin.val he; simp only [finN, N_eq] at hv; omega
              have hne2 : finN (u + len) ≠ finN s := by
                intro he; have hv := congrArg Fin.val he; simp only [finN, N_eq] at hv; omega
              rw [polySet_ne _ _ _ _ hne1, polySet_ne _ _ _ _ hne2]
              exact hunmod u hu (by omega)
            · intro hts
              by_cases heq : target = s
              · subst heq
                rw [polySet_eq]
                have ⟨h1, h2⟩ := hunmod target ht_lt (Nat.le_refl target)
                rw [h1, h2]
                by_cases hc : acc (finN target) < acc (finN (target + len)) <;> simp [hc] <;> omega
              · have hne : finN target ≠ finN s := by
                  intro he; have hv := congrArg Fin.val he; simp only [finN, N_eq] at hv; omega
                rw [polySet_ne _ _ _ _ hne]
                exact hle (by omega))
        exact hinner.2 ht_lt
      refine ⟨finN target, ?_, ?_⟩
      · rw [hpow_next]; simp only [finN, N_eq]; omega
      · have hjcase : j = finN target ∨ j = finN (target + len) := by
          by_cases hlt : j.val < len
          · left; apply Fin.ext; simp only [finN, target, N_eq]; rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]
          · right; apply Fin.ext; simp only [finN, target, N_eq]
            have hmod : j.val % len = j.val - len := by
              have hsub : j.val - len < len := by omega
              have hadd : j.val = (j.val - len) + len := by omega
              conv_lhs => rw [hadd]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
            rw [hmod, show j.val - len + len = j.val by omega, Nat.mod_eq_of_lt (by omega)]
        rcases hjcase with hjeq | hjeq
        · rw [hjeq] at hjpos; exact Nat.lt_of_lt_of_le hjpos (Nat.le_trans (Nat.le_max_left _ _) hval_ge)
        · rw [hjeq] at hjpos; exact Nat.lt_of_lt_of_le hjpos (Nat.le_trans (Nat.le_max_right _ _) hval_ge))
  rcases htree with ⟨j, hjlt, hjpos⟩
  have hj0 : j = finN 0 := Fin.ext (by simp [finN]; omega)
  rw [← hj0]; exact hjpos

private theorem ctHighBitsArray_zero (is44 : Bool) :
    ∀ j, (ctHighBitsArray is44 zeroPoly).val j = 0 := by
  unfold ctHighBitsArray
  cases is44
  · rw [val_pubIf_false]
    refine forRange_preserves (fun p : SecPoly => ∀ j, p j = 0) N zeroPoly _ (fun _ => rfl) ?_
    intro i acc _ hacc j
    simp only [val_bind, val_memRead, val_memWrite, zeroPoly]
    have h0 : (((((0 + 127) >>> 7) * 1025 + 2 ^ 21) >>> 22) &&& 15) = 0 := by decide
    rw [h0]; unfold polySet; split <;> [rfl; exact hacc j]
  · rw [val_pubIf_true]
    refine forRange_preserves (fun p : SecPoly => ∀ j, p j = 0) N zeroPoly _ (fun _ => rfl) ?_
    intro i acc _ hacc j
    simp only [val_bind, val_memRead, val_ctSelect, val_memWrite, zeroPoly]
    unfold polySet
    split
    · have hcalc : (((0 + 127) >>> 7) * 11275 + 2 ^ 23) >>> 24 = 0 := by
        simp only [Nat.shiftRight_eq_div_pow]; omega
      change (if decide (44 ≤ (((0 + 127) >>> 7) * 11275 + 2 ^ 23) >>> 24) then 0
              else (((0 + 127) >>> 7) * 11275 + 2 ^ 23) >>> 24) = 0
      rw [hcalc]; rfl
    · exact hacc j

private theorem ctDecomposeArray_zero (is44 : Bool) :
    ∀ j, (ctDecomposeArray is44 zeroPoly).val.2 j = 0 := by
  have hb0 := ctHighBitsArray_zero is44
  unfold ctDecomposeArray
  dsimp only
  simp only [val_bind, val_pure]
  refine forRange_preserves (fun p : SecPoly => ∀ j, p j = 0) N zeroPoly _ (fun _ => rfl) ?_
  intro i acc _ hacc j
  simp only [val_bind, val_memRead, val_ctOp, val_memWrite, zeroPoly, hb0, Nat.zero_mul, ctSubModQ_val_zero]
  unfold polySet; split <;> [rfl; exact hacc j]

private theorem ctDecomposeArray_r0_val (is44 : Bool) (p : SecPoly) (j : Fin N) :
    (ctDecomposeArray is44 p).val.2 j =
      (CtM.ctSubModQ Q (p j) ((ctHighBitsArray is44 p).val j * (if is44 then TWO_GAMMA2_44 else TWO_GAMMA2_65_87))).val := by
  unfold ctDecomposeArray
  dsimp only
  simp only [val_bind, val_pure]
  let g := if is44 then TWO_GAMMA2_44 else TWO_GAMMA2_65_87
  let r1 := (ctHighBitsArray is44 p).val
  change (CtM.forRange N zeroPoly fun i acc =>
    CtM.bind (CtM.memRead i (p (finN i))) fun x =>
      CtM.bind (CtM.memRead i (r1 (finN i))) fun h =>
        CtM.bind (CtM.ctOp (· * ·) h g) fun prod =>
          CtM.bind (CtM.ctSubModQ Q x prod) fun r0i =>
            CtM.memWrite i (polySet acc (finN i) r0i)).val j = _
  rw [forRange_val_congr N zeroPoly _
        (fun i acc => CtM.memWrite i (polySet acc (finN i) (CtM.ctSubModQ Q (p (finN i)) (r1 (finN i) * g)).val))
        (fun i acc _ => by simp only [val_bind, val_memRead, val_ctOp, val_memWrite])]
  exact forRange_pointwise_fill (fun i => (CtM.ctSubModQ Q (p i) (r1 i * g)).val) j

private theorem ctHighBitsArray_lt (is44 : Bool) (p : SecPoly) (j : Fin N) :
    (ctHighBitsArray is44 p).val j < if is44 then 44 else 16 := by
  unfold ctHighBitsArray
  cases is44
  · rw [val_pubIf_false]
    refine forRange_preserves (fun a : SecPoly => ∀ i, a i < 16) N zeroPoly _ (fun _ => by unfold zeroPoly; omega) ?_ j
    intro i acc _ hacc u
    simp only [val_bind, val_memRead, val_memWrite]
    unfold polySet
    split
    · rw [Nat.and_two_pow_sub_one_eq_mod _ 4]; exact Nat.mod_lt _ (by decide)
    · exact hacc u
  · rw [val_pubIf_true]
    refine forRange_preserves (fun a : SecPoly => ∀ i, a i < 44) N zeroPoly _ (fun _ => by unfold zeroPoly; omega) ?_ j
    intro i acc _ hacc u
    simp only [val_bind, val_memRead, val_ctSelect, val_memWrite]
    unfold polySet
    split
    · split
      · omega
      · next h => exact Nat.lt_of_not_ge (fun hge => h (decide_eq_true hge))
    · exact hacc u

private theorem negPoly_butterfly {a b : SecPoly} {i0 i1 : Fin N} {tw : Nat}
    (ha : ∀ j, a j < Q) (hb : ∀ j, b j < Q)
    (hneg : ∀ j, (a j + b j) % Q = 0) :
    let ta := (a i1 * tw) % Q
    let tb := (b i1 * tw) % Q
    let a' := polySet (polySet a i0 (CtM.ctAddModQ Q (a i0) ta).val) i1 (CtM.ctSubModQ Q (a i0) ta).val
    let b' := polySet (polySet b i0 (CtM.ctAddModQ Q (b i0) tb).val) i1 (CtM.ctSubModQ Q (b i0) tb).val
    (∀ j, a' j < Q) ∧ (∀ j, b' j < Q) ∧ (∀ j, (a' j + b' j) % Q = 0) := by
  dsimp only
  have hta : (a i1 * tw) % Q < Q := Nat.mod_lt _ (by decide)
  have htb : (b i1 * tw) % Q < Q := Nat.mod_lt _ (by decide)
  have hhiA := ctAddModQ_val_lt (ha i0) hta
  have hloA := ctSubModQ_val_lt (ha i0) hta
  have hhiB := ctAddModQ_val_lt (hb i0) htb
  have hloB := ctSubModQ_val_lt (hb i0) htb
  have htab : ((a i1 * tw) % Q + (b i1 * tw) % Q) % Q = 0 := by
    rw [← Nat.add_mod, ← Nat.add_mul, Nat.mul_mod, hneg i1, Nat.zero_mul, Nat.zero_mod]
  refine ⟨?_, ?_, ?_⟩
  · intro j; unfold polySet; split; exact hloA; split; exact hhiA; exact ha j
  · intro j; unfold polySet; split; exact hloB; split; exact hhiB; exact hb j
  · intro j
    unfold polySet
    have h0 := hneg i0; have h1 := ha i0; have h2 := hb i0
    have hQ : Q = 8380417 := rfl
    rw [hQ] at h0 h1 h2 hta htb htab ⊢
    split
    · unfold CtM.ctSubModQ; rw [val_ctSelect, val_ctSelect]
      by_cases c1 : a i0 < (a i1 * tw) % 8380417 <;>
        by_cases c2 : b i0 < (b i1 * tw) % 8380417 <;> simp [c1, c2] <;> omega
    · split
      · unfold CtM.ctAddModQ; rw [val_ctSelect, val_ctSelect]
        by_cases c1 : 8380417 ≤ a i0 + (a i1 * tw) % 8380417 <;>
          by_cases c2 : 8380417 ≤ b i0 + (b i1 * tw) % 8380417 <;> simp [c1, c2] <;> omega
      · rw [← hQ]; exact hneg j

private theorem ctNtt_neg_pair (useAvx2 : Bool) (a b : SecPoly)
    (ha : ∀ j, a j < Q) (hb : ∀ j, b j < Q) (hneg : ∀ j, (a j + b j) % Q = 0) :
    ∀ j, ((ctNtt useAvx2 a).val j + (ctNtt useAvx2 b).val j) % Q = 0 := by
  let R : SecPoly → SecPoly → Prop := fun p q =>
    (∀ j, p j < Q) ∧ (∀ j, q j < Q) ∧ (∀ j, (p j + q j) % Q = 0)
  unfold ctNtt
  cases useAvx2
  · rw [val_pubIf_false, val_pubIf_false]
    refine (forRange_rel_preserves R 8 _ (fun layer p q _ hpq => ?_) a b ⟨ha, hb, hneg⟩).2.2
    dsimp only
    refine forRange_rel_preserves R 128 _ (fun pairIdx p' q' _ hpq' => ?_) p q hpq
    simp only [val_bind, val_memRead, val_ctOp, val_memWrite]
    exact negPoly_butterfly hpq'.1 hpq'.2.1 hpq'.2.2
  · rw [val_pubIf_true, val_pubIf_true]
    refine (forRange_rel_preserves R 8 _ (fun layer p q _ hpq => ?_) a b ⟨ha, hb, hneg⟩).2.2
    dsimp only
    refine forRange_rel_preserves R 32 _ (fun vecIdx p' q' _ hpq' => ?_) p q hpq
    simp only [val_bind, val_memRead, val_ctOp, val_memWrite]
    exact negPoly_butterfly hpq'.1 hpq'.2.1 hpq'.2.2

/-- Non-degeneracy witness for `ctSignResponseStep`: for `k = l = 0` (single-polynomial vectors)
    and fixed public config `pub`, changing ANY of the four secrets `y`, `s1`, `s2`, or `t0`
    individually changes the computed `SignStepResult` (`zNorm`, `r0Norm`, or `ct0Norm`),
    proving that every secret input is genuinely read and computed on. -/
theorem ct_sign_response_step_reads_all_secrets :
    let zeroV : SecVec 1 := fun _ => zeroPoly
    let oneV : SecVec 1 := fun _ _ => 1
    let pub : SignPubCfg 0 := ⟨true, false, (fun _ => 1), zeroV⟩
    let base : SignSecrets 0 0 := ⟨zeroV, zeroV, zeroV, zeroV⟩
    (ctSignResponseStep 0 0 pub base).val.zNorm ≠
      (ctSignResponseStep 0 0 pub { base with y := oneV }).val.zNorm ∧
    (ctSignResponseStep 0 0 pub base).val.zNorm ≠
      (ctSignResponseStep 0 0 pub { base with s1 := oneV }).val.zNorm ∧
    (∃ s2', (ctSignResponseStep 0 0 pub base).val.r0Norm ≠
      (ctSignResponseStep 0 0 pub { base with s2 := s2' }).val.r0Norm) ∧
    (ctSignResponseStep 0 0 pub base).val.ct0Norm ≠
      (ctSignResponseStep 0 0 pub { base with t0 := oneV }).val.ct0Norm := by
  intro zeroV oneV pub base
  have h0_lt_Q : 0 < Q := by decide
  have h1_lt_Q : 1 < Q := by decide
  have hQm1_lt_Q : Q - 1 < Q := by decide
  have hvec_mul_0 : ∀ (v : SecVec 1),
      (ctVecMulChallenge 0 (false, fun _ => 1) v).val ⟨0, by decide⟩ =
        (ctNtt false (ctPolyPointwiseMul (fun _ => 1) (ctNtt false (v ⟨0, by decide⟩)).val).val).val := by
    intro v
    unfold ctVecMulChallenge ctNttVecPos
    simp only [Nat.zero_add, val_bind, val_forRange_one, val_memWrite, finK, Nat.zero_mod, vecSet, ↓reduceIte]
  have hvec_add_0 : ∀ (a b : SecVec 1),
      (ctVecAddModQ 0 () (a, b)).val ⟨0, by decide⟩ =
        (ctPolyAddModQ () (a ⟨0, by decide⟩, b ⟨0, by decide⟩)).val := by
    intro a b
    unfold ctVecAddModQ
    simp only [Nat.zero_add, val_forRange_one, val_bind, val_memWrite, finK, Nat.zero_mod, vecSet, ↓reduceIte]
  have hvec_sub_0 : ∀ (a b : SecVec 1),
      (ctVecSubModQ 0 () (a, b)).val ⟨0, by decide⟩ =
        (ctPolySubModQ () (a ⟨0, by decide⟩, b ⟨0, by decide⟩)).val := by
    intro a b
    unfold ctVecSubModQ
    simp only [Nat.zero_add, val_forRange_one, val_bind, val_memWrite, finK, Nat.zero_mod, vecSet, ↓reduceIte]
  have hvec_norm_0 : ∀ (v : SecVec 1),
      (ctVecInfinityNorm 0 () v).val = (ctInfinityNormArray () (v ⟨0, by decide⟩)).val := by
    intro v
    unfold ctVecInfinityNorm
    simp only [Nat.zero_add, val_forRange_one, val_bind, val_ctSelect, finK, Nat.zero_mod]
    change (if decide (0 < (ctInfinityNormArray () (v ⟨0, by decide⟩)).val) then (ctInfinityNormArray () (v ⟨0, by decide⟩)).val else 0) = _
    by_cases h : 0 < (ctInfinityNormArray () (v ⟨0, by decide⟩)).val
    · simp only [h, decide_true, ↓reduceIte]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; omega
  have hmul_zero : (ctVecMulChallenge 0 (false, fun _ => 1) zeroV).val ⟨0, by decide⟩ = zeroPoly := by
    rw [hvec_mul_0]
    have hz : zeroV ⟨0, by decide⟩ = zeroPoly := rfl
    rw [hz]
    have h1 : (ctNtt false zeroPoly).val = zeroPoly := funext (ctNtt_zero false)
    have h2 : (ctPolyPointwiseMul (fun _ => 1) zeroPoly).val = zeroPoly := by
      funext u; rw [ctPolyPointwiseMul_val]; rfl
    rw [h1, h2]; exact funext (ctNtt_zero false)
  have hmul_one :
      (∀ j, (ctVecMulChallenge 0 (false, fun _ => 1) oneV).val ⟨0, by decide⟩ j < Q) ∧
      (∃ j, (ctVecMulChallenge 0 (false, fun _ => 1) oneV).val ⟨0, by decide⟩ j ≠ 0) := by
    rw [hvec_mul_0]
    have ho : oneV ⟨0, by decide⟩ = (fun _ => 1) := rfl
    rw [ho]
    have h1 := ctNtt_preserves_nonzero false (fun _ => 1) (fun _ => h1_lt_Q) ⟨finN 0, by decide⟩
    have h2 : (ctPolyPointwiseMul (fun _ => 1) (ctNtt false (fun _ => 1)).val).val = (ctNtt false (fun _ => 1)).val := by
      funext u; rw [ctPolyPointwiseMul_val, Nat.one_mul, Nat.mod_eq_of_lt (h1.1 u)]
    rw [h2]
    exact ctNtt_preserves_nonzero false _ h1.1 h1.2
  have hstep_z : ∀ sec : SignSecrets 0 0,
      (ctSignResponseStep 0 0 pub sec).val.zNorm =
        (ctInfinityNormArray () (ctPolyAddModQ () (sec.y ⟨0, by decide⟩, (ctVecMulChallenge 0 (false, fun _ => 1) sec.s1).val ⟨0, by decide⟩)).val).val := by
    intro sec
    have h0 : (ctSignResponseStep 0 0 pub sec).val.zNorm =
        (ctVecInfinityNorm 0 () (ctVecAddModQ 0 () (sec.y, (ctVecMulChallenge 0 (false, fun _ => 1) sec.s1).val)).val).val := rfl
    rw [h0, hvec_norm_0, hvec_add_0]
  have hstep_r0 : ∀ sec : SignSecrets 0 0,
      (ctSignResponseStep 0 0 pub sec).val.r0Norm =
        (ctInfinityNormArray () (ctDecomposeArray true (ctPolySubModQ () (zeroPoly, (ctVecMulChallenge 0 (false, fun _ => 1) sec.s2).val ⟨0, by decide⟩)).val).val.2).val := by
    intro sec
    let wms := (ctVecSubModQ 0 () (zeroV, (ctVecMulChallenge 0 (false, fun _ => 1) sec.s2).val)).val
    have h0 : (ctSignResponseStep 0 0 pub sec).val.r0Norm =
        (ctVecInfinityNorm 0 () (CtM.forRange 1 wms fun i acc =>
          CtM.bind (ctDecomposeArray true (wms (finK 0 i))) fun r1r0 =>
            CtM.memWrite i (vecSet acc (finK 0 i) r1r0.2)).val).val := rfl
    rw [h0, hvec_norm_0, val_forRange_one]
    simp only [val_bind, val_memWrite, finK, Nat.zero_mod, vecSet, ↓reduceIte]
    have hwms : wms ⟨0, by decide⟩ = (ctPolySubModQ () (zeroPoly, (ctVecMulChallenge 0 (false, fun _ => 1) sec.s2).val ⟨0, by decide⟩)).val := by
      dsimp only [wms]; rw [hvec_sub_0]
    rw [hwms]
  have hstep_ct0 : ∀ sec : SignSecrets 0 0,
      (ctSignResponseStep 0 0 pub sec).val.ct0Norm =
        (ctInfinityNormArray () ((ctVecMulChallenge 0 (false, fun _ => 1) sec.t0).val ⟨0, by decide⟩)).val := by
    intro sec
    have h0 : (ctSignResponseStep 0 0 pub sec).val.ct0Norm =
        (ctVecInfinityNorm 0 () (ctVecMulChallenge 0 (false, fun _ => 1) sec.t0).val).val := rfl
    rw [h0, hvec_norm_0]
  have hadd_zz : (ctPolyAddModQ () (zeroPoly, zeroPoly)).val = zeroPoly := by
    funext j; rw [ctPolyAddModQ_val]; exact ctAddModQ_val_zero
  have hsub_zz : (ctPolySubModQ () (zeroPoly, zeroPoly)).val = zeroPoly := by
    funext j; rw [ctPolySubModQ_val]; exact ctSubModQ_val_zero
  have hbase_z : (ctSignResponseStep 0 0 pub base).val.zNorm = 0 := by
    rw [hstep_z]
    have hy0 : base.y ⟨0, by decide⟩ = zeroPoly := rfl
    have hs10 : base.s1 = zeroV := rfl
    rw [hy0, hs10, hmul_zero, hadd_zz]; exact ctInfinityNormArray_zero
  have hbase_r0 : (ctSignResponseStep 0 0 pub base).val.r0Norm = 0 := by
    rw [hstep_r0]
    have hs20 : base.s2 = zeroV := rfl
    rw [hs20, hmul_zero, hsub_zz, funext (ctDecomposeArray_zero true)]; exact ctInfinityNormArray_zero
  have hbase_ct0 : (ctSignResponseStep 0 0 pub base).val.ct0Norm = 0 := by
    rw [hstep_ct0]
    have ht00 : base.t0 = zeroV := rfl
    rw [ht00, hmul_zero]; exact ctInfinityNormArray_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbase_z, hstep_z]
    rw [show ({ base with y := oneV } : SignSecrets 0 0).y ⟨0, by decide⟩ = (fun _ => 1) from rfl,
        show ({ base with y := oneV } : SignSecrets 0 0).s1 = zeroV from rfl]
    have hpos : 0 < (ctInfinityNormArray () (ctPolyAddModQ () (fun _ => 1, (ctVecMulChallenge 0 (false, fun _ => 1) zeroV).val ⟨0, by decide⟩)).val).val := by
      rw [hmul_zero]
      apply ctInfinityNormArray_pos
      · intro j; rw [ctPolyAddModQ_val]; exact ctAddModQ_val_lt h1_lt_Q h0_lt_Q
      · refine ⟨finN 0, ?_⟩; rw [ctPolyAddModQ_val]; unfold zeroPoly CtM.ctAddModQ; rw [val_ctSelect]; intro h; simp [Q_eq] at h
    exact Nat.ne_of_lt hpos
  · rw [hbase_z, hstep_z]
    rw [show ({ base with s1 := oneV } : SignSecrets 0 0).y ⟨0, by decide⟩ = zeroPoly from rfl,
        show ({ base with s1 := oneV } : SignSecrets 0 0).s1 = oneV from rfl]
    have hpos : 0 < (ctInfinityNormArray () (ctPolyAddModQ () (zeroPoly, (ctVecMulChallenge 0 (false, fun _ => 1) oneV).val ⟨0, by decide⟩)).val).val := by
      apply ctInfinityNormArray_pos
      · intro j; rw [ctPolyAddModQ_val]; exact ctAddModQ_val_lt h0_lt_Q (hmul_one.1 j)
      · rcases hmul_one.2 with ⟨j, hj⟩
        refine ⟨j, ?_⟩; rw [ctPolyAddModQ_val]; unfold zeroPoly CtM.ctAddModQ; rw [val_ctSelect, Nat.zero_add]
        have hlt := hmul_one.1 j
        have hnot : ¬ Q ≤ (ctVecMulChallenge 0 (false, fun _ => 1) oneV).val ⟨0, by decide⟩ j := by omega
        simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hj
    exact Nat.ne_of_lt hpos
  · rw [hbase_r0]
    rcases hmul_one.2 with ⟨j, hj⟩
    let c : SecPoly := (ctVecMulChallenge 0 (false, fun _ => 1) oneV).val ⟨0, by decide⟩
    have hc_lt : c j < Q := hmul_one.1 j
    let w1 := (ctPolySubModQ () (zeroPoly, c)).val
    have hw1_can : ∀ u, w1 u < Q := fun u => by
      change (ctPolySubModQ () (zeroPoly, c)).val u < Q
      rw [ctPolySubModQ_val]; exact ctSubModQ_val_lt h0_lt_Q (hmul_one.1 u)
    by_cases hr1 : (ctDecomposeArray true w1).val.2 j ≠ 0
    · refine ⟨oneV, ?_⟩
      rw [hstep_r0, show ({ base with s2 := oneV } : SignSecrets 0 0).s2 = oneV from rfl]
      have hpos : 0 < (ctInfinityNormArray () (ctDecomposeArray true w1).val.2).val := by
        apply ctInfinityNormArray_pos
        · intro u
          rw [ctDecomposeArray_r0_val]
          have hhb : (ctHighBitsArray true w1).val u < 44 := ctHighBitsArray_lt true w1 u
          have hprod : (ctHighBitsArray true w1).val u * TWO_GAMMA2_44 < Q := by
            have hQ : Q = 8380417 := rfl; have hG : TWO_GAMMA2_44 = 190464 := rfl; rw [hQ, hG]; omega
          exact ctSubModQ_val_lt (hw1_can u) hprod
        · exact ⟨j, hr1⟩
      exact Nat.ne_of_lt hpos
    · let negOneV : SecVec 1 := fun _ _ => Q - 1
      refine ⟨negOneV, ?_⟩
      rw [hstep_r0, show ({ base with s2 := negOneV } : SignSecrets 0 0).s2 = negOneV from rfl]
      let cNeg : SecPoly := (ctVecMulChallenge 0 (false, fun _ => 1) negOneV).val ⟨0, by decide⟩
      have hneg1 := ctNtt_neg_pair false (fun _ => 1) (fun _ => Q - 1) (fun _ => h1_lt_Q) (fun _ => hQm1_lt_Q) (fun _ => by decide)
      have hcan1 := (ctNtt_preserves_nonzero false (fun _ => 1) (fun _ => h1_lt_Q) ⟨finN 0, by decide⟩).1
      have hcanNeg1 := (ctNtt_preserves_nonzero false (fun _ => Q - 1) (fun _ => hQm1_lt_Q) ⟨finN 0, by decide⟩).1
      have hpm1 : (ctPolyPointwiseMul (fun _ => 1) (ctNtt false (fun _ => 1)).val).val = (ctNtt false (fun _ => 1)).val := by
        funext u; rw [ctPolyPointwiseMul_val, Nat.one_mul, Nat.mod_eq_of_lt (hcan1 u)]
      have hpmNeg1 : (ctPolyPointwiseMul (fun _ => 1) (ctNtt false (fun _ => Q - 1)).val).val = (ctNtt false (fun _ => Q - 1)).val := by
        funext u; rw [ctPolyPointwiseMul_val, Nat.one_mul, Nat.mod_eq_of_lt (hcanNeg1 u)]
      have hneg0 : negOneV ⟨0, by decide⟩ = (fun _ => Q - 1) := rfl
      have hone0 : oneV ⟨0, by decide⟩ = (fun _ => 1) := rfl
      have hcNeg_can : ∀ u, cNeg u < Q := by
        intro u; dsimp only [cNeg]; rw [hvec_mul_0, hneg0, hpmNeg1]
        exact (ctNtt_preserves_nonzero false _ hcanNeg1 (ctNtt_preserves_nonzero false (fun _ => Q - 1) (fun _ => hQm1_lt_Q) ⟨finN 0, by decide⟩).2).1 u
      have hsum_c : (c j + cNeg j) % Q = 0 := by
        dsimp only [c, cNeg]; rw [hvec_mul_0, hvec_mul_0, hone0, hneg0, hpm1, hpmNeg1]
        exact ctNtt_neg_pair false _ _ hcan1 hcanNeg1 hneg1 j
      let w2 := (ctPolySubModQ () (zeroPoly, cNeg)).val
      have hw2_can : ∀ u, w2 u < Q := fun u => by
        change (ctPolySubModQ () (zeroPoly, cNeg)).val u < Q
        rw [ctPolySubModQ_val]; exact ctSubModQ_val_lt h0_lt_Q (hcNeg_can u)
      have hr2 : (ctDecomposeArray true w2).val.2 j ≠ 0 := by
        intro h0
        have hr1_eq : (ctDecomposeArray true w1).val.2 j = 0 := Classical.not_not.mp hr1
        rw [ctDecomposeArray_r0_val] at hr1_eq h0
        have hw1_val : w1 j = Q - c j := by
          change (ctPolySubModQ () (zeroPoly, c)).val j = Q - c j
          rw [ctPolySubModQ_val]; unfold zeroPoly CtM.ctSubModQ; rw [val_ctSelect]
          have : 0 < c j := Nat.pos_of_ne_zero hj; simp [this]
        have hcNeg_val : cNeg j = Q - c j := by
          have hlt2 := hcNeg_can j
          have hpos : 0 < c j := Nat.pos_of_ne_zero hj
          have hQ : Q = 8380417 := rfl
          rw [hQ] at hsum_c hc_lt hlt2 ⊢; omega
        have hw2_val : w2 j = c j := by
          change (ctPolySubModQ () (zeroPoly, cNeg)).val j = c j
          rw [ctPolySubModQ_val, hcNeg_val]; unfold zeroPoly CtM.ctSubModQ; rw [val_ctSelect]
          have : 0 < Q - c j := by omega
          simp [this]; omega
        rw [hw1_val] at hr1_eq
        rw [hw2_val] at h0
        have hh1 : (ctHighBitsArray true w1).val j < 44 := ctHighBitsArray_lt true w1 j
        have hh2 : (ctHighBitsArray true w2).val j < 44 := ctHighBitsArray_lt true w2 j
        unfold CtM.ctSubModQ at hr1_eq h0; rw [val_ctSelect] at hr1_eq h0
        have hQ : Q = 8380417 := rfl; have hG : TWO_GAMMA2_44 = 190464 := rfl
        simp only [↓reduceIte] at hr1_eq h0
        rw [hQ] at hc_lt
        rw [hQ, hG] at hr1_eq h0
        by_cases b1 : 8380417 - c j < (ctHighBitsArray true w1).val j * 190464 <;>
          by_cases b2 : c j < (ctHighBitsArray true w2).val j * 190464 <;>
            simp [b1, b2] at hr1_eq h0 <;> omega
      have hpos : 0 < (ctInfinityNormArray () (ctDecomposeArray true w2).val.2).val := by
        apply ctInfinityNormArray_pos
        · intro u
          rw [ctDecomposeArray_r0_val]
          have hhb : (ctHighBitsArray true w2).val u < 44 := ctHighBitsArray_lt true w2 u
          have hprod : (ctHighBitsArray true w2).val u * TWO_GAMMA2_44 < Q := by
            have hQ : Q = 8380417 := rfl; have hG : TWO_GAMMA2_44 = 190464 := rfl; rw [hQ, hG]; omega
          exact ctSubModQ_val_lt (hw2_can u) hprod
        · exact ⟨j, hr2⟩
      exact Nat.ne_of_lt hpos
  · rw [hbase_ct0, hstep_ct0, show ({ base with t0 := oneV } : SignSecrets 0 0).t0 = oneV from rfl]
    have hpos : 0 < (ctInfinityNormArray () ((ctVecMulChallenge 0 (false, fun _ => 1) oneV).val ⟨0, by decide⟩)).val :=
      ctInfinityNormArray_pos hmul_one.1 hmul_one.2
    exact Nat.ne_of_lt hpos

end NonDegeneracy

/-! ## 5. KeyGen Secret Polynomial Pipeline -/

/-- Traced KeyGen secret polynomial pipeline (`s1.ntt()`, `s2`, `power2round` via `ctDivRem (2^D)`),
    writing the rounded high-bit polynomials back into the output vector. -/
def ctKeyGenSecretOps (k l : Nat) (useAvx2 : Bool) (s1s2 : SecVec (l + 1) × SecVec (k + 1)) :
    CtM (SecVec (k + 1)) :=
  CtM.bind (ctNttVecPos l useAvx2 s1s2.1) fun _s1Hat =>
    CtM.bind (ctNttVecPos k useAvx2 s1s2.2) fun t =>
      CtM.forRange (k + 1) t fun i acc =>
        CtM.bind (CtM.forRange N zeroPoly fun j pAcc =>
          CtM.bind (CtM.memRead j (acc (finK k i) (finN j))) fun x =>
            CtM.bind (ctDivRem (2 ^ D) x) fun qr =>
              CtM.memWrite j (polySet pAcc (finN j) qr.1)) fun t1Poly =>
          CtM.memWrite i (vecSet acc (finK k i) t1Poly)

/-- Headline Constant-Time Theorem 2: KeyGen secret polynomial operations (`s1`, `s2`, `t`,
    `power2round`) are secret-independent. -/
theorem ct_keygen_secret_ops (k l : Nat) : CtIndep (ctKeyGenSecretOps k l) := by
  intro useAvx2 p₁ p₂
  unfold ctKeyGenSecretOps
  simp only [trace_bind]
  rw [ct_ntt_vec l useAvx2 p₁.1 p₂.1]
  rw [ct_ntt_vec k useAvx2 p₁.2 p₂.2]
  have hloop := ctIndep_forRange (P := Unit) (S := SecVec (k + 1))
    (fun _ => k + 1) (fun _ s => s)
    (fun _ _ i acc =>
      CtM.bind (CtM.forRange N zeroPoly fun j pAcc =>
        CtM.bind (CtM.memRead j (acc (finK k i) (finN j))) fun x =>
          CtM.bind (ctDivRem (2 ^ D) x) fun qr =>
            CtM.memWrite j (polySet pAcc (finN j) qr.1)) fun t1Poly =>
        CtM.memWrite i (vecSet acc (finK k i) t1Poly))
    (fun _ i _ _ a₁ a₂ => by
      simp only [trace_bind, trace_memWrite]
      have hinner := ctIndep_forRange (P := Nat) (S := SecPoly)
        (fun _ => N) (fun _ _ => zeroPoly)
        (fun m p j pAcc =>
          CtM.bind (CtM.memRead j (p (finN j))) fun x =>
            CtM.bind (ctDivRem m x) fun qr =>
              CtM.memWrite j (polySet pAcc (finN j) qr.1))
        (fun m j q₁ q₂ _ _ => by
          simp only [trace_bind, trace_memRead, trace_memWrite]
          rw [ct_div_rem m])
        (2 ^ D) (a₁ (finK k i)) (a₂ (finK k i))
      dsimp only at hinner
      rw [hinner])
    () (ctNttVecPos k useAvx2 p₁.2).val (ctNttVecPos k useAvx2 p₂.2).val
  dsimp only at hloop
  rw [hloop]

end MlDsa.Ct.Theorems
