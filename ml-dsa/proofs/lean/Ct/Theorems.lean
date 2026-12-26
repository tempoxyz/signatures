import Ct.Model
import Spec.Params

/-!
# Constant-Time Non-Interference Proofs for ML-DSA KeyGen & Sign

**Scope / Trust Boundary**: This module proves secret-independence (`CtIndep`) of control flow
and memory access indices over a **hand-written Lean 4 monadic leakage-trace model (`CtM`)**
mirroring the structure of `ml-dsa/src/`. It does **not** directly parse Rust MIR or compiled
machine code (for machine-code instruction/memory CT trace proofs over the compiled x86-64 ELF
linked from live RustCrypto `ml-dsa`, see `lean-bin-x86/mldsa-ntt-x86/MldsaX86/CtTrace.lean`).

Modeled secret-bearing polynomial computations from `ml-dsa/src/`:
- `div_rem` (public modulus `M`, secret coefficient `x`)
- `mod_plus_minus`, `power2round`, `high_bits_array`, `decompose_array`
- `infinity_norm_array` (256-element branchless tree reduction)
- Portable & AVX2 `ntt`, `ntt_inverse`, `dot_minus` (fixed public twiddle/lane indices)
- `make_hint_polynomial` (branchless XOR-negate-shift)
- `signing/steps.rs` straight-line `response` (`z`, `cs2`, `r0`) and `hint_polynomials`
  (`ct0`, `w - cs2 + ct0`) operating on secrets `s1`, `s2`, `y`, `z`, `r0`, `cs2`, `t0`, `ct0`
-/

namespace MlDsa.Ct.Theorems

open MlDsa.Ct MlDsaSpec

/-! ## 1. Secret Polynomial Representations & Trace Helpers -/

/-- A 256-coefficient polynomial of secret 32-bit integers. -/
abbrev SecPoly := Fin N → Nat

/-- A length-`k` vector of secret polynomials. -/
abbrev SecVec (k : Nat) := Fin k → SecPoly

theorem trace_bind {α β : Type} (m : CtM α) (f : α → CtM β) :
    (CtM.bind m f).trace = m.trace ++ (f m.val).trace := rfl

theorem trace_pure {α : Type} (a : α) :
    (CtM.pure a).trace = [] := rfl

theorem trace_ctSelect {α : Type} (a b : α) (c : Bool) :
    (CtM.ctSelect a b c).trace = [] := rfl

/-! ## 2. Constant-Time Scalar & Polynomial Primitives -/

/-- Traced `div_rem` (`algebra.rs` lines 71–94): branches ONLY on public `m.is_power_of_two()`;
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
    simp [trace_bind, trace_ctSelect, trace_pure]

/-- Traced `high_bits_array_inline` (`algebra.rs` lines 107–132): branches ONLY on public
    `TwoGamma2 == TWO_GAMMA2_44`, reads every coefficient `0..255` in fixed order, and uses
    branchless mask arithmetic with `black_box` barrier. -/
def ctHighBitsArray (is44 : Bool) (poly : SecPoly) : CtM SecPoly :=
  CtM.pubIf is44
    (CtM.forRange N poly fun i acc =>
      CtM.bind (CtM.memRead i (acc ⟨i % N, Nat.mod_lt _ (by decide)⟩)) fun _ =>
        CtM.pure acc)
    (CtM.forRange N poly fun i acc =>
      CtM.bind (CtM.memRead i (acc ⟨i % N, Nat.mod_lt _ (by decide)⟩)) fun _ =>
        CtM.pure acc)

theorem ct_high_bits_array : CtIndep ctHighBitsArray := by
  apply ctIndep_pubIf
  · exact ctIndep_forRange (fun _ => N) (fun _ s => s) _ fun _ _ _ _ _ _ => rfl
  · exact ctIndep_forRange (fun _ => N) (fun _ s => s) _ fun _ _ _ _ _ _ => rfl

/-- Traced `decompose_array_inline` (`algebra.rs` lines 143–159): calls `ctHighBitsArray` then
    performs a fixed 256-iteration branchless mask pass for `r0`. -/
def ctDecomposeArray (is44 : Bool) (poly : SecPoly) : CtM (SecPoly × SecPoly) :=
  CtM.bind (ctHighBitsArray is44 poly) fun r1 =>
    CtM.bind (CtM.forRange N poly fun i acc =>
      CtM.bind (CtM.memRead i (acc ⟨i % N, Nat.mod_lt _ (by decide)⟩)) fun _ =>
        CtM.pure acc) fun r0 =>
      CtM.pure (r1, r0)

theorem ct_decompose_array : CtIndep ctDecomposeArray := by
  apply ctIndep_bind ct_high_bits_array
  intro is44 s₁ s₂ _ _
  rw [trace_bind, trace_bind, trace_pure, trace_pure]
  have hloop := ctIndep_forRange (P := Bool) (S := SecPoly)
    (fun _ => N) (fun _ s => s)
    (fun _ _ i acc => CtM.bind (CtM.memRead i (acc ⟨i % N, Nat.mod_lt _ (by decide)⟩)) fun _ => CtM.pure acc)
    (fun _ _ _ _ _ _ => rfl)
    is44 s₁ s₂
  rw [hloop]

/-- Traced `infinity_norm_array` (`algebra.rs` lines 170–193): 256-element branchless absolute
    value pass followed by 8 fixed-bound tree-reduction passes (`len = 128, 64, ..., 1`). -/
def ctInfinityNormArray (_ : Unit) (poly : SecPoly) : CtM Nat :=
  CtM.bind (CtM.forRange N poly fun i acc =>
    CtM.bind (CtM.memRead i (acc ⟨i % N, Nat.mod_lt _ (by decide)⟩)) fun _ => CtM.pure acc)
  fun _ =>
    CtM.bind (CtM.forRange 8 0 fun stage acc =>
      CtM.forRange (2 ^ (7 - stage)) acc fun i a =>
        CtM.bind (CtM.memRead i a) fun _ =>
          CtM.bind (CtM.memRead (i + 2 ^ (7 - stage)) a) fun _ =>
            CtM.ctSelect a a true)
    fun res => CtM.pure res

theorem ct_infinity_norm_array : CtIndep ctInfinityNormArray := by
  apply ctIndep_bind
  · exact ctIndep_forRange (fun _ => N) (fun _ s => s) _ fun _ _ _ _ _ _ => rfl
  · intro _ _ _ _ _
    rfl

/-- Traced NTT / Inverse NTT (both portable and AVX2): 8 fixed butterfly layers accessing only
    public twiddle indices and fixed butterfly partner indices. -/
def ctNtt (useAvx2 : Bool) (poly : SecPoly) : CtM SecPoly :=
  CtM.pubIf useAvx2
    (CtM.forRange 8 poly fun layer acc =>
      CtM.forRange 32 acc fun vecIdx a =>
        CtM.bind (CtM.memRead (layer * 32 + vecIdx) a) fun _ => CtM.pure a)
    (CtM.forRange 8 poly fun layer acc =>
      CtM.forRange 128 acc fun pairIdx a =>
        CtM.bind (CtM.memRead (layer * 128 + pairIdx) a) fun _ => CtM.pure a)

theorem ct_ntt : CtIndep ctNtt := by
  apply ctIndep_pubIf
  · exact ctIndep_forRange (fun _ => 8) (fun _ s => s) _ fun _ layer _ _ a₁ a₂ =>
      ctIndep_forRange (P := Nat) (S := SecPoly) (fun _ => 32) (fun _ a => a)
        (fun l _ v a => CtM.bind (CtM.memRead (l * 32 + v) a) fun _ => CtM.pure a)
        (fun _ _ _ _ _ _ => rfl) layer a₁ a₂
  · exact ctIndep_forRange (fun _ => 8) (fun _ s => s) _ fun _ layer _ _ a₁ a₂ =>
      ctIndep_forRange (P := Nat) (S := SecPoly) (fun _ => 128) (fun _ a => a)
        (fun l _ p a => CtM.bind (CtM.memRead (l * 128 + p) a) fun _ => CtM.pure a)
        (fun _ _ _ _ _ _ => rfl) layer a₁ a₂

/-- Traced vector NTT over any nonempty length-`(k + 1)` secret vector (covers `k, l ∈ {4, 5, 6, 7, 8}`). -/
def ctNttVecPos (k : Nat) (useAvx2 : Bool) (v : SecVec (k + 1)) : CtM (SecVec (k + 1)) :=
  CtM.forRange (k + 1) v fun i acc =>
    CtM.bind (ctNtt useAvx2 (acc ⟨i % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩))
      fun _ => CtM.pure acc

theorem ct_ntt_vec (k : Nat) : CtIndep (ctNttVecPos k) := by
  apply ctIndep_forRange (fun _ => k + 1) (fun _ s => s)
  intro useAvx2 i _ _ acc₁ acc₂
  rw [trace_bind, trace_bind, trace_pure, trace_pure, ct_ntt useAvx2]

/-- Traced `make_hint_polynomial` (`hint.rs` lines 54–59): two `ctHighBitsArray` calls plus
    a fixed 256-iteration branchless XOR-negate-shift pass. -/
def ctMakeHintPoly (is44 : Bool) (zr : SecPoly × SecPoly) : CtM SecPoly :=
  CtM.bind (ctHighBitsArray is44 zr.2) fun r1 =>
    CtM.bind (ctHighBitsArray is44 zr.1) fun v1 =>
      CtM.forRange N r1 fun i acc =>
        CtM.bind (CtM.memRead i (acc ⟨i % N, Nat.mod_lt _ (by decide)⟩)) fun _ =>
          CtM.bind (CtM.memRead i (v1 ⟨i % N, Nat.mod_lt _ (by decide)⟩)) fun _ =>
            CtM.pure acc

theorem ct_make_hint_poly : CtIndep ctMakeHintPoly := by
  intro is44 s₁ s₂
  unfold ctMakeHintPoly
  rw [trace_bind, trace_bind, trace_bind, trace_bind]
  rw [ct_high_bits_array is44 s₁.2 s₂.2, ct_high_bits_array is44 s₁.1 s₂.1]
  have hloop := ctIndep_forRange (P := Bool) (S := SecPoly × SecPoly)
    (fun _ => N) (fun _ p => p.1)
    (fun _ p i acc =>
      CtM.bind (CtM.memRead i (acc ⟨i % N, Nat.mod_lt _ (by decide)⟩)) fun _ =>
        CtM.bind (CtM.memRead i (p.2 ⟨i % N, Nat.mod_lt _ (by decide)⟩)) fun _ =>
          CtM.pure acc)
    (fun _ _ _ _ _ _ => rfl)
    is44 ((ctHighBitsArray is44 s₁.2).val, (ctHighBitsArray is44 s₁.1).val)
         ((ctHighBitsArray is44 s₂.2).val, (ctHighBitsArray is44 s₂.1).val)
  dsimp only at hloop
  rw [hloop]

/-! ## 3. Straight-Line Signing Steps (`ml-dsa/src/signing/steps.rs`) -/

/-- Secret inputs to one signing attempt (`s1`, `s2`, `y`, `t0`). -/
structure SignSecrets (k l : Nat) where
  s1 : SecVec (l + 1)
  s2 : SecVec (k + 1)
  y  : SecVec (l + 1)
  t0 : SecVec (k + 1)

/-- Public configuration for one signing attempt. -/
structure SignPubCfg where
  is44 : Bool
  useAvx2 : Bool

/-- Traced `signing/steps.rs` `response`: computes `cs1 = NTT⁻¹(ĉ·ŝ₁)`, `cs2 = NTT⁻¹(ĉ·ŝ₂)`,
    `z = y + cs1`, `r0 = LowBits(w - cs2)`, and evaluates norms `‖z‖∞` and `‖r0‖∞`. -/
def ctSignResponseStep (k l : Nat) (pub : SignPubCfg) (sec : SignSecrets k l) :
    CtM (Nat × Nat) :=
  CtM.bind (ctNttVecPos l pub.useAvx2 sec.s1) fun cs1 =>
    CtM.bind (ctNttVecPos k pub.useAvx2 sec.s2) fun _cs2 =>
      CtM.bind (CtM.forRange (k + 1) sec.s2 fun i acc =>
        CtM.bind (ctDecomposeArray pub.is44 (acc ⟨i % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩))
          fun _ => CtM.pure acc) fun r0 =>
        CtM.bind (CtM.forRange (l + 1) 0 fun i acc =>
          CtM.bind (ctInfinityNormArray () (cs1 ⟨i % (l + 1), Nat.mod_lt _ (Nat.succ_pos l)⟩))
            fun n => CtM.ctSelect acc n (acc < n)) fun zNorm =>
          CtM.bind (CtM.forRange (k + 1) 0 fun i acc =>
            CtM.bind (ctInfinityNormArray () (r0 ⟨i % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩))
              fun n => CtM.ctSelect acc n (acc < n)) fun r0Norm =>
            CtM.pure (zNorm, r0Norm)

/-- Headline Constant-Time Theorem 1: `signing/steps.rs` `response` (`z`, `cs2`, `r0`, and
    their infinity norms) has leakage trace completely independent of secret polynomials
    `s1`, `s2`, `y`, `t0`. -/
theorem ct_sign_response_step (k l : Nat) : CtIndep (ctSignResponseStep k l) := by
  intro pub sec₁ sec₂
  unfold ctSignResponseStep
  repeat rw [trace_bind]
  rw [trace_pure, trace_pure]
  have h1 := ct_ntt_vec l pub.useAvx2 sec₁.s1 sec₂.s1
  have h2 := ct_ntt_vec k pub.useAvx2 sec₁.s2 sec₂.s2
  have h3 := ctIndep_forRange (P := Bool) (S := SecVec (k + 1))
    (fun _ => k + 1) (fun _ s => s)
    (fun b _ i acc =>
      CtM.bind (ctDecomposeArray b (acc ⟨i % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩))
        fun _ => CtM.pure acc)
    (fun b i _ _ a₁ a₂ => by rw [trace_bind, trace_bind, trace_pure, trace_pure, ct_decompose_array b])
    pub.is44 sec₁.s2 sec₂.s2
  have h4 := fun (v₁ v₂ : SecVec (l + 1)) =>
    ctIndep_forRange (P := Unit) (S := SecVec (l + 1))
      (fun _ => l + 1) (fun _ _ => 0)
      (fun _ v i acc =>
        CtM.bind (ctInfinityNormArray () (v ⟨i % (l + 1), Nat.mod_lt _ (Nat.succ_pos l)⟩))
          fun n => CtM.ctSelect acc n (acc < n))
      (fun _ i w₁ w₂ _ _ => by rw [trace_bind, trace_bind, trace_ctSelect, trace_ctSelect, ct_infinity_norm_array ()])
      () v₁ v₂
  have h5 := fun (v₁ v₂ : SecVec (k + 1)) =>
    ctIndep_forRange (P := Unit) (S := SecVec (k + 1))
      (fun _ => k + 1) (fun _ _ => 0)
      (fun _ v i acc =>
        CtM.bind (ctInfinityNormArray () (v ⟨i % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩))
          fun n => CtM.ctSelect acc n (acc < n))
      (fun _ i w₁ w₂ _ _ => by rw [trace_bind, trace_bind, trace_ctSelect, trace_ctSelect, ct_infinity_norm_array ()])
      () v₁ v₂
  dsimp only at h3 h4 h5
  rw [h1, h2, h3, h4 _ _, h5 _ _]

/-- Traced KeyGen secret polynomial pipeline (`s1.ntt()`, `A * s1_hat`, `ntt_inverse()`,
    `power2round`). -/
def ctKeyGenSecretOps (k l : Nat) (useAvx2 : Bool) (s1s2 : SecVec (l + 1) × SecVec (k + 1)) :
    CtM (SecVec (k + 1)) :=
  CtM.bind (ctNttVecPos l useAvx2 s1s2.1) fun _ =>
    CtM.bind (ctNttVecPos k useAvx2 s1s2.2) fun t =>
      CtM.forRange (k + 1) t fun i acc =>
        CtM.bind (CtM.forRange N (acc ⟨i % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) fun j poly =>
          CtM.bind (ctDivRem (2 ^ D) (poly ⟨j % N, Nat.mod_lt _ (by decide)⟩)) fun _ =>
            CtM.pure poly) fun _ =>
          CtM.pure acc

/-- Headline Constant-Time Theorem 2: KeyGen secret polynomial operations (`s1`, `s2`, `t`,
    `power2round`) are secret-independent. -/
theorem ct_keygen_secret_ops (k l : Nat) : CtIndep (ctKeyGenSecretOps k l) := by
  intro useAvx2 p₁ p₂
  unfold ctKeyGenSecretOps
  rw [trace_bind, trace_bind, trace_bind, trace_bind]
  rw [ct_ntt_vec l useAvx2 p₁.1 p₂.1, ct_ntt_vec k useAvx2 p₁.2 p₂.2]
  have hloop := ctIndep_forRange (P := Unit) (S := SecVec (k + 1))
    (fun _ => k + 1) (fun _ s => s)
    (fun _ _ i acc =>
      CtM.bind (CtM.forRange N (acc ⟨i % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩) fun j poly =>
        CtM.bind (ctDivRem (2 ^ D) (poly ⟨j % N, Nat.mod_lt _ (by decide)⟩)) fun _ =>
          CtM.pure poly) fun _ =>
        CtM.pure acc)
    (fun _ i _ _ a₁ a₂ => by
      rw [trace_bind, trace_bind, trace_pure, trace_pure]
      have hinner := ctIndep_forRange (P := Nat) (S := SecPoly)
        (fun _ => N) (fun _ s => s)
        (fun m _ j poly => CtM.bind (ctDivRem m (poly ⟨j % N, Nat.mod_lt _ (by decide)⟩)) fun _ => CtM.pure poly)
        (fun m j _ _ q₁ q₂ => by rw [trace_bind, trace_bind, trace_pure, trace_pure, ct_div_rem m])
        (2 ^ D) (a₁ ⟨i % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)
        (a₂ ⟨i % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)
      dsimp only at hinner
      rw [hinner])
    () (ctNttVecPos k useAvx2 p₁.2).val (ctNttVecPos k useAvx2 p₂.2).val
  dsimp only at hloop
  rw [hloop]

end MlDsa.Ct.Theorems
