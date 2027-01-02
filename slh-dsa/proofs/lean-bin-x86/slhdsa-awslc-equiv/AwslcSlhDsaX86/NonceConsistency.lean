/-
SLH-DSA (FIPS 205) nonce-domain consistency and hypertree address injectivity theorems.
-/

namespace AwslcSlhDsaX86

/-- FIPS 205 Section 10.2.1 context framing: `0x00 || |ctx| || ctx || msg`, rejecting `|ctx| > 255`. -/
def fips205EncodeContext (ctx msg : List UInt8) : Except String (List UInt8) :=
  if ctx.length ≤ 255 then
    .ok (0 :: UInt8.ofNat ctx.length :: (ctx ++ msg))
  else
    .error "context too long"

/-- **FIPS 205 context-encoding injectivity.** -/
theorem fips205_encode_context_injective (ctx₁ msg₁ ctx₂ msg₂ out : List UInt8)
    (h1 : fips205EncodeContext ctx₁ msg₁ = .ok out)
    (h2 : fips205EncodeContext ctx₂ msg₂ = .ok out) :
    ctx₁ = ctx₂ ∧ msg₁ = msg₂ := by
  unfold fips205EncodeContext at h1 h2
  by_cases hle1 : ctx₁.length ≤ 255
  · by_cases hle2 : ctx₂.length ≤ 255
    · simp only [hle1, hle2, ↓reduceIte] at h1 h2
      have heq : (0 : UInt8) :: UInt8.ofNat ctx₁.length :: (ctx₁ ++ msg₁) =
                 (0 : UInt8) :: UInt8.ofNat ctx₂.length :: (ctx₂ ++ msg₂) := by
        have := h1.trans h2.symm
        injection this
      injection heq with _ heq2
      injection heq2 with hlenB happ
      have hlen : ctx₁.length = ctx₂.length := by
        have hv := congrArg UInt8.toNat hlenB
        have h1lt : ctx₁.length < 256 := Nat.lt_succ_of_le hle1
        have h2lt : ctx₂.length < 256 := Nat.lt_succ_of_le hle2
        simp only [UInt8.toNat_ofNat', Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hv
        exact hv
      exact List.append_inj happ hlen
    · simp only [hle2, ↓reduceIte] at h2; cases h2
  · simp only [hle1, ↓reduceIte] at h1; cases h1

/-- **SLH-DSA nonce-domain consistency.** -/
theorem slhdsa_nonce_digest_consistent (ctx₁ msg₁ ctx₂ msg₂ m'₁ m'₂ : List UInt8)
    (h1 : fips205EncodeContext ctx₁ msg₁ = .ok m'₁)
    (h2 : fips205EncodeContext ctx₂ msg₂ = .ok m'₂)
    (heq : m'₁ = m'₂) :
    ctx₁ = ctx₂ ∧ msg₁ = msg₂ :=
  fips205_encode_context_injective ctx₁ msg₁ ctx₂ msg₂ m'₁ h1 (heq ▸ h2)

/-- **Hypertree coordinate injectivity:** the layer-splitting step `t ↦ (t / 2^h', t % 2^h')`
is injective for every `h' : Nat`. -/
theorem slhdsa_hypertree_step_injective (hPrime t₁ t₂ : Nat)
    (hdiv : t₁ / 2 ^ hPrime = t₂ / 2 ^ hPrime)
    (hmod : t₁ % 2 ^ hPrime = t₂ % 2 ^ hPrime) :
    t₁ = t₂ := by
  have e1 := Nat.div_add_mod t₁ (2 ^ hPrime)
  have e2 := Nat.div_add_mod t₂ (2 ^ hPrime)
  rw [hdiv, hmod] at e1
  exact e1.symm.trans e2

end AwslcSlhDsaX86
