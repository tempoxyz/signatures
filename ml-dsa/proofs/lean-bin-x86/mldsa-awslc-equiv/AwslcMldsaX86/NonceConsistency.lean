/-
ML-DSA (FIPS 204) nonce-domain consistency, ExpandMask counter injectivity, and algebraic
mask-reuse key-recovery witness theorems.
-/

namespace AwslcMldsaX86

/-- FIPS 204 Algorithm 2 context framing: `0x00 || |ctx| || ctx || msg`, rejecting `|ctx| > 255`. -/
def fips204EncodeContext (ctx msg : List UInt8) : Except String (List UInt8) :=
  if ctx.length ≤ 255 then
    .ok (0 :: UInt8.ofNat ctx.length :: (ctx ++ msg))
  else
    .error "context too long"

/-- **FIPS 204 context-encoding injectivity.** -/
theorem fips204_encode_context_injective (ctx₁ msg₁ ctx₂ msg₂ out : List UInt8)
    (h1 : fips204EncodeContext ctx₁ msg₁ = .ok out)
    (h2 : fips204EncodeContext ctx₂ msg₂ = .ok out) :
    ctx₁ = ctx₂ ∧ msg₁ = msg₂ := by
  unfold fips204EncodeContext at h1 h2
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

/-- **ML-DSA nonce-domain consistency:** if `ρ'' = H(K || rnd || μ)` and `c̃ = H(μ || w₁)`
consume `μ = H(tr || M')` with `M' = fips204EncodeContext ctx msg`, then equal `M'` inputs imply
identical `(ctx, msg)`. -/
theorem mldsa_nonce_digest_consistent (ctx₁ msg₁ ctx₂ msg₂ m'₁ m'₂ : List UInt8)
    (h1 : fips204EncodeContext ctx₁ msg₁ = .ok m'₁)
    (h2 : fips204EncodeContext ctx₂ msg₂ = .ok m'₂)
    (heq : m'₁ = m'₂) :
    ctx₁ = ctx₂ ∧ msg₁ = msg₂ :=
  fips204_encode_context_injective ctx₁ msg₁ ctx₂ msg₂ m'₁ h1 (heq ▸ h2)

/-- **ExpandMask counter injectivity:** for any `L > 0` (in particular FIPS 204 `L ∈ {4, 5, 7}`),
the counter `κ = attempt * L + i` uniquely determines both `attempt` and lane `i < L`. -/
theorem mldsa_expand_mask_counter_injective (L a₁ a₂ i₁ i₂ : Nat)
    (hi₁ : i₁ < L) (hi₂ : i₂ < L)
    (heq : a₁ * L + i₁ = a₂ * L + i₂) :
    a₁ = a₂ ∧ i₁ = i₂ := by
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) hi₁
  have hmod : i₁ = i₂ := by
    have := congrArg (· % L) heq
    rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at this
    exact this
  subst hmod
  have hmul : a₁ * L = a₂ * L := Nat.add_right_cancel heq
  exact ⟨Nat.eq_of_mul_eq_mul_right hL hmul, rfl⟩

private theorem mod_add_right_cancel (q a b c : Nat)
    (h : (a + c) % q = (b + c) % q) : a % q = b % q := by
  by_cases hq : q = 0
  · subst hq; simp at h; omega
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    have ha : a % q < q := Nat.mod_lt a hqpos
    have hb : b % q < q := Nat.mod_lt b hqpos
    have hc : c % q < q := Nat.mod_lt c hqpos
    have h1 : (a % q + c % q) % q = (b % q + c % q) % q := by
      rw [← Nat.add_mod, ← Nat.add_mod, h]
    by_cases hac : a % q + c % q < q <;> by_cases hbc : b % q + c % q < q
    · rw [Nat.mod_eq_of_lt hac, Nat.mod_eq_of_lt hbc] at h1; omega
    · have hR : (b % q + c % q) % q = b % q + c % q - q := by
        have hge : q ≤ b % q + c % q := by omega
        have hlt : b % q + c % q - q < q := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
      rw [Nat.mod_eq_of_lt hac, hR] at h1; omega
    · have hL : (a % q + c % q) % q = a % q + c % q - q := by
        have hge : q ≤ a % q + c % q := by omega
        have hlt : a % q + c % q - q < q := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
      rw [hL, Nat.mod_eq_of_lt hbc] at h1; omega
    · have hL : (a % q + c % q) % q = a % q + c % q - q := by
        have hge : q ≤ a % q + c % q := by omega
        have hlt : a % q + c % q - q < q := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
      have hR : (b % q + c % q) % q = b % q + c % q - q := by
        have hge : q ≤ b % q + c % q := by omega
        have hlt : b % q + c % q - q < q := by omega
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
      rw [hL, hR] at h1; omega

/-- **Algebraic mask-reuse key-recovery witness (ML-DSA):** if two responses `z₁ ≡ y + c₁ * s₁`
and `z₂ ≡ y + c₂ * s₁ (mod q)` share mask `y` with `c₂ ≤ c₁`, `z₂ ≤ z₁`, and `(c₁ - c₂)`
invertible mod `q`, then `s₁ mod q` is uniquely recovered. -/
theorem mldsa_mask_reuse_recovers_s1 (q y s₁ c₁ c₂ z₁ z₂ invDc : Nat)
    (h1 : z₁ % q = (y + c₁ * s₁) % q)
    (h2 : z₂ % q = (y + c₂ * s₁) % q)
    (hc : c₂ ≤ c₁) (hz : z₂ ≤ z₁)
    (hinv : ((c₁ - c₂) * invDc) % q = 1 % q) :
    ((z₁ - z₂) * invDc) % q = s₁ % q := by
  have hdiff : (z₁ - z₂) % q = ((c₁ - c₂) * s₁) % q := by
    apply mod_add_right_cancel q (z₁ - z₂) ((c₁ - c₂) * s₁) z₂
    rw [Nat.sub_add_cancel hz, h1]; symm; rw [Nat.add_mod, h2, ← Nat.add_mod]
    congr 1
    have hmul : (c₁ - c₂) * s₁ + c₂ * s₁ = c₁ * s₁ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hc]
    omega
  calc
    ((z₁ - z₂) * invDc) % q
        = ((z₁ - z₂) % q * (invDc % q)) % q := Nat.mul_mod _ _ _
    _ = (((c₁ - c₂) * s₁) % q * (invDc % q)) % q := by rw [hdiff]
    _ = ((c₁ - c₂) * s₁ * invDc) % q := (Nat.mul_mod _ _ _).symm
    _ = (s₁ * ((c₁ - c₂) * invDc)) % q := by congr 1; ac_rfl
    _ = (s₁ % q * (((c₁ - c₂) * invDc) % q)) % q := Nat.mul_mod _ _ _
    _ = (s₁ % q * (1 % q)) % q := by rw [hinv]
    _ = (s₁ * 1) % q := (Nat.mul_mod _ _ _).symm
    _ = s₁ % q := by rw [Nat.mul_one]

end AwslcMldsaX86
