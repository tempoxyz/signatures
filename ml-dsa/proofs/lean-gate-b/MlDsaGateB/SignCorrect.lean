import MlDsaGateB.PolyAlg
import MlDsaGateB.Sampling
import MlDsaGateB.NttAlgebra
import MlDsaGateB.RoundingLemmas
import MlDsaGateB.Codec

/-!
# Correctness of FIPS 204 ML-DSA signing (ML-DSA-44, ML-DSA-65, ML-DSA-87)

`sign_correct`: every signature produced by `Spec.Fips204.signInternal` under a key pair
produced by `Spec.Fips204.keyGenInternal` is accepted by `Spec.Fips204.verifyInternal`.

The proof is the textbook argument, carried out on the executable spec:

1. NTT algebra (`MlDsaGateB.NttAlgebra`): `NTT`/`NTT⁻¹` are additive, mutually inverse on
   canonical residues, and `NTT⁻¹(NTT a ∘ NTT b)` is the negacyclic product. Hence the
   verifier's `w'_approx = NTT⁻¹(Â ∘ ẑ - ĉ ∘ NTT(t₁·2^d))` equals `w - c·s₂ + c·t₀`.
2. Norm bounds (`MlDsaGateB.Sampling`): `c` has at most `τ` entries in `{±1}`, `s₂` has
   entries in `[-η, η]`, so `‖c·s₂‖∞ ≤ τ·η = β`.
3. Rounding (`MlDsaGateB.RoundingLemmas`): `UseHint(MakeHint(-ct₀, r), r) = HighBits(r - ct₀)`
   when `‖ct₀‖∞ < γ₂`, and `HighBits(w - cs₂) = HighBits(w)` when `‖cs₂‖∞ ≤ β` and
   `‖LowBits(w - cs₂)‖∞ < γ₂ - β`; both conditions are the signer's rejection checks.
4. Canonical encodings (`MlDsaGateB.Codec`): `pkDecode ∘ pkEncode`, `skDecode ∘ skEncode` and
   `sigDecode ∘ sigEncode` are the identity on the value ranges the signer produces.

Loop termination is not assumed away: the hypothesis `signInternal p sk msg rnd fuel = some σ`
says the rejection loop stopped within `fuel` attempts.
-/

namespace MlDsaGateB.SignCorrect

open Spec.Ntt Spec.Fips204 Spec.Keccak MlDsaGateB.PolyAlg MlDsaGateB.Sampling
  MlDsaGateB.NttAlgebra

/-- The three shipped parameter sets. -/
def Shipped (p : Params) : Prop := p = mlDsa44 ∨ p = mlDsa65 ∨ p = mlDsa87

/-! ## NTT facts in the `Z_q` view -/

theorem canon_ntt (f : Poly) : Canon (ntt f) := ⟨ntt_size f, fun j hj => ntt_lt f j hj⟩

theorem canon_invNtt (f : Poly) : Canon (invNtt f) := ⟨invNtt_size f, fun j hj => invNtt_lt f j hj⟩

theorem canon_self (f : Poly) (hf : Canon f) : canon f = f := canon_eq_self f hf.1 hf.2

theorem ntt_invNtt_of_canon (f : Poly) (hf : Canon f) : ntt (invNtt f) = f := by
  rw [ntt_invNtt, canon_self f hf]

theorem ntt_congr_ev (f g : Poly) (h : ∀ j, j < 256 → ev f j = ev g j) : ntt f = ntt g :=
  ntt_congr f g (fun j hj => (fq_eq_iff _ _).1 (h j hj))

theorem invNtt_congr_ev (f g : Poly) (h : ∀ j, j < 256 → ev f j = ev g j) : invNtt f = invNtt g :=
  invNtt_congr f g (fun j hj => (fq_eq_iff _ _).1 (h j hj))

/-- Core identity: the verifier's approximation of `w` equals `w - c·s₂ + c·t₀`.
    Hypotheses: `ẑ = ŷ + ĉ ∘ ŝ₁` pointwise, and `t₁·2^d = t - t₀` with `t = NTT⁻¹(Â ∘ ŝ₁) + s₂`. -/
theorem wApprox_eq (l : Nat) (aRow yHat s1Hat zHat : Array Poly) (cHat s2 t0 t1S : Poly)
    (hz : ∀ m, m < l → ∀ j, j < 256 → ev zHat[m]! j = ev yHat[m]! j + ev cHat j * ev s1Hat[m]! j)
    (ht1 : ∀ j, j < 256 → ev t1S j = ev (invNtt (rowDot l aRow s1Hat)) j + ev s2 j - ev t0 j) :
    invNtt (polySub (rowDot l aRow zHat) (multiplyNTTs cHat (ntt t1S))) =
      polyAdd (polySub (invNtt (rowDot l aRow yHat)) (invNtt (multiplyNTTs cHat (ntt s2))))
        (invNtt (multiplyNTTs cHat (ntt t0))) := by
  rw [← invNtt_sub, ← invNtt_add]
  have hnt : ntt t1S = polySub (polyAdd (rowDot l aRow s1Hat) (ntt s2)) (ntt t0) := by
    have e : ntt t1S = ntt (polySub (polyAdd (invNtt (rowDot l aRow s1Hat)) s2) t0) := by
      apply ntt_congr_ev
      intro j hj
      rw [ht1 j hj, ev_polySub _ _ j hj, ev_polyAdd _ _ j hj]
    rw [e, ntt_sub, ntt_add, ntt_invNtt_of_canon _ (rowDot_canon _ _ _)]
  rw [hnt]
  apply invNtt_congr_ev
  intro j hj
  rw [ev_polySub _ _ j hj, ev_multiplyNTTs _ _ j hj, ev_polySub _ _ j hj, ev_polyAdd _ _ j hj,
    ev_polyAdd _ _ j hj, ev_polySub _ _ j hj, ev_multiplyNTTs _ _ j hj, ev_multiplyNTTs _ _ j hj,
    ev_rowDot _ _ _ j hj, ev_rowDot _ _ _ j hj, ev_rowDot _ _ _ j hj]
  have hsum : fsum l (fun m => ev aRow[m]! j * ev zHat[m]! j) =
      fsum l (fun m => ev aRow[m]! j * ev yHat[m]! j) +
        ev cHat j * fsum l (fun m => ev aRow[m]! j * ev s1Hat[m]! j) := by
    rw [← fsum_mul_left, ← fsum_add]
    apply fsum_congr
    intro m hm
    rw [hz m hm j hj]
    grind
  rw [hsum]
  grind

/-! ## Bookkeeping lemmas -/

theorem shipped_facts (p : Params) (hp : Shipped p) :
    p.eta ≤ 4 ∧ RoundingLemmas.ValidGamma2 p.gamma2 ∧ p.beta < p.gamma2 ∧ p.tau * p.eta = p.beta ∧
    p.beta ≤ (q - 1) / 2 ∧ 1 ≤ p.beta ∧ p.beta + 1 ≤ p.gamma1 ∧ p.gamma2 ≤ (q - 1) / 2 ∧
    p.gamma1 < q := by
  unfold RoundingLemmas.ValidGamma2
  rcases hp with rfl | rfl | rfl <;> decide

theorem flatMap_congr' {α β : Type} (L : List α) (f g : α → List β) (h : ∀ x ∈ L, f x = g x) :
    L.flatMap f = L.flatMap g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.flatMap_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem map_congr' {α β : Type} (L : List α) (f g : α → β) (h : ∀ x ∈ L, f x = g x) :
    L.map f = L.map g := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [List.map_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem rowDot_def (l : Nat) (row v : Array Poly) :
    (List.range l).foldl (fun acc j => polyAdd acc (multiplyNTTs row[j]! v[j]!)) zeroPoly =
      rowDot l row v := rfl

theorem rq_eq : Spec.Rounding.q = q := rfl

theorem centered_eq (x : Nat) : RoundingLemmas.centered x = centeredModQ x := rfl

theorem normLt_spec (v : Array Poly) (b : Nat) (h : normLt v b = true) :
    ∀ i, i < v.size → ∀ j, j < v[i]!.size → (centeredModQ v[i]![j]!).natAbs < b := by
  intro i hi j hj
  unfold normLt at h
  rw [Array.all_eq_true] at h
  have h1 := h i hi
  rw [Array.all_eq_true] at h1
  rw [getElem!_pos v i hi] at hj ⊢
  have h2 := h1 j hj
  rw [getElem!_pos v[i] j hj]
  simpa using h2

theorem intNormLt_spec (v : Array (Array Int)) (b : Nat) (h : intNormLt v b = true) :
    ∀ i, i < v.size → ∀ j, j < v[i]!.size → (v[i]![j]!).natAbs < b := by
  intro i hi j hj
  unfold intNormLt at h
  rw [Array.all_eq_true] at h
  have h1 := h i hi
  rw [Array.all_eq_true] at h1
  rw [getElem!_pos v i hi] at hj ⊢
  have h2 := h1 j hj
  rw [getElem!_pos v[i] j hj]
  simpa using h2

theorem encodeW1Poly_congr (w : Nat) (a b : Array Nat) (h : ∀ j, j < 256 → a[j]! = b[j]!) :
    encodeW1Poly w a = encodeW1Poly w b := by
  unfold encodeW1Poly
  split
  · apply flatMap_congr'
    intro g hg
    simp only [List.mem_range] at hg
    rw [h (4 * g) (by omega), h (4 * g + 1) (by omega), h (4 * g + 2) (by omega),
      h (4 * g + 3) (by omega)]
  · apply map_congr'
    intro g hg
    simp only [List.mem_range] at hg
    rw [h (2 * g) (by omega), h (2 * g + 1) (by omega)]

theorem w1Encode_congr (p : Params) (a b : Array (Array Nat))
    (h : ∀ i, i < p.k → ∀ j, j < 256 → a[i]![j]! = b[i]![j]!) : w1Encode p a = w1Encode p b := by
  unfold w1Encode
  apply flatMap_congr'
  intro i hi
  simp only [List.mem_range] at hi
  exact encodeW1Poly_congr _ _ _ (h i hi)

theorem signLoop_some (p : Params) (aHat : Array (Array Poly)) (s1Hat s2Hat t0Hat : Array Poly)
    (mu rho'' : Bytes) : ∀ (fuel kappa : Nat) (sig : Bytes),
    signLoop p aHat s1Hat s2Hat t0Hat mu rho'' fuel kappa = some sig →
    ∃ kappa', signAttempt p aHat s1Hat s2Hat t0Hat mu rho'' kappa' = some sig := by
  intro fuel
  induction fuel with
  | zero => intro kappa sig h; simp [signLoop] at h
  | succ fuel ih =>
    intro kappa sig h
    simp only [signLoop] at h
    split at h
    · rename_i s hs; simp only [Option.some.injEq] at h; subst h; exact ⟨kappa, hs⟩
    · exact ih _ _ h

/-- `‖c·s₂‖∞ ≤ β`: the product (computed in the NTT domain, as the signer does) of a
    `SampleInBall` output with an `η`-bounded polynomial. -/
theorem cs_bound (p : Params) (hp : Shipped p) (cTilde : Bytes) (c s : Poly)
    (hc : sampleInBall cTilde p.tau = some c) (hs : s.size = 256)
    (hse : AllEntries (EtaBounded p.eta) s) :
    ∀ j, j < 256 → (centeredModQ (invNtt (multiplyNTTs (ntt c) (ntt s)))[j]!).natAbs ≤ p.beta := by
  intro j hj
  obtain ⟨-, -, -, htb, hbq, -⟩ := shipped_facts p hp
  obtain ⟨-, htern, hnz⟩ := sampleInBall_inv cTilde p.tau c hc
  rw [invNtt_multiplyNTTs]
  have e : (negacyclicMul c s)[j]! = accum c (fun i => shiftCoeff s i j) 256 := by
    unfold negacyclicMul; rw [getElem!_ofFn 256 _ j hj]; rfl
  rw [e, ← htb]
  apply accum_centered_bound c _ p.eta p.tau htern hnz _ (by rw [htb]; exact hbq)
  intro i hi
  unfold shiftCoeff
  split
  · rw [centeredModQ_mod]
    exact (hse (j - i) (by omega)).2
  · show (centeredModQ (negModQ s[j + 256 - i]!)).natAbs ≤ p.eta
    rw [centeredModQ_negModQ, Int.natAbs_neg]
    exact (hse (j + 256 - i) (by omega)).2

/-! ## One accepted attempt verifies -/

theorem attempt_verifies (p : Params) (hp : Shipped p) (rho : Bytes) (hrho : rho.length = 32)
    (aHat : Array (Array Poly)) (hA : expandA p rho = some aHat)
    (s1 s2 : Array Poly) (hs1 : s1.size = p.l) (hs2 : s2.size = p.k)
    (_hs1e : ∀ i, i < p.l → s1[i]!.size = 256 ∧ AllEntries (EtaBounded p.eta) s1[i]!)
    (hs2e : ∀ i, i < p.k → s2[i]!.size = 256 ∧ AllEntries (EtaBounded p.eta) s2[i]!)
    (msg rho'' : Bytes) (kappa : Nat) (sig : Bytes)
    (h : signAttempt p aHat (s1.map ntt) (s2.map ntt)
      ((power2RoundVec (Array.ofFn (n := p.k) fun i =>
        polyAdd (matVecInv p aHat (s1.map ntt))[i.val]! s2[i.val]!)).2.map ntt)
      (shake256 (shake256 (encodePk p rho (power2RoundVec (Array.ofFn (n := p.k) fun i =>
        polyAdd (matVecInv p aHat (s1.map ntt))[i.val]! s2[i.val]!)).1) 64 ++ msg) 64)
      rho'' kappa = some sig) :
    verifyInternal p (encodePk p rho (power2RoundVec (Array.ofFn (n := p.k) fun i =>
        polyAdd (matVecInv p aHat (s1.map ntt))[i.val]! s2[i.val]!)).1) msg sig = true := by
  generalize ht : (Array.ofFn (n := p.k) fun i =>
        polyAdd (matVecInv p aHat (s1.map ntt))[i.val]! s2[i.val]!) = t at h ⊢
  unfold signAttempt at h
  dsimp only at h
  split at h
  · cases h
  rename_i c hc
  generalize hy : expandMask p rho'' kappa = y at hc h
  generalize hw : matVecInv p aHat (y.map ntt) = w at hc h
  generalize hcs1 : scalarVecInv (ntt c) (s1.map ntt) = cs1 at h
  generalize hcs2 : scalarVecInv (ntt c) (s2.map ntt) = cs2 at h
  generalize hct0 : scalarVecInv (ntt c) ((power2RoundVec t).2.map ntt) = ct0 at h
  generalize hz : (Array.ofFn (n := p.l) fun j => polyAdd y[j.val]! cs1[j.val]!) = z at h
  generalize hwcs2 : (Array.ofFn (n := p.k) fun i => polySub w[i.val]! cs2[i.val]!) = wcs2 at h
  generalize hH : makeHintVec p (ct0.map fun poly => poly.map negModQ)
    (Array.ofFn (n := p.k) fun i => polyAdd wcs2[i.val]! ct0[i.val]!) = H at h
  generalize hcT : shake256 (shake256 (shake256 (encodePk p rho (power2RoundVec t).1) 64 ++ msg) 64 ++
    w1Encode p (highBitsVec p w)) p.lambdaBytes = cTilde at hc h
  split at h
  · cases h
  rename_i hchk1
  split at h
  · cases h
  rename_i hchk2
  simp only [Option.some.injEq] at h
  subst h
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hchk1 hchk2
  obtain ⟨heta, hg2, hbg, htb, hbq, hb1, hbg1, hg2q, hg1q⟩ := shipped_facts p hp
  -- shapes of t, t1, t0
  have htk : t.size = p.k := by rw [← ht]; simp
  have hti : ∀ i, i < p.k → t[i]! = polyAdd (matVecInv p aHat (s1.map ntt))[i]! s2[i]! := by
    intro i hi; rw [← ht, getElem!_ofFn _ _ i hi]
  have htc : ∀ i, i < p.k → Canon t[i]! := by
    intro i hi; rw [hti i hi]; exact canon_polyAdd _ _
  have ht1 : ∀ i, i < p.k → (power2RoundVec t).1[i]! = t[i]!.map fun c => (Spec.Rounding.power2Round c).1 := by
    intro i hi; exact getElem!_map _ t i (by omega)
  have ht0 : ∀ i, i < p.k → (power2RoundVec t).2[i]! = t[i]!.map fun c => intToModQ (Spec.Rounding.power2Round c).2 := by
    intro i hi; exact getElem!_map _ t i (by omega)
  -- the signature components
  have hzl : z.size = p.l := by rw [← hz]; simp
  have hzi : ∀ m, m < p.l → z[m]! = polyAdd y[m]! cs1[m]! := by
    intro m hm; rw [← hz, getElem!_ofFn _ _ m hm]
  have hHk : H.size = p.k := by rw [← hH]; simp [makeHintVec]
  have hHi : ∀ i, i < p.k → H[i]!.size = 256 := by
    intro i hi; rw [← hH]; unfold makeHintVec; rw [getElem!_ofFn _ _ i hi]; simp [makeHintPoly]
  have hzn := normLt_spec z _ hchk1.1
  have hctn := normLt_spec ct0 _ hchk2.1
  have hr0n := intNormLt_spec _ _ hchk1.2
  have hwt : hintWeight H ≤ p.omega := by
    have := hchk2.2; simp only [decide_eq_true_eq] at this; omega
  have hct : cTilde.length = p.lambdaBytes := by rw [← hcT, shake256_length]
  have hzcs : (z.map fun poly => poly.map centeredModQ).size = p.l := by simp [hzl]
  have hzci : ∀ m, m < p.l → (z.map fun poly => poly.map centeredModQ)[m]! = z[m]!.map centeredModQ := by
    intro m hm; exact getElem!_map _ z m (by omega)
  have hpk := Codec.decodePk_encodePk p rho (power2RoundVec t).1 hrho (by simp [power2RoundVec, htk])
    (fun i hi => by rw [ht1 i hi]; simp [(htc i hi).1])
    (fun i j hi hj => by
      rw [ht1 i hi, getElem!_map _ _ j (by rw [(htc i hi).1]; exact hj)]
      exact Spec.Rounding.power2Round_r1_lt _)
  have hsig := Codec.decodeSig_encodeSig p hp cTilde (z.map fun poly => poly.map centeredModQ) H hct hzcs
    (fun m hm => by rw [hzci m hm, hzi m hm]; simp [PolyAlg.polyAdd_size])
    (fun m i hm hi => by
      rw [hzci m hm, getElem!_map _ _ i (by rw [hzi m hm, PolyAlg.polyAdd_size]; exact hi)]
      have := hzn m (by omega) i (by rw [hzi m hm, PolyAlg.polyAdd_size]; exact hi)
      omega)
    hHk hHi hwt
  have hcz : checkZBound p (z.map fun poly => poly.map centeredModQ) = true := by
    unfold checkZBound
    rw [Bool.and_eq_true]
    refine ⟨by simp [hzcs], ?_⟩
    rw [Array.all_eq_true]
    intro m hm
    have hm' : m < p.l := by rw [hzcs] at hm; exact hm
    have e := hzci m hm'
    rw [getElem!_pos _ m hm] at e
    rw [e, Bool.and_eq_true]
    refine ⟨by simp [hzi m hm', PolyAlg.polyAdd_size], ?_⟩
    rw [Array.all_eq_true]
    intro i hi
    have hi' : i < z[m]!.size := by simpa using hi
    have := hzn m (by omega) i hi'
    rw [getElem!_pos _ i hi'] at this
    simp only [Array.getElem_map, decide_eq_true_eq]
    omega
  unfold verifyInternal
  rw [hpk, hsig]
  simp only [hcz, Bool.not_true, Bool.false_eq_true, ite_false, hA, hc]
  rw [← hcT, beq_iff_eq]
  congr 2
  apply w1Encode_congr
  intro i hi j hj
  rw [getElem!_ofFn _ _ i hi, getElem!_ofFn _ _ j hj]
  simp only []
  rw [rowDot_def]
  -- sizes
  have hyl : y.size = p.l := by rw [← hy]; simp [expandMask]
  have hwk : w.size = p.k := by rw [← hw]; simp [matVecInv]
  have hwi : w[i]! = invNtt (rowDot p.l aHat[i]! (y.map ntt)) := by
    rw [← hw]; unfold matVecInv; rw [getElem!_ofFn _ _ i hi]
  have hcs2i : cs2[i]! = invNtt (multiplyNTTs (ntt c) (ntt s2[i]!)) := by
    rw [← hcs2]; unfold scalarVecInv
    rw [getElem!_map _ _ i (by simp [hs2, hi]), getElem!_map _ _ i (by simp [hs2, hi])]
  have hpk0 : (power2RoundVec t).2.size = p.k := by simp [power2RoundVec, htk]
  have hct0i : ct0[i]! = invNtt (multiplyNTTs (ntt c) (ntt (power2RoundVec t).2[i]!)) := by
    rw [← hct0]; unfold scalarVecInv
    rw [getElem!_map _ _ i (by simp [hpk0, hi]), getElem!_map _ _ i (by simp [hpk0, hi])]
  have hct0k : ct0.size = p.k := by rw [← hct0]; simp [scalarVecInv, hpk0]
  have hwcs2i : wcs2[i]! = polySub w[i]! cs2[i]! := by rw [← hwcs2, getElem!_ofFn _ _ i hi]
  have hwcs2k : wcs2.size = p.k := by rw [← hwcs2]; simp
  -- the verifier's ẑ
  have hzHat : ∀ m, m < p.l → ∀ j, j < 256 →
      ev ((z.map fun poly => poly.map centeredModQ).map fun poly => ntt (poly.map intToModQ))[m]! j =
        ev (y.map ntt)[m]! j + ev (ntt c) j * ev (s1.map ntt)[m]! j := by
    intro m hm j' hj'
    rw [getElem!_map _ _ m (by simp [hzl, hm]), hzci m hm, getElem!_map _ _ m (by simp [hyl, hm]),
      getElem!_map _ _ m (by simp [hs1, hm])]
    have e1 : ntt ((z[m]!.map centeredModQ).map intToModQ) = ntt z[m]! := by
      apply ntt_congr
      intro x hx
      have hzs : z[m]!.size = 256 := by rw [hzi m hm, PolyAlg.polyAdd_size]
      rw [getElem!_map _ _ x (by simp [hzs, hx]), getElem!_map _ _ x (by simp [hzs, hx]),
        intToModQ_centeredModQ _ ((canon_polyAdd _ _).2 x hx |> fun h => by rw [hzi m hm]; exact h)]
    have hcs1m : cs1[m]! = invNtt (multiplyNTTs (ntt c) (ntt s1[m]!)) := by
      rw [← hcs1]; unfold scalarVecInv
      rw [getElem!_map _ _ m (by simp [hs1, hm]), getElem!_map _ _ m (by simp [hs1, hm])]
    rw [e1, hzi m hm, ntt_add, hcs1m, ntt_invNtt_of_canon _ (canon_multiplyNTTs _ _),
      ev_polyAdd _ _ j' hj', ev_multiplyNTTs _ _ j' hj']
  -- t₁ · 2^d = t - t₀
  have ht1S : ∀ j, j < 256 →
      ev ((power2RoundVec t).1[i]!.map fun coeff => coeff * Spec.Rounding.twoPowD % q) j =
        ev (invNtt (rowDot p.l aHat[i]! (s1.map ntt))) j + ev s2[i]! j - ev (power2RoundVec t).2[i]! j := by
    intro j' hj'
    have hts : t[i]!.size = 256 := (htc i hi).1
    rw [ht1 i hi, ht0 i hi]
    unfold ev
    rw [getElem!_map _ _ j' (by simp [hts, hj']), getElem!_map _ _ j' (by simp [hts, hj']),
      getElem!_map _ _ j' (by simp [hts, hj']), fq_intToModQ, fq_mod]
    have hrec := Spec.Rounding.power2Round_reconstruct t[i]![j']!
    have hz1 := congrArg zq hrec
    rw [zq_add, zq_mul, zq_natCast, zq_natCast, zq_natCast, rq_eq, fq_mod] at hz1
    have htv : fq t[i]![j']! = fq (invNtt (rowDot p.l aHat[i]! (s1.map ntt)))[j']! + fq s2[i]![j']! := by
      have := ev_polyAdd (matVecInv p aHat (s1.map ntt))[i]! s2[i]! j' hj'
      rw [← hti i hi] at this
      unfold ev at this
      rw [this]
      unfold matVecInv; rw [getElem!_ofFn _ _ i hi]
    rw [fq_mul', ← htv, ← hz1]
    grind
  rw [wApprox_eq p.l aHat[i]! (y.map ntt) (s1.map ntt) _ (ntt c) s2[i]! (power2RoundVec t).2[i]! _
    hzHat ht1S]
  rw [← hwi, ← hcs2i, ← hct0i, ← hwcs2i]
  -- the hint
  have hct0s : ct0[i]!.size = 256 := by rw [hct0i]; exact invNtt_size _
  have hHij : H[i]![j]! = Spec.Rounding.makeHint (negModQ ct0[i]![j]!) (polyAdd wcs2[i]! ct0[i]!)[j]!
      p.gamma2 := by
    rw [← hH]; unfold makeHintVec; rw [getElem!_ofFn _ _ i hi]; unfold makeHintPoly
    rw [getElem!_ofFn _ _ j hj, getElem!_map _ _ i (by simp [hct0k, hi]), getElem!_ofFn _ _ i hi,
      getElem!_map _ _ j (by simp [hct0s, hj])]
  rw [hHij]
  -- facts about the coefficients
  have hwlt : w[i]![j]! < q := by rw [hwi]; exact invNtt_lt _ _ hj
  have hcs2lt : cs2[i]![j]! < q := by rw [hcs2i]; exact invNtt_lt _ _ hj
  have hctlt : ct0[i]![j]! < q := by rw [hct0i]; exact invNtt_lt _ _ hj
  have hwcs2v : wcs2[i]![j]! = (w[i]![j]! % q + q - cs2[i]![j]! % q) % q := by
    rw [hwcs2i, polySub_get _ _ j hj]
  have hwcs2lt : wcs2[i]![j]! < q := by rw [hwcs2v]; exact Nat.mod_lt _ (by decide)
  have hR : (polyAdd wcs2[i]! ct0[i]!)[j]! = (wcs2[i]![j]! + ct0[i]![j]!) % q := polyAdd_get _ _ j hj
  have hct0n : (centeredModQ ct0[i]![j]!).natAbs < p.gamma2 :=
    hctn i (by omega) j (by rw [hct0s]; exact hj)
  have hcs2n : (centeredModQ cs2[i]![j]!).natAbs ≤ p.beta := by
    rw [hcs2i]; exact cs_bound p hp cTilde c s2[i]! hc (hs2e i hi).1 (hs2e i hi).2 j hj
  have hlown : (Spec.Rounding.lowBits wcs2[i]![j]! p.gamma2).natAbs < p.gamma2 - p.beta := by
    have := hr0n i (by simp [lowBitsVec, hwcs2k, hi]) j
      (by unfold lowBitsVec; rw [getElem!_map _ _ i (by omega)]; simp [hwcs2i, PolyAlg.polySub_size, hj])
    unfold lowBitsVec at this
    rw [getElem!_map _ _ i (by omega), getElem!_map _ _ j (by rw [hwcs2i, PolyAlg.polySub_size]; exact hj)]
      at this
    exact this
  have r1 := RoundingLemmas.useHint_makeHint p.gamma2 hg2 (negModQ ct0[i]![j]!)
    (polyAdd wcs2[i]! ct0[i]!)[j]! (Nat.mod_lt _ (by decide)) (by rw [hR]; exact Nat.mod_lt _ (by decide))
    (by rw [centered_eq, centeredModQ_negModQ, Int.natAbs_neg]; omega)
  rw [r1]
  have e2 : ((polyAdd wcs2[i]! ct0[i]!)[j]! + negModQ ct0[i]![j]!) % Spec.Rounding.q = wcs2[i]![j]! := by
    rw [hR]; unfold negModQ; rw [rq_eq, q_eq] at *; omega
  rw [e2]
  have r2 := RoundingLemmas.highBits_add_small p.gamma2 hg2 p.beta hbg wcs2[i]![j]! cs2[i]![j]!
    hwcs2lt hcs2lt (by rw [centered_eq]; exact hcs2n) hlown
  have e3 : (wcs2[i]![j]! + cs2[i]![j]!) % Spec.Rounding.q = w[i]![j]! := by
    rw [hwcs2v]; rw [rq_eq, q_eq] at *; omega
  rw [e3] at r2
  rw [← r2]
  unfold highBitsVec
  rw [getElem!_map _ _ i (by omega), getElem!_map _ _ j (by rw [hwi, invNtt_size]; exact hj)]

/-! ## Main theorem -/

theorem slice_length (bytes : Bytes) (off len : Nat) (h : off + len ≤ bytes.length) :
    (slice bytes off len).length = len := by
  unfold slice; simp; omega

/-- **Signing correctness** (FIPS 204 Algorithms 6, 7, 8) for ML-DSA-44, ML-DSA-65 and
    ML-DSA-87: a signature returned by `signInternal` (within `fuel` rejection-loop attempts)
    under a key pair returned by `keyGenInternal` verifies under `verifyInternal`. -/
theorem sign_correct (p : Params) (hp : Shipped p) (xi msg rnd : Bytes) (fuel : Nat)
    (pk sk sig : Bytes) (hkg : keyGenInternal p xi = some (pk, sk))
    (hsig : signInternal p sk msg rnd fuel = some sig) :
    verifyInternal p pk msg sig = true := by
  obtain ⟨heta, -, -, -, -, -, -, -, -⟩ := shipped_facts p hp
  unfold keyGenInternal at hkg
  dsimp only at hkg
  split at hkg
  · rename_i aHat s1 s2 hA hS
    simp only [Option.some.injEq, Prod.mk.injEq] at hkg
    obtain ⟨hpk, hsk⟩ := hkg
    obtain ⟨hs1, hs2, hs1e, hs2e⟩ := expandS_inv p heta _ s1 s2 hS
    have hseeds := shake256_length (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128
    have hrho : (slice (shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128) 0 32).length = 32 :=
      slice_length _ _ _ (by omega)
    have hkey : (slice (shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128) 96 32).length = 32 :=
      slice_length _ _ _ (by omega)
    generalize hrhoD : slice (shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128) 0 32 = rho
      at hrho hA hpk hsk
    generalize hkeyD : slice (shake256 (xi ++ [UInt8.ofNat p.k, UInt8.ofNat p.l]) 128) 96 32 = key
      at hkey hsk
    generalize ht : (Array.ofFn (n := p.k) fun i =>
        polyAdd (matVecInv p aHat (s1.map ntt))[i.val]! s2[i.val]!) = t at hpk hsk
    have htk : t.size = p.k := by rw [← ht]; simp
    have htc : ∀ i, i < p.k → Canon t[i]! := by
      intro i hi; rw [← ht, getElem!_ofFn _ _ i hi]; exact canon_polyAdd _ _
    have ht0 : ∀ i, i < p.k → (power2RoundVec t).2[i]! =
        t[i]!.map fun c => intToModQ (Spec.Rounding.power2Round c).2 := by
      intro i hi; exact getElem!_map _ t i (by omega)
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
    rw [← hpk] at hdec
    unfold signInternal at hsig
    rw [← hsk, hdec] at hsig
    simp only [hA] at hsig
    obtain ⟨kappa, hatt⟩ := signLoop_some _ _ _ _ _ _ _ _ _ _ hsig
    rw [← hpk, ← ht]
    rw [← ht] at hatt
    exact attempt_verifies p hp rho hrho aHat hA s1 s2 hs1 hs2 hs1e hs2e msg _ kappa sig hatt
  · cases hkg

/-- `sign_correct` for ML-DSA-44. -/
theorem sign_correct_mlDsa44 (xi msg rnd : Bytes) (fuel : Nat) (pk sk sig : Bytes)
    (hkg : keyGenInternal mlDsa44 xi = some (pk, sk))
    (hsig : signInternal mlDsa44 sk msg rnd fuel = some sig) :
    verifyInternal mlDsa44 pk msg sig = true :=
  sign_correct mlDsa44 (Or.inl rfl) xi msg rnd fuel pk sk sig hkg hsig

/-- `sign_correct` for ML-DSA-65. -/
theorem sign_correct_mlDsa65 (xi msg rnd : Bytes) (fuel : Nat) (pk sk sig : Bytes)
    (hkg : keyGenInternal mlDsa65 xi = some (pk, sk))
    (hsig : signInternal mlDsa65 sk msg rnd fuel = some sig) :
    verifyInternal mlDsa65 pk msg sig = true :=
  sign_correct mlDsa65 (Or.inr (Or.inl rfl)) xi msg rnd fuel pk sk sig hkg hsig

/-- `sign_correct` for ML-DSA-87. -/
theorem sign_correct_mlDsa87 (xi msg rnd : Bytes) (fuel : Nat) (pk sk sig : Bytes)
    (hkg : keyGenInternal mlDsa87 xi = some (pk, sk))
    (hsig : signInternal mlDsa87 sk msg rnd fuel = some sig) :
    verifyInternal mlDsa87 pk msg sig = true :=
  sign_correct mlDsa87 (Or.inr (Or.inr rfl)) xi msg rnd fuel pk sk sig hkg hsig

/-- `verify` corollary (FIPS 204 Algorithms 2 and 3, with context string). -/
theorem sign_verify_correct (p : Params) (hp : Shipped p) (xi msg ctx rnd : Bytes) (fuel : Nat)
    (pk sk sig : Bytes) (hkg : keyGenInternal p xi = some (pk, sk))
    (hsig : sign p sk msg ctx rnd fuel = some sig) :
    verify p pk msg ctx sig = true := by
  unfold sign at hsig
  unfold verify
  split at hsig
  · cases hsig
  · rename_i hctx
    rw [ite_eq_right hctx]
    exact sign_correct p hp xi _ rnd fuel pk sk sig hkg hsig

/-- Deterministic-signing corollary. -/
theorem sign_deterministic_correct (p : Params) (hp : Shipped p) (xi msg ctx : Bytes) (fuel : Nat)
    (pk sk sig : Bytes) (hkg : keyGenInternal p xi = some (pk, sk))
    (hsig : signDeterministic p sk msg ctx fuel = some sig) :
    verify p pk msg ctx sig = true :=
  sign_verify_correct p hp xi msg ctx _ fuel pk sk sig hkg hsig

end MlDsaGateB.SignCorrect
