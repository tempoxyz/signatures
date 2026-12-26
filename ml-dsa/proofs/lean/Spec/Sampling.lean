import Spec.Arithmetic

/-!
# ML-DSA Sampling Specifications (FIPS 204 Algorithms 14, 15, 29, 30, 31)

Pure functional specifications of rejection sampling and challenge sampling over abstract
byte streams, together with range and Hamming-weight invariants.
-/

namespace MlDsaSpec

open MLDSA

/-- FIPS 204 Algorithm 14 `CoeffFromThreeBytes`: clears the top bit of `b2` and accepts if `< Q`. -/
def coeffFromThreeBytes (b0 b1 b2 : UInt8) : Option Elem :=
  let b2p := b2.toNat % 128
  let z := b2p * 65536 + b1.toNat * 256 + b0.toNat
  if h : z < Q then some ⟨z, h⟩ else none

theorem coeffFromThreeBytes_lt_q (b0 b1 b2 : UInt8) (e : Elem)
    (_h : coeffFromThreeBytes b0 b1 b2 = some e) :
    e.val < Q := e.property

/-- FIPS 204 Algorithm 15 `CoeffFromHalfByte` for `η ∈ {2, 4}`. -/
def coeffFromHalfByte (b : UInt8) (eta : Nat) : Option Coeff :=
  if eta = 2 then
    if b.toNat < 15 then
      some (Int.cast ((2 : ℤ) - ((b.toNat % 5 : Nat) : ℤ)))
    else none
  else if eta = 4 then
    if b.toNat < 9 then
      some (Int.cast ((4 : ℤ) - (b.toNat : ℤ)))
    else none
  else none

/-- Every accepted coefficient from `coeffFromHalfByte` has centered norm `≤ η`. -/
theorem coeffFromHalfByte_norm_le (b : UInt8) (eta : Nat) (c : Coeff)
    (h : coeffFromHalfByte b eta = some c) :
    elemInfNorm c ≤ eta := by
  unfold coeffFromHalfByte at h
  split_ifs at h with h2 h15 h4 h9
  · injection h with hc
    subst hc
    have hrem : b.toNat % 5 < 5 := Nat.mod_lt _ (by decide)
    rw [elemInfNorm_eq_natAbs_centeredRepr]
    have hbound : ((2 : ℤ) - ((b.toNat % 5 : Nat) : ℤ)).natAbs ≤ 2 := by omega
    have hcr := LatticeCrypto.centeredRepr_intCast_eq_of_natAbs_le
      (q := Q) ((2 : ℤ) - ((b.toNat % 5 : Nat) : ℤ)) hbound (by decide)
    rw [hcr]
    omega
  · injection h with hc
    subst hc
    rw [elemInfNorm_eq_natAbs_centeredRepr]
    have hbound : ((4 : ℤ) - (b.toNat : ℤ)).natAbs ≤ 4 := by omega
    have hcr := LatticeCrypto.centeredRepr_intCast_eq_of_natAbs_le
      (q := Q) ((4 : ℤ) - (b.toNat : ℤ)) hbound (by decide)
    rw [hcr]
    omega

/-- One step of FIPS 204 Algorithm 29 `SampleInBall`:
    swaps position `j ≤ i` into `i` and writes `±1` at `j`. -/
def sampleInBallStep (c : Fin N → Coeff) (i j : Fin N) (signBit : Bool) : Fin N → Coeff :=
  fun idx =>
    if idx = j then (if signBit then (-1 : Coeff) else (1 : Coeff))
    else if idx = i then c j
    else c idx

/-- Predicate: every coefficient is in `{-1, 0, 1}`. -/
def IsTernaryPoly (c : Fin N → Coeff) : Prop :=
  ∀ idx : Fin N, c idx = 0 ∨ c idx = 1 ∨ c idx = -1

/-- Count of nonzero coefficients in `c`. -/
def hammingWeightPoly (c : Fin N → Coeff) : Nat :=
  (Finset.univ.filter (fun idx : Fin N => c idx ≠ 0)).card

theorem one_ne_zero_coeff : (1 : Coeff) ≠ 0 := by decide
theorem neg_one_ne_zero_coeff : (-1 : Coeff) ≠ 0 := by decide

/-- `sampleInBallStep` preserves ternarity. -/
theorem sampleInBallStep_ternary (c : Fin N → Coeff) (hc : IsTernaryPoly c)
    (i j : Fin N) (signBit : Bool) :
    IsTernaryPoly (sampleInBallStep c i j signBit) := by
  intro idx
  unfold sampleInBallStep
  by_cases hj : idx = j
  · simp only [hj, ↓reduceIte]
    cases signBit <;> simp
  · simp only [hj, ↓reduceIte]
    by_cases hi : idx = i
    · simp only [hi, ↓reduceIte]
      exact hc j
    · simp only [hi, ↓reduceIte]
      exact hc idx

/-- When `c i = 0` (invariant of `SampleInBall` since `i` has not been visited yet),
    `sampleInBallStep` increases the Hamming weight by exactly 1. -/
theorem sampleInBallStep_weight (c : Fin N → Coeff) (i j : Fin N) (signBit : Bool)
    (hi0 : c i = 0) :
    hammingWeightPoly (sampleInBallStep c i j signBit) = hammingWeightPoly c + 1 := by
  unfold hammingWeightPoly sampleInBallStep
  have hsign : (if signBit then (-1 : Coeff) else (1 : Coeff)) ≠ 0 := by
    cases signBit
    · exact one_ne_zero_coeff
    · exact neg_one_ne_zero_coeff
  by_cases hji : j = i
  · subst hji
    have heq :
        Finset.univ.filter (fun idx : Fin N =>
          (if idx = j then if signBit then (-1 : Coeff) else 1
           else if idx = j then c j else c idx) ≠ 0) =
        insert j (Finset.univ.filter (fun idx : Fin N => c idx ≠ 0)) := by
      ext idx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hidx : idx = j
      · subst hidx; simp [hsign]
      · simp [hidx]
    rw [heq, Finset.card_insert_of_notMem]
    simp [hi0]
  · by_cases hcj : c j = 0
    · have heq :
          Finset.univ.filter (fun idx : Fin N =>
            (if idx = j then if signBit then (-1 : Coeff) else 1
             else if idx = i then c j else c idx) ≠ 0) =
          insert j (Finset.univ.filter (fun idx : Fin N => c idx ≠ 0)) := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases h1 : idx = j
        · subst h1; simp [hsign]
        · by_cases h2 : idx = i
          · subst h2; simp [h1, hcj, hi0]
          · simp [h1, h2]
      rw [heq, Finset.card_insert_of_notMem]
      simp [hcj]
    · have heq :
          Finset.univ.filter (fun idx : Fin N =>
            (if idx = j then if signBit then (-1 : Coeff) else 1
             else if idx = i then c j else c idx) ≠ 0) =
          insert i (Finset.univ.filter (fun idx : Fin N => c idx ≠ 0)) := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases h1 : idx = j
        · subst h1; simp [hsign, hcj, hji]
        · by_cases h2 : idx = i
          · subst h2; simp [h1, hcj]
          · simp [h1, h2]
      rw [heq, Finset.card_insert_of_notMem]
      simp [hi0]

/-- Iterate `sampleInBallStep` over `i = 256 - tau .. 255` given valid indices `j(t) ≤ 256 - tau + t`
    and sign bits `s(t)`. -/
def sampleInBallIter (tau : Nat) (htau : tau ≤ N)
    (jFn : Fin tau → Fin N) (sFn : Fin tau → Bool) : Fin N → Coeff :=
  go tau (Nat.le_refl tau)
where
  go : (k : Nat) → k ≤ tau → (Fin N → Coeff)
  | 0, _ => fun _ => 0
  | k + 1, hk =>
    let prev := go k (Nat.le_of_succ_le hk)
    let i : Fin N := ⟨N - tau + k, by omega⟩
    sampleInBallStep prev i (jFn ⟨k, hk⟩) (sFn ⟨k, hk⟩)

theorem sampleInBallIter_go_zero_above (tau : Nat) (htau : tau ≤ N)
    (jFn : Fin tau → Fin N) (sFn : Fin tau → Bool)
    (hj : ∀ t : Fin tau, (jFn t).val ≤ N - tau + t.val) :
    ∀ (k : Nat) (hk : k ≤ tau) (idx : Fin N),
      N - tau + k ≤ idx.val → sampleInBallIter.go tau htau jFn sFn k hk idx = 0 := by
  intro k
  induction k with
  | zero =>
    intro hk idx _
    rfl
  | succ k ih =>
    intro hk idx hidx
    unfold sampleInBallIter.go sampleInBallStep
    have hjk := hj ⟨k, hk⟩
    dsimp at hjk
    have hne_j : idx ≠ jFn ⟨k, hk⟩ := by
      intro heq
      rw [heq] at hidx
      omega
    have hne_i : idx ≠ ⟨N - tau + k, by omega⟩ := by
      intro heq
      have := congrArg Fin.val heq
      dsimp at this
      omega
    simp only [hne_j, ↓reduceIte, hne_i]
    exact ih (Nat.le_of_succ_le hk) idx (by omega)

theorem sampleInBallIter_ternary (tau : Nat) (htau : tau ≤ N)
    (jFn : Fin tau → Fin N) (sFn : Fin tau → Bool) :
    IsTernaryPoly (sampleInBallIter tau htau jFn sFn) := by
  unfold sampleInBallIter
  suffices ∀ (k : Nat) (hk : k ≤ tau), IsTernaryPoly (sampleInBallIter.go tau htau jFn sFn k hk) by
    exact this tau (Nat.le_refl tau)
  intro k
  induction k with
  | zero =>
    intro _ idx; exact Or.inl rfl
  | succ k ih =>
    intro hk
    exact sampleInBallStep_ternary _ (ih (Nat.le_of_succ_le hk)) _ _ _

theorem sampleInBallIter_weight (tau : Nat) (htau : tau ≤ N)
    (jFn : Fin tau → Fin N) (sFn : Fin tau → Bool)
    (hj : ∀ t : Fin tau, (jFn t).val ≤ N - tau + t.val) :
    hammingWeightPoly (sampleInBallIter tau htau jFn sFn) = tau := by
  unfold sampleInBallIter
  suffices ∀ (k : Nat) (hk : k ≤ tau),
      hammingWeightPoly (sampleInBallIter.go tau htau jFn sFn k hk) = k by
    exact this tau (Nat.le_refl tau)
  intro k
  induction k with
  | zero =>
    intro _
    simp [hammingWeightPoly, sampleInBallIter.go]
  | succ k ih =>
    intro hk
    unfold sampleInBallIter.go
    have hi0 : sampleInBallIter.go tau htau jFn sFn k (Nat.le_of_succ_le hk)
        ⟨N - tau + k, by omega⟩ = 0 :=
      sampleInBallIter_go_zero_above tau htau jFn sFn hj k (Nat.le_of_succ_le hk)
        ⟨N - tau + k, by omega⟩ (Nat.le_refl _)
    rw [sampleInBallStep_weight _ _ _ _ hi0, ih (Nat.le_of_succ_le hk)]

end MlDsaSpec
