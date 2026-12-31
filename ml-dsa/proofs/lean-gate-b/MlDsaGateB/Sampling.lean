import Spec.Fips204
import MlDsaGateB.PolyAlg

/-!
# Sampling invariants: `SampleInBall`, `ExpandS`, and the `‖c·s‖∞ ≤ τ·η` bound

* `sampleInBall` returns a 256-coefficient polynomial with entries in `{0, 1, q-1}` and at
  most `τ` nonzero entries.
* `expandS` returns `l` (resp. `k`) polynomials of 256 residues with centered absolute
  value `≤ η`.
* A negacyclic-style accumulation `Σ_i c_i · s'_i` with such a `c` and `|s'_i| ≤ η` has
  centered absolute value `≤ τ·η`.
-/

namespace MlDsaGateB.Sampling

open Spec.Ntt Spec.Fips204 Spec.Keccak MlDsaGateB.PolyAlg

/-! ## Array updates and counting -/

theorem getElem!_set! (a : Poly) (i v x : Nat) :
    (a.set! i v)[x]! = if x = i ∧ i < a.size then v else a[x]! := by
  show (a.setIfInBounds i v)[x]! = _
  by_cases hx : x < a.size
  · rw [getElem!_pos (a.setIfInBounds i v) x (by simpa using hx), getElem!_pos a x hx,
      Array.getElem_setIfInBounds]
    rotate_left
    · exact hx
    by_cases h : i = x
    · subst h; simp [hx]
    · have : ¬ (x = i ∧ i < a.size) := fun h' => h h'.1.symm
      simp [h, this]
  · have hx' : ¬ x < (a.setIfInBounds i v).size := by simpa using hx
    rw [getElem!_neg (a.setIfInBounds i v) x hx', getElem!_neg a x hx]
    have : ¬ (x = i ∧ i < a.size) := fun h' => hx (h'.1 ▸ h'.2)
    simp [this]

theorem getElem!_set!_ne (a : Poly) (i v x : Nat) (hx : x ≠ i) : (a.set! i v)[x]! = a[x]! := by
  rw [getElem!_set!]; simp [hx]

theorem getElem!_set!_self (a : Poly) (i v : Nat) (hi : i < a.size) : (a.set! i v)[i]! = v := by
  rw [getElem!_set!]; simp [hi]

theorem size_set! (a : Poly) (i v : Nat) : (a.set! i v).size = a.size := by
  show (a.setIfInBounds i v).size = _; simp

/-- Indicator of a nonzero residue. -/
def ind (x : Nat) : Nat := if x != 0 then 1 else 0

theorem ind_le (x : Nat) : ind x ≤ 1 := by unfold ind; split <;> omega

/-- Number of nonzero coefficients among the first 256. -/
def nz (a : Poly) : Nat := (List.range 256).countP fun x => a[x]! != 0

theorem countP_update (f g : Nat → Bool) (i : Nat) (h : ∀ x, x ≠ i → f x = g x) :
    ∀ N, i < N → (List.range N).countP g + (if f i then 1 else 0) =
      (List.range N).countP f + (if g i then 1 else 0) := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ N ih =>
    intro hi
    rw [List.range_succ, List.countP_append, List.countP_append]
    by_cases hN : N = i
    · subst hN
      have e : (List.range N).countP g = (List.range N).countP f := by
        apply List.countP_congr
        intro x hx
        have : x ≠ N := by simp at hx; omega
        rw [h x this]
      rw [e]; simp only [List.countP_cons, List.countP_nil]
      split <;> split <;> omega
    · have e := ih (by omega)
      have e2 : g N = f N := (h N hN).symm
      simp only [List.countP_cons, List.countP_nil, e2]
      omega

theorem nz_set! (a : Poly) (ha : a.size = 256) (i v : Nat) (hi : i < 256) :
    nz (a.set! i v) + ind a[i]! = nz a + ind v := by
  unfold nz ind
  have := countP_update (fun x => a[x]! != 0) (fun x => (a.set! i v)[x]! != 0) i
    (fun x hx => by rw [getElem!_set!_ne a i v x hx]) 256 hi
  have e : (a.set! i v)[i]! = v := getElem!_set!_self a i v (by omega)
  simp only [e] at this
  omega

theorem nz_set!_le (a : Poly) (i v : Nat) : nz (a.set! i v) ≤ nz a + 1 := by
  by_cases hi : i < a.size ∧ i < 256
  · unfold nz
    have := countP_update (fun x => a[x]! != 0) (fun x => (a.set! i v)[x]! != 0) i
      (fun x hx => by rw [getElem!_set!_ne a i v x hx]) 256 hi.2
    split at this <;> split at this <;> omega
  · have : a.set! i v = a ∨ ¬ i < 256 := by
      by_cases h : i < a.size
      · exact Or.inr (fun h' => hi ⟨h, h'⟩)
      · left; show a.setIfInBounds i v = a; simp [Array.setIfInBounds, h]
    rcases this with e | h
    · rw [e]; omega
    · unfold nz
      have : (List.range 256).countP (fun x => (a.set! i v)[x]! != 0) =
          (List.range 256).countP (fun x => a[x]! != 0) := by
        apply List.countP_congr
        intro x hx
        have : x ≠ i := by simp at hx; omega
        rw [getElem!_set!_ne a i v x this]
      omega

/-! ## SampleInBall -/

/-- Ternary residue: `0`, `1`, or `-1 = q - 1`. -/
def Tern (x : Nat) : Prop := x = 0 ∨ x = 1 ∨ x = q - 1

/-- Invariant of the `SampleInBall` loop after `t` steps. -/
def BallInv (t : Nat) (c : Poly) : Prop :=
  c.size = 256 ∧ (∀ x, x < 256 → Tern c[x]!) ∧ nz c ≤ t

theorem sampleInBallDraw_le : ∀ (fuel : Nat) (xof : XofState) (i j : Nat) (xof' : XofState),
    sampleInBallDraw fuel xof i = some (j, xof') → j ≤ i ∧ j < 256 := by
  intro fuel
  induction fuel with
  | zero => intro xof i j xof' h; simp [sampleInBallDraw] at h
  | succ fuel ih =>
    intro xof i j xof' h
    simp only [sampleInBallDraw] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ⟨by assumption, UInt8.toNat_lt _⟩
    · exact ih _ _ _ _ h

theorem ballInv_step (t : Nat) (c : Poly) (hc : BallInv t c) (i j val : Nat) (hj : j < 256)
    (_hji : j ≤ i) (hval : val = q - 1 ∨ val = 1) :
    BallInv (t + 1) ((c.set! i c[j]!).set! j val) := by
  obtain ⟨hs, ht, hn⟩ := hc
  have hs1 : (c.set! i c[j]!).size = 256 := by rw [size_set!, hs]
  refine ⟨by rw [size_set!, hs1], ?_, ?_⟩
  · intro x hx
    rw [getElem!_set!, getElem!_set!]
    split
    · rcases hval with h | h <;> simp [Tern, h]
    · split
      · exact ht j hj
      · exact ht x hx
  · -- the moved value cancels: nz grows by at most one
    by_cases hi : i < 256
    · have e1 := nz_set! c hs i c[j]! hi
      have e2 := nz_set! (c.set! i c[j]!) hs1 j val hj
      have hcj : (c.set! i c[j]!)[j]! = c[j]! := by
        rw [getElem!_set!]; split
        · rename_i h; rw [h.1]
        · rfl
      rw [hcj] at e2
      have := ind_le val
      have := ind_le c[i]!
      omega
    · have e : c.set! i c[j]! = c := by
        show c.setIfInBounds i c[j]! = c; simp [Array.setIfInBounds, hs, hi]
      rw [e]
      have := nz_set!_le c j val
      omega

theorem foldl_opt_inv {σ : Type} (step : Option σ → Nat → Option σ) (P : Nat → σ → Prop)
    (hnone : ∀ k, step none k = none)
    (hstep : ∀ t s k s', P t s → step (some s) k = some s' → P (t + 1) s') :
    ∀ (L : List Nat) (t : Nat) (s s' : σ), P t s → L.foldl step (some s) = some s' →
      P (t + L.length) s' := by
  intro L
  induction L with
  | nil => intro t s s' hs h; simp at h; subst h; simpa using hs
  | cons k L ih =>
    intro t s s' hs h
    simp only [List.foldl_cons] at h
    cases hk : step (some s) k with
    | none =>
      rw [hk] at h
      have : ∀ L' : List Nat, L'.foldl step none = none := by
        intro L'; induction L' with
        | nil => rfl
        | cons a L' ih' => simp only [List.foldl_cons, hnone, ih']
      rw [this] at h; cases h
    | some s1 =>
      rw [hk] at h
      have := ih (t + 1) s1 s' (hstep t s k s1 hs hk) h
      simp only [List.length_cons]
      rwa [show t + (L.length + 1) = t + 1 + L.length by omega]

theorem ballInv_zero : BallInv 0 zeroPoly := by
  refine ⟨by simp [zeroPoly, n], fun x hx => ?_, ?_⟩
  · left; unfold zeroPoly
    rw [getElem!_pos (Array.replicate n 0) x (by simp [n]; omega)]; simp
  · unfold nz
    have : (List.range 256).countP (fun x => zeroPoly[x]! != 0) = 0 := by
      rw [List.countP_eq_zero]
      intro x hx
      unfold zeroPoly
      rw [getElem!_pos (Array.replicate n 0) x (by simp [n] at hx ⊢; omega)]; simp
    omega

/-- `SampleInBall` output: 256 ternary coefficients, at most `τ` of them nonzero. -/
theorem sampleInBall_inv (cTilde : Bytes) (tau : Nat) (c : Poly)
    (h : sampleInBall cTilde tau = some c) : BallInv tau c := by
  unfold sampleInBall at h
  simp only at h
  split at h
  · cases h
  · rename_i c' s xof hfold
    simp only [Option.some.injEq] at h
    subst h
    have := foldl_opt_inv _ (fun t (st : Poly × Nat × XofState) => BallInv t st.1)
      (fun k => rfl)
      (by
        intro t st k st' hinv hst
        obtain ⟨c0, signs, xof0⟩ := st
        simp only at hst
        split at hst
        · cases hst
        · rename_i j xof' hdraw
          simp only [Option.some.injEq] at hst
          subst hst
          have hj := sampleInBallDraw_le _ _ _ _ _ hdraw
          exact ballInv_step t c0 hinv _ j _ hj.2 hj.1 (by split <;> simp))
      (List.range tau) 0 _ _ ballInv_zero hfold
    simpa using this

/-! ## ExpandS -/

/-- Bounded residue: canonical with centered absolute value `≤ η`. -/
def EtaBounded (eta : Nat) (x : Nat) : Prop := x < q ∧ (centeredModQ x).natAbs ≤ eta

theorem coeffFromHalfByte_bound (b eta : Nat) (c : Int) (h : coeffFromHalfByte b eta = some c) :
    c.natAbs ≤ eta := by
  unfold coeffFromHalfByte at h
  split at h
  · rename_i hh; simp only [Option.some.injEq] at h; subst h
    have : b % 5 < 5 := Nat.mod_lt _ (by decide)
    omega
  · split at h
    · rename_i _ hh; simp only [Option.some.injEq] at h; subst h; omega
    · cases h

theorem etaBounded_intToModQ (eta : Nat) (heta : eta ≤ 4) (c : Int) (hc : c.natAbs ≤ eta) :
    EtaBounded eta (intToModQ c) :=
  ⟨intToModQ_lt c, by rw [centeredModQ_intToModQ c (by rw [q_eq]; omega)]; exact hc⟩

/-- Every entry of an array satisfies `P` (bang-indexed, below its size). -/
def AllEntries (P : Nat → Prop) (a : Poly) : Prop := ∀ x, x < a.size → P a[x]!

theorem allEntries_push (P : Nat → Prop) (a : Poly) (v : Nat) (ha : AllEntries P a) (hv : P v) :
    AllEntries P (a.push v) := by
  intro x hx
  simp only [Array.size_push] at hx
  rw [getElem!_pos (a.push v) x (by simpa using hx), Array.getElem_push]
  split
  · rename_i h; have := ha x h; rwa [getElem!_pos a x h] at this
  · exact hv

theorem rejStep_inv (eta : Nat) (heta : eta ≤ 4) (z : UInt8) (acc : Poly)
    (hacc : AllEntries (EtaBounded eta) acc) :
    AllEntries (EtaBounded eta)
      (let acc1 := match coeffFromHalfByte (z.toNat % 16) eta with
        | some c => acc.push (intToModQ c)
        | none => acc
      if acc1.size < 256 then
        match coeffFromHalfByte (z.toNat / 16) eta with
        | some c => acc1.push (intToModQ c)
        | none => acc1
      else acc1) := by
  have h1 : ∀ (b : Nat) (a : Poly), AllEntries (EtaBounded eta) a →
      AllEntries (EtaBounded eta)
        (match coeffFromHalfByte b eta with
         | some c => a.push (intToModQ c)
         | none => a) := by
    intro b a ha
    split
    · rename_i c hc
      exact allEntries_push _ _ _ ha (etaBounded_intToModQ eta heta c (coeffFromHalfByte_bound _ _ _ hc))
    · exact ha
  have h0 := h1 (z.toNat % 16) acc hacc
  generalize (match coeffFromHalfByte (z.toNat % 16) eta with
        | some c => acc.push (intToModQ c)
        | none => acc) = acc1 at h0 ⊢
  dsimp only
  split
  · exact h1 _ _ h0
  · exact h0

theorem rejBoundedPolyLoop_inv (eta : Nat) (heta : eta ≤ 4) :
    ∀ (fuel : Nat) (xof : XofState) (acc poly : Poly), AllEntries (EtaBounded eta) acc →
      rejBoundedPolyLoop eta fuel xof acc = some poly →
      poly.size = 256 ∧ AllEntries (EtaBounded eta) poly := by
  intro fuel
  induction fuel with
  | zero =>
    intro xof acc poly hacc h
    simp only [rejBoundedPolyLoop] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact ⟨by assumption, hacc⟩
    · cases h
  | succ fuel ih =>
    intro xof acc poly hacc h
    rw [rejBoundedPolyLoop] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact ⟨by assumption, hacc⟩
    · exact ih _ _ _ (rejStep_inv eta heta xof.nextByte.1 acc hacc) h

theorem optCollect_spec {α : Type} [Inhabited α] (n : Nat) (f : Nat → Option α) (xs : Array α)
    (h : optCollect n f = some xs) : xs.size = n ∧ ∀ i, i < n → f i = some xs[i]! := by
  unfold optCollect at h
  have key : ∀ (L : List Nat) (acc xs : Array α), L.foldl (fun acc i =>
      match acc with
      | none => none
      | some xs => match f i with
        | none => none
        | some x => some (xs.push x)) (some acc) = some xs →
      xs.size = acc.size + L.length ∧ (∀ i, i < acc.size → xs[i]! = acc[i]!) ∧
        ∀ m, m < L.length → f L[m]! = some xs[acc.size + m]! := by
    intro L
    induction L with
    | nil => intro acc xs h; simp at h; subst h; simp
    | cons a L ih =>
      intro acc xs h
      simp only [List.foldl_cons] at h
      cases hfa : f a with
      | none =>
        rw [hfa] at h
        have : ∀ L' : List Nat, L'.foldl (fun (acc : Option (Array α)) i =>
            match acc with
            | none => none
            | some xs => match f i with
              | none => none
              | some x => some (xs.push x)) none = none := by
          intro L'; induction L' with
          | nil => rfl
          | cons b L' ih' => simp only [List.foldl_cons]; exact ih'
        simp only at h; rw [this] at h; cases h
      | some x =>
        rw [hfa] at h
        simp only at h
        obtain ⟨hs, hpre, hf⟩ := ih (acc.push x) xs h
        simp only [Array.size_push] at hs hpre hf
        refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
        · intro i hi
          rw [hpre i (by omega), getElem!_pos (acc.push x) i (by simp; omega),
            getElem!_pos acc i hi, Array.getElem_push_lt]
        · intro m hm
          cases m with
          | zero =>
            simp only [List.getElem!_cons_zero, Nat.add_zero]
            rw [hfa, hpre acc.size (by omega), getElem!_pos (acc.push x) acc.size (by simp)]
            simp
          | succ m =>
            simp only [List.getElem!_cons_succ]
            rw [hf m (by simp at hm; omega)]
            congr 2; omega
  obtain ⟨hs, -, hf⟩ := key (List.range n) #[] xs h
  refine ⟨by simpa using hs, fun i hi => ?_⟩
  have := hf i (by simpa using hi)
  simp only [Array.size_empty, Nat.zero_add] at this
  rwa [getElem!_pos (List.range n) i (by simpa using hi), List.getElem_range] at this

/-- `ExpandS` output invariant. -/
theorem expandS_inv (p : Params) (heta : p.eta ≤ 4) (rho' : Bytes) (s1 s2 : Array Poly)
    (h : expandS p rho' = some (s1, s2)) :
    s1.size = p.l ∧ s2.size = p.k ∧
    (∀ i, i < p.l → s1[i]!.size = 256 ∧ AllEntries (EtaBounded p.eta) s1[i]!) ∧
    (∀ i, i < p.k → s2[i]!.size = 256 ∧ AllEntries (EtaBounded p.eta) s2[i]!) := by
  unfold expandS at h
  split at h
  · rename_i a b h1 h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hs1, hf1⟩ := optCollect_spec _ _ _ h1
    obtain ⟨hs2, hf2⟩ := optCollect_spec _ _ _ h2
    refine ⟨hs1, hs2, fun i hi => ?_, fun i hi => ?_⟩
    · exact rejBoundedPolyLoop_inv p.eta heta _ _ _ _ (fun x hx => by simp at hx) (hf1 i hi)
    · exact rejBoundedPolyLoop_inv p.eta heta _ _ _ _ (fun x hx => by simp at hx) (hf2 i hi)
  · cases h

/-! ## The `τ·η` bound for products with a sparse ternary polynomial -/

/-- Accumulated residue `Σ_{i<N} a_i · sh_i (mod q)` as computed by the negacyclic product. -/
def accum (a : Poly) (sh : Nat → Nat) (N : Nat) : Nat :=
  (List.range N).foldl (fun acc i => (acc + a[i]! * sh i) % q) 0

theorem accum_succ (a : Poly) (sh : Nat → Nat) (N : Nat) :
    accum a sh (N + 1) = (accum a sh N + a[N]! * sh N) % q := by
  unfold accum; rw [List.range_succ, List.foldl_append]; rfl

theorem tern_centered (x : Nat) (hx : Tern x) :
    (centeredModQ x).natAbs = (if x != 0 then 1 else 0) := by
  rcases hx with h | h | h <;> subst h <;> decide

theorem accum_bound (a : Poly) (sh : Nat → Nat) (eta : Nat) (ht : ∀ x, x < 256 → Tern a[x]!)
    (hsh : ∀ i, i < 256 → (centeredModQ (sh i)).natAbs ≤ eta) :
    ∀ N, N ≤ 256 → accum a sh N < q ∧ ∃ S : Int, zq S = fq (accum a sh N) ∧
      S.natAbs ≤ (List.range N).countP (fun x => a[x]! != 0) * eta := by
  intro N
  induction N with
  | zero => intro _; exact ⟨show (0 : Nat) < q by decide, 0, by rw [zq_zero]; rfl, by simp⟩
  | succ N ih =>
    intro hN
    obtain ⟨-, S, hS, hSb⟩ := ih (by omega)
    refine ⟨by rw [accum_succ]; exact Nat.mod_lt _ (by decide), ?_⟩
    refine ⟨S + centeredModQ a[N]! * centeredModQ (sh N), ?_, ?_⟩
    · rw [accum_succ, fq_add, fq_mul', zq_add, zq_mul, hS, centeredModQ_zq, centeredModQ_zq]
    · rw [List.range_succ, List.countP_append]
      have h1 := Int.natAbs_add_le S (centeredModQ a[N]! * centeredModQ (sh N))
      rw [Int.natAbs_mul] at h1
      have h2 := tern_centered _ (ht N (by omega))
      have h3 := hsh N (by omega)
      simp only [List.countP_cons, List.countP_nil]
      rw [h2] at h1
      have h4 := Nat.mul_le_mul_left (if a[N]! != 0 then 1 else 0) h3
      rw [Nat.add_mul]
      split at h1
      · rename_i hc; simp only [hc, ite_true] at h4 ⊢; omega
      · rename_i hc; simp only [hc] at h4 ⊢; simp at h1 ⊢; omega

/-- Final bound: with `nz a ≤ τ` and `τ·η ≤ (q-1)/2`, the accumulated product has centered
    absolute value `≤ τ·η`. -/
theorem accum_centered_bound (a : Poly) (sh : Nat → Nat) (eta tau : Nat)
    (ht : ∀ x, x < 256 → Tern a[x]!) (hnz : nz a ≤ tau)
    (hsh : ∀ i, i < 256 → (centeredModQ (sh i)).natAbs ≤ eta) (hsmall : tau * eta ≤ (q - 1) / 2) :
    (centeredModQ (accum a sh 256)).natAbs ≤ tau * eta := by
  obtain ⟨hlt, S, hS, hSb⟩ := accum_bound a sh eta ht hsh 256 (Nat.le_refl _)
  have hb : S.natAbs ≤ tau * eta :=
    Nat.le_trans hSb (Nat.mul_le_mul_right eta hnz)
  rw [centeredModQ_eq_of_zq _ S hlt (Nat.le_trans hb hsmall) hS]
  exact hb

end MlDsaGateB.Sampling
