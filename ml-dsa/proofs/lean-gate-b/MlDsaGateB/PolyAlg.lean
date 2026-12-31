import Spec.Fips204

/-!
# Coefficient algebra over `Z_q` for canonical residue polynomials

Every `Spec.Ntt.Poly` coefficient `x` is viewed as `fq x : Fin q`; the spec's
`polyAdd`, `polySub`, `multiplyNTTs` and the `rowDot` fold become ring operations
and finite sums in `Fin q`, where `grind` normalizes commutative-ring identities.
-/

namespace MlDsaGateB.PolyAlg

open Spec.Ntt Spec.Fips204

instance : NeZero q := ⟨by decide⟩

/-- Residue class of a natural number in `Z_q`. -/
def fq (x : Nat) : Fin q := Fin.ofNat q x

theorem fq_val (x : Nat) : (fq x).val = x % q := rfl

theorem fq_eq_iff (x y : Nat) : fq x = fq y ↔ x % q = y % q := by
  constructor
  · intro h; have := congrArg Fin.val h; simpa [fq_val] using this
  · intro h; apply Fin.ext; simpa [fq_val] using h

theorem fq_mod (x : Nat) : fq (x % q) = fq x := by
  rw [fq_eq_iff]; exact Nat.mod_mod _ _

theorem fq_add (x y : Nat) : fq ((x + y) % q) = fq x + fq y := by
  apply Fin.ext; simp [fq_val, Fin.val_add, Nat.add_mod]

theorem fq_mul (x y : Nat) : fq ((x * y) % q) = fq x * fq y := by
  apply Fin.ext; simp [fq_val, Fin.val_mul, Nat.mul_mod]

theorem fq_mul' (x y : Nat) : fq (x * y) = fq x * fq y := by rw [← fq_mod, fq_mul]

theorem fq_add' (x y : Nat) : fq (x + y) = fq x + fq y := by rw [← fq_mod, fq_add]

theorem fq_sub (x y : Nat) : fq ((x % q + q - y % q) % q) = fq x - fq y := by
  apply Fin.ext
  have hy : y % q < q := Nat.mod_lt _ (by decide)
  have hx : x % q < q := Nat.mod_lt _ (by decide)
  rw [fq_val, Fin.sub_def]
  simp only [fq_val]
  have : x % q + q - y % q = (q - y % q) + x % q := by omega
  rw [this, Nat.add_comm, Nat.mod_mod]

/-- Coefficient view of a polynomial. -/
def ev (a : Poly) (j : Nat) : Fin q := fq a[j]!

/-- Canonical polynomial: exactly 256 residues in `[0, q)`. -/
def Canon (a : Poly) : Prop := a.size = 256 ∧ ∀ j, j < 256 → a[j]! < q

theorem getElem!_ofFn {α : Type} [Inhabited α] (m : Nat) (f : Fin m → α) (j : Nat) (hj : j < m) :
    (Array.ofFn f)[j]! = f ⟨j, hj⟩ := by
  rw [getElem!_pos (Array.ofFn f) j (by simpa using hj)]
  simp

theorem getElem!_map {α β : Type} [Inhabited α] [Inhabited β] (f : α → β) (a : Array α) (j : Nat)
    (hj : j < a.size) : (a.map f)[j]! = f a[j]! := by
  rw [getElem!_pos (a.map f) j (by simpa using hj), getElem!_pos a j hj]
  simp

theorem polyAdd_get (f g : Poly) (j : Nat) (hj : j < 256) :
    (polyAdd f g)[j]! = (f[j]! + g[j]!) % q := by
  unfold polyAdd; rw [getElem!_ofFn n _ j (by unfold n; omega)]; rfl

theorem polySub_get (f g : Poly) (j : Nat) (hj : j < 256) :
    (polySub f g)[j]! = (f[j]! % q + q - g[j]! % q) % q := by
  unfold polySub; rw [getElem!_ofFn n _ j (by unfold n; omega)]; rfl

theorem multiplyNTTs_get (f g : Poly) (j : Nat) (hj : j < 256) :
    (multiplyNTTs f g)[j]! = (f[j]! * g[j]!) % q := by
  unfold multiplyNTTs; rw [getElem!_ofFn n _ j (by unfold n; omega)]; rfl

theorem polyAdd_size (f g : Poly) : (polyAdd f g).size = 256 := by simp [polyAdd, n]
theorem polySub_size (f g : Poly) : (polySub f g).size = 256 := by simp [polySub, n]
theorem multiplyNTTs_size (f g : Poly) : (multiplyNTTs f g).size = 256 := by simp [multiplyNTTs, n]

theorem ev_polyAdd (f g : Poly) (j : Nat) (hj : j < 256) : ev (polyAdd f g) j = ev f j + ev g j := by
  unfold ev; rw [polyAdd_get f g j hj, fq_add]

theorem ev_polySub (f g : Poly) (j : Nat) (hj : j < 256) : ev (polySub f g) j = ev f j - ev g j := by
  unfold ev; rw [polySub_get f g j hj, fq_sub]

theorem ev_multiplyNTTs (f g : Poly) (j : Nat) (hj : j < 256) :
    ev (multiplyNTTs f g) j = ev f j * ev g j := by
  unfold ev; rw [multiplyNTTs_get f g j hj, fq_mul]

theorem canon_polyAdd (f g : Poly) : Canon (polyAdd f g) :=
  ⟨polyAdd_size f g, fun j hj => by rw [polyAdd_get f g j hj]; exact Nat.mod_lt _ (by decide)⟩

theorem canon_polySub (f g : Poly) : Canon (polySub f g) :=
  ⟨polySub_size f g, fun j hj => by rw [polySub_get f g j hj]; exact Nat.mod_lt _ (by decide)⟩

theorem canon_multiplyNTTs (f g : Poly) : Canon (multiplyNTTs f g) :=
  ⟨multiplyNTTs_size f g, fun j hj => by rw [multiplyNTTs_get f g j hj]; exact Nat.mod_lt _ (by decide)⟩

theorem canon_zeroPoly : Canon zeroPoly := by
  refine ⟨by simp [zeroPoly, n], fun j hj => ?_⟩
  unfold zeroPoly
  rw [getElem!_pos (Array.replicate n 0) j (by simp [n]; omega)]
  simp [q]

/-- Extensionality for canonical polynomials through the `Z_q` view. -/
theorem canon_ext (a b : Poly) (ha : Canon a) (hb : Canon b) (h : ∀ j, j < 256 → ev a j = ev b j) :
    a = b := by
  apply Array.ext
  · rw [ha.1, hb.1]
  · intro j h1 h2
    have hj : j < 256 := by rw [ha.1] at h1; exact h1
    have e := h j hj
    unfold ev at e
    rw [fq_eq_iff, Nat.mod_eq_of_lt (ha.2 j hj), Nat.mod_eq_of_lt (hb.2 j hj)] at e
    rw [getElem!_pos a j h1, getElem!_pos b j h2] at e
    exact e

/-- Finite sum `Σ_{m < l} g m` in `Z_q` (left fold, as in the spec). -/
def fsum (l : Nat) (g : Nat → Fin q) : Fin q :=
  (List.range l).foldl (fun acc m => acc + g m) 0

theorem foldl_add_shift (xs : List Nat) (g : Nat → Fin q) (a : Fin q) :
    xs.foldl (fun acc m => acc + g m) a = a + xs.foldl (fun acc m => acc + g m) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (a + g x), ih (0 + g x)]
    grind

theorem fsum_succ (l : Nat) (g : Nat → Fin q) : fsum (l + 1) g = fsum l g + g l := by
  unfold fsum; rw [List.range_succ, List.foldl_append]; simp

theorem fsum_add (l : Nat) (g h : Nat → Fin q) : fsum l (fun m => g m + h m) = fsum l g + fsum l h := by
  induction l with
  | zero => simp [fsum]
  | succ l ih => rw [fsum_succ, fsum_succ, fsum_succ, ih]; grind

theorem fsum_mul_left (l : Nat) (c : Fin q) (g : Nat → Fin q) :
    fsum l (fun m => c * g m) = c * fsum l g := by
  induction l with
  | zero => simp [fsum]; grind
  | succ l ih => rw [fsum_succ, fsum_succ, ih]; grind

theorem fsum_congr (l : Nat) (g h : Nat → Fin q) (e : ∀ m, m < l → g m = h m) : fsum l g = fsum l h := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [fsum_succ, fsum_succ, ih (fun m hm => e m (by omega)), e l (by omega)]

theorem rowDot_canon (l : Nat) (row v : Array Poly) : Canon (rowDot l row v) := by
  unfold rowDot
  cases l with
  | zero => simpa using canon_zeroPoly
  | succ l =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact canon_polyAdd _ _

theorem ev_zeroPoly (j : Nat) (hj : j < 256) : ev zeroPoly j = 0 := by
  unfold ev zeroPoly
  rw [getElem!_pos (Array.replicate n 0) j (by rw [Array.size_replicate]; unfold n; omega),
    Array.getElem_replicate]
  apply Fin.ext; rfl

/-- `rowDot` is the `Z_q` sum of pointwise products. -/
theorem ev_rowDot (l : Nat) (row v : Array Poly) (j : Nat) (hj : j < 256) :
    ev (rowDot l row v) j = fsum l (fun m => ev row[m]! j * ev v[m]! j) := by
  induction l with
  | zero => exact ev_zeroPoly j hj
  | succ l ih =>
    have : rowDot (l + 1) row v = polyAdd (rowDot l row v) (multiplyNTTs row[l]! v[l]!) := by
      unfold rowDot; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [this, ev_polyAdd _ _ j hj, ih, ev_multiplyNTTs _ _ j hj, fsum_succ]

/-! ## Signed integers and centered representatives -/

theorem q_eq : q = 8380417 := rfl

/-- Residue class of an integer in `Z_q`. -/
def zq (x : Int) : Fin q := fq (x % (q : Int)).toNat

theorem zq_val (x : Int) : (zq x).val = (x % 8380417).toNat := by
  unfold zq; rw [fq_val, q_eq]
  have h1 := Int.emod_nonneg x (by decide : (8380417 : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by decide : (0 : Int) < 8380417)
  omega

theorem zq_eq_iff (x y : Int) : zq x = zq y ↔ x % 8380417 = y % 8380417 := by
  have hx := Int.emod_nonneg x (by decide : (8380417 : Int) ≠ 0)
  have hy := Int.emod_nonneg y (by decide : (8380417 : Int) ≠ 0)
  constructor
  · intro h; have := congrArg Fin.val h; rw [zq_val, zq_val] at this; omega
  · intro h; apply Fin.ext; rw [zq_val, zq_val, h]

theorem fq_val' (x : Nat) : (fq x).val = x % 8380417 := rfl

theorem zq_natCast (v : Nat) : zq (v : Int) = fq v := by
  apply Fin.ext; rw [zq_val, fq_val']; omega

theorem zq_add (x y : Int) : zq (x + y) = zq x + zq y := by
  apply Fin.ext
  rw [Fin.val_add, zq_val, zq_val, zq_val, q_eq]
  have hx := Int.emod_nonneg x (by decide : (8380417 : Int) ≠ 0)
  have hy := Int.emod_nonneg y (by decide : (8380417 : Int) ≠ 0)
  omega

theorem zq_mul (x y : Int) : zq (x * y) = zq x * zq y := by
  apply Fin.ext
  rw [Fin.val_mul, zq_val, zq_val, zq_val, q_eq]
  have hx := Int.emod_nonneg x (by decide : (8380417 : Int) ≠ 0)
  have hy := Int.emod_nonneg y (by decide : (8380417 : Int) ≠ 0)
  have hm : (x * y) % 8380417 = ((x % 8380417) * (y % 8380417)) % 8380417 := Int.mul_emod x y 8380417
  have e1 : (x % 8380417).toNat * (y % 8380417).toNat = ((x % 8380417) * (y % 8380417)).toNat := by
    rw [Int.toNat_mul hx hy]
  rw [e1, hm]
  have hp := Int.mul_nonneg hx hy
  omega

theorem zq_zero : zq 0 = 0 := by apply Fin.ext; rw [zq_val]; rfl

theorem zq_neg (x : Int) : zq (-x) = - zq x := by
  apply Fin.ext
  rw [Fin.val_neg', zq_val, zq_val]
  show ((-x) % 8380417).toNat = (8380417 - (x % 8380417).toNat) % 8380417
  omega

theorem centeredModQ_zq (v : Nat) : zq (centeredModQ v) = fq v := by
  apply Fin.ext
  rw [zq_val, fq_val']
  unfold centeredModQ
  rw [q_eq]
  split <;> omega

theorem centeredModQ_eq_of_zq (v : Nat) (S : Int) (_hv : v < q) (hS : S.natAbs ≤ (q - 1) / 2)
    (h : zq S = fq v) : centeredModQ v = S := by
  rw [← centeredModQ_zq v, zq_eq_iff] at h
  unfold centeredModQ at h ⊢
  rw [q_eq] at *
  split at h <;> split <;> omega

theorem centeredModQ_bounds (v : Nat) :
    -(((q - 1) / 2 : Nat) : Int) ≤ centeredModQ v ∧ centeredModQ v ≤ (((q - 1) / 2 : Nat) : Int) := by
  unfold centeredModQ
  rw [q_eq]
  split <;> omega

theorem centeredModQ_mod (v : Nat) : centeredModQ (v % q) = centeredModQ v := by
  unfold centeredModQ; rw [Nat.mod_mod]

theorem centeredModQ_negModQ (v : Nat) : centeredModQ (negModQ v) = - centeredModQ v := by
  unfold negModQ centeredModQ
  rw [q_eq]
  split <;> split <;> omega

theorem intToModQ_lt (x : Int) : intToModQ x < q := by
  dsimp only [intToModQ]
  rw [q_eq]
  omega

theorem fq_intToModQ (x : Int) : fq (intToModQ x) = zq x := by
  apply Fin.ext
  rw [zq_val, fq_val']
  dsimp only [intToModQ]
  rw [q_eq]
  omega

theorem centeredModQ_intToModQ (x : Int) (hx : x.natAbs ≤ (q - 1) / 2) : centeredModQ (intToModQ x) = x :=
  centeredModQ_eq_of_zq _ _ (intToModQ_lt x) hx (fq_intToModQ x).symm

theorem intToModQ_centeredModQ (v : Nat) (hv : v < q) : intToModQ (centeredModQ v) = v := by
  have h := fq_intToModQ (centeredModQ v)
  rw [centeredModQ_zq, fq_eq_iff, Nat.mod_eq_of_lt (intToModQ_lt _), Nat.mod_eq_of_lt hv] at h
  exact h

end MlDsaGateB.PolyAlg
