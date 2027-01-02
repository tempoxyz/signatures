import Spec.Ntt

/-!
# Algebraic facts about the executable FIPS 204 NTT specification

The executable list transforms are related, through the reduction map
'Nat → Fin q', to a transform on lists over an arbitrary commutative ring.
Linearity, invertibility and the convolution theorem are proved there and
transported back; canonical arrays are determined by their residues.
-/

namespace MlDsaGateB.NttAlgebra

open Spec.Ntt

/-- Canonical representative: 256 coefficients, each reduced modulo `q`. -/
def canon (f : Poly) : Poly := Array.ofFn (n := 256) fun i => f[i.val]! % q

/-- Coefficient `k` of `X^i * b` in `Z_q[X]/(X^256+1)`. -/
def shiftCoeff (b : Poly) (i k : Nat) : Nat :=
  if i ≤ k then b[k - i]! % q else (q - b[k + 256 - i]! % q) % q

/-- Schoolbook product in `Z_q[X]/(X^256+1)`. -/
def negacyclicMul (a b : Poly) : Poly :=
  Array.ofFn (n := 256) fun k =>
    (List.range 256).foldl (fun acc i => (acc + a[i]! * shiftCoeff b i k.val) % q) 0

/-! ## Transforms over a commutative ring -/

section Ring

variable {R : Type} [Lean.Grind.CommRing R]

/-- Forward layer; block `j` uses twiddle `z (m + j)`. -/
def layerR (z : Nat → R) (len : Nat) : Nat → Nat → List R → List R
  | 0, _, _ => []
  | blk + 1, m, xs =>
    List.zipWith (fun u v => u + z m * v) (xs.take len) ((xs.drop len).take len) ++
    List.zipWith (fun u v => u - z m * v) (xs.take len) ((xs.drop len).take len) ++
    layerR z len blk (m + 1) ((xs.drop len).drop len)

/-- Inverse layer; block `j` uses twiddle `w (m - j)`. -/
def ilayerR (w : Nat → R) (len : Nat) : Nat → Nat → List R → List R
  | 0, _, _ => []
  | blk + 1, m, xs =>
    List.zipWith (fun t u => t + u) (xs.take len) ((xs.drop len).take len) ++
    List.zipWith (fun t u => w m * (t - u)) (xs.take len) ((xs.drop len).take len) ++
    ilayerR w len blk (m - 1) ((xs.drop len).drop len)

theorem split3 {α : Type} (len blk : Nat) (xs : List α) (h : xs.length = 2 * len * (blk + 1)) :
    ∃ lo hi rest, xs = lo ++ hi ++ rest ∧ lo.length = len ∧ hi.length = len ∧
      rest.length = 2 * len * blk := by
  have h' : xs.length = 2 * len * blk + 2 * len := by rw [h, Nat.mul_succ]
  refine ⟨xs.take len, (xs.drop len).take len, (xs.drop len).drop len, ?_, ?_, ?_, ?_⟩
  · rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · simp; omega
  · simp; omega
  · simp; omega

theorem layerR_app (z : Nat → R) (len blk m : Nat) (lo hi rest : List R)
    (h1 : lo.length = len) (h2 : hi.length = len) :
    layerR z len (blk + 1) m (lo ++ hi ++ rest) =
      List.zipWith (fun u v => u + z m * v) lo hi ++
      List.zipWith (fun u v => u - z m * v) lo hi ++ layerR z len blk (m + 1) rest := by
  subst h1
  simp only [layerR, List.append_assoc, List.take_left, List.drop_left]
  rw [← h2]
  simp only [List.take_left, List.drop_left]

theorem ilayerR_app (w : Nat → R) (len blk m : Nat) (lo hi rest : List R)
    (h1 : lo.length = len) (h2 : hi.length = len) :
    ilayerR w len (blk + 1) m (lo ++ hi ++ rest) =
      List.zipWith (fun t u => t + u) lo hi ++
      List.zipWith (fun t u => w m * (t - u)) lo hi ++ ilayerR w len blk (m - 1) rest := by
  subst h1
  simp only [ilayerR, List.append_assoc, List.take_left, List.drop_left]
  rw [← h2]
  simp only [List.take_left, List.drop_left]

theorem layerR_length (z : Nat → R) (len blk : Nat) : ∀ (m : Nat) (xs : List R),
    xs.length = 2 * len * blk → (layerR z len blk m xs).length = 2 * len * blk := by
  induction blk with
  | zero => intro m xs _; rfl
  | succ blk ih =>
    intro m xs h
    obtain ⟨lo, hi, rest, rfl, h1, h2, h3⟩ := split3 len blk xs h
    rw [layerR_app _ _ _ _ _ _ _ h1 h2, Nat.mul_succ]
    simp [ih _ _ h3, h1, h2]; omega

theorem ilayerR_length (w : Nat → R) (len blk : Nat) : ∀ (m : Nat) (xs : List R),
    xs.length = 2 * len * blk → (ilayerR w len blk m xs).length = 2 * len * blk := by
  induction blk with
  | zero => intro m xs _; rfl
  | succ blk ih =>
    intro m xs h
    obtain ⟨lo, hi, rest, rfl, h1, h2, h3⟩ := split3 len blk xs h
    rw [ilayerR_app _ _ _ _ _ _ _ h1 h2, Nat.mul_succ]
    simp [ih _ _ h3, h1, h2]; omega

/-- Linear combination of two lists. -/
def lc (α β : R) (as bs : List R) : List R := List.zipWith (fun a b => α * a + β * b) as bs

theorem lc_length (α β : R) (as bs : List R) (h : as.length = bs.length) :
    (lc α β as bs).length = bs.length := by simp [lc, h]

theorem lc_append (α β : R) (a b c d : List R) (h : a.length = c.length) :
    lc α β (a ++ b) (c ++ d) = lc α β a c ++ lc α β b d := by
  unfold lc; exact List.zipWith_append h

theorem zip_lc (f : R → R → R) (α β : R)
    (hf : ∀ a b c d, f (α * a + β * b) (α * c + β * d) = α * f a c + β * f b d) :
    ∀ (a b c d : List R), List.zipWith f (lc α β a b) (lc α β c d) =
      lc α β (List.zipWith f a c) (List.zipWith f b d) := by
  intro a
  induction a with
  | nil => intro b c d; simp [lc]
  | cons x a ih =>
    intro b c d
    cases b with
    | nil => simp [lc]
    | cons y b =>
      cases c with
      | nil => simp [lc]
      | cons u c =>
        cases d with
        | nil => simp [lc]
        | cons v d =>
          have := ih b c d
          simp only [lc] at this
          simp [lc, hf, this]

theorem layerR_lc (z : Nat → R) (α β : R) (len blk : Nat) : ∀ (m : Nat) (as bs : List R),
    as.length = 2 * len * blk → bs.length = 2 * len * blk →
    layerR z len blk m (lc α β as bs) = lc α β (layerR z len blk m as) (layerR z len blk m bs) := by
  induction blk with
  | zero => intro m as bs _ _; rfl
  | succ blk ih =>
    intro m as bs ha hb
    obtain ⟨lo, hi, rest, rfl, h1, h2, h3⟩ := split3 len blk as ha
    obtain ⟨lo', hi', rest', rfl, h1', h2', h3'⟩ := split3 len blk bs hb
    rw [lc_append _ _ _ _ _ _ (by simp [h1, h2, h1', h2']), lc_append _ _ _ _ _ _ (by omega),
      layerR_app _ _ _ _ _ _ _ (by rw [lc_length] <;> omega) (by rw [lc_length] <;> omega),
      layerR_app _ _ _ _ _ _ _ h1 h2, layerR_app _ _ _ _ _ _ _ h1' h2',
      lc_append _ _ _ _ _ _ (by simp [h1, h2, h1', h2']),
      lc_append _ _ _ _ _ _ (by simp [h1, h2, h1', h2']), ih _ _ _ h3 h3',
      zip_lc _ _ _ (by intros; grind), zip_lc _ _ _ (by intros; grind)]

theorem ilayerR_lc (w : Nat → R) (α β : R) (len blk : Nat) : ∀ (m : Nat) (as bs : List R),
    as.length = 2 * len * blk → bs.length = 2 * len * blk →
    ilayerR w len blk m (lc α β as bs) =
      lc α β (ilayerR w len blk m as) (ilayerR w len blk m bs) := by
  induction blk with
  | zero => intro m as bs _ _; rfl
  | succ blk ih =>
    intro m as bs ha hb
    obtain ⟨lo, hi, rest, rfl, h1, h2, h3⟩ := split3 len blk as ha
    obtain ⟨lo', hi', rest', rfl, h1', h2', h3'⟩ := split3 len blk bs hb
    rw [lc_append _ _ _ _ _ _ (by simp [h1, h2, h1', h2']), lc_append _ _ _ _ _ _ (by omega),
      ilayerR_app _ _ _ _ _ _ _ (by rw [lc_length] <;> omega) (by rw [lc_length] <;> omega),
      ilayerR_app _ _ _ _ _ _ _ h1 h2, ilayerR_app _ _ _ _ _ _ _ h1' h2',
      lc_append _ _ _ _ _ _ (by simp [h1, h2, h1', h2']),
      lc_append _ _ _ _ _ _ (by simp [h1, h2, h1', h2']), ih _ _ _ h3 h3',
      zip_lc _ _ _ (by intros; grind), zip_lc _ _ _ (by intros; grind)]

/-- Scalar multiple of a list. -/
def sc (c : R) (xs : List R) : List R := xs.map (c * ·)

theorem sc_length (c : R) (xs : List R) : (sc c xs).length = xs.length := by simp [sc]

theorem sc_sc (c d : R) (xs : List R) : sc c (sc d xs) = sc (c * d) xs := by
  simp only [sc, List.map_map]
  apply List.map_congr_left
  intro a _
  simp only [Function.comp]
  grind

theorem sc_one (c : R) (h : c = 1) (xs : List R) : sc c xs = xs := by
  subst h
  simp only [sc]
  conv => rhs; rw [← List.map_id xs]
  apply List.map_congr_left
  intro a _
  simp only [id]
  grind

theorem sc_eq_lc (c : R) (xs : List R) : sc c xs = lc c 0 xs xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sc, lc] at ih
    simp only [sc, lc, List.map_cons, List.zipWith_cons_cons, ih]
    congr 1
    grind

theorem layerR_sc (z : Nat → R) (c : R) (len blk m : Nat) (xs : List R)
    (h : xs.length = 2 * len * blk) :
    layerR z len blk m (sc c xs) = sc c (layerR z len blk m xs) := by
  rw [sc_eq_lc, sc_eq_lc, layerR_lc _ _ _ _ _ _ _ _ h h]

theorem ilayerR_sc (w : Nat → R) (c : R) (len blk m : Nat) (xs : List R)
    (h : xs.length = 2 * len * blk) :
    ilayerR w len blk m (sc c xs) = sc c (ilayerR w len blk m xs) := by
  rw [sc_eq_lc, sc_eq_lc, ilayerR_lc _ _ _ _ _ _ _ _ h h]

theorem zip_zip_fst (f g h : R → R → R) (c : R) (hf : ∀ a b, h (f a b) (g a b) = c * a) :
    ∀ (as bs : List R), as.length = bs.length →
      List.zipWith h (List.zipWith f as bs) (List.zipWith g as bs) = sc c as := by
  intro as
  induction as with
  | nil => intro bs _; rfl
  | cons a as ih =>
    intro bs hl
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have := ih bs (by simpa using hl)
      simp only [sc] at this
      simp [sc, hf, this]

theorem zip_zip_snd (f g h : R → R → R) (c : R) (hf : ∀ a b, h (f a b) (g a b) = c * b) :
    ∀ (as bs : List R), as.length = bs.length →
      List.zipWith h (List.zipWith f as bs) (List.zipWith g as bs) = sc c bs := by
  intro as
  induction as with
  | nil => intro bs hl; cases bs with
    | nil => rfl
    | cons b bs => simp at hl
  | cons a as ih =>
    intro bs hl
    cases bs with
    | nil => simp at hl
    | cons b bs =>
      have := ih bs (by simpa using hl)
      simp only [sc] at this
      simp [sc, hf, this]

theorem sc_append (c : R) (a b : List R) : sc c (a ++ b) = sc c a ++ sc c b := by simp [sc]

theorem ilayerR_layerR (z w : Nat → R) (len blk : Nat) : ∀ (m M : Nat) (xs : List R),
    xs.length = 2 * len * blk → (∀ j, j < blk → w (M - j) * z (m + j) = 1) →
    ilayerR w len blk M (layerR z len blk m xs) = sc 2 xs := by
  induction blk with
  | zero =>
    intro m M xs h _
    have : xs = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst this; rfl
  | succ blk ih =>
    intro m M xs h hw
    obtain ⟨lo, hi, rest, rfl, h1, h2, h3⟩ := split3 len blk xs h
    have h0 : w M * z m = 1 := by simpa using hw 0 (by omega)
    have hw' : ∀ j, j < blk → w (M - 1 - j) * z (m + 1 + j) = 1 := by
      intro j hj
      have := hw (j + 1) (by omega)
      rwa [show M - (j + 1) = M - 1 - j by omega, show m + (j + 1) = m + 1 + j by omega] at this
    rw [layerR_app _ _ _ _ _ _ _ h1 h2,
      ilayerR_app _ _ _ _ _ _ _ (by simp [h1, h2]) (by simp [h1, h2]), ih _ _ _ h3 hw',
      zip_zip_fst _ _ _ 2 (by intros; grind) _ _ (by omega),
      zip_zip_snd _ _ _ 2 (by intros; grind) _ _ (by omega), sc_append, sc_append]

theorem layerR_ilayerR (z w : Nat → R) (len blk : Nat) : ∀ (m M : Nat) (xs : List R),
    xs.length = 2 * len * blk → (∀ j, j < blk → w (M - j) * z (m + j) = 1) →
    layerR z len blk m (ilayerR w len blk M xs) = sc 2 xs := by
  induction blk with
  | zero =>
    intro m M xs h _
    have : xs = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst this; rfl
  | succ blk ih =>
    intro m M xs h hw
    obtain ⟨lo, hi, rest, rfl, h1, h2, h3⟩ := split3 len blk xs h
    have h0 : w M * z m = 1 := by simpa using hw 0 (by omega)
    have hw' : ∀ j, j < blk → w (M - 1 - j) * z (m + 1 + j) = 1 := by
      intro j hj
      have := hw (j + 1) (by omega)
      rwa [show M - (j + 1) = M - 1 - j by omega, show m + (j + 1) = m + 1 + j by omega] at this
    rw [ilayerR_app _ _ _ _ _ _ _ h1 h2,
      layerR_app _ _ _ _ _ _ _ (by simp [h1, h2]) (by simp [h1, h2]), ih _ _ _ h3 hw',
      zip_zip_fst _ _ _ 2 (by intros; grind) _ _ (by omega),
      zip_zip_snd _ _ _ 2 (by intros; grind) _ _ (by omega), sc_append, sc_append]

/-! ### Twisted shifts -/

/-- Blockwise: each length-`len` block of `ys` is the shift of the block of `xs` by one place,
with the wrapped-around entry multiplied by `r m` (`m` the running block index). -/
def SR (r : Nat → R) (len : Nat) : Nat → Nat → List R → List R → Prop
  | 0, _, xs, ys => xs = [] ∧ ys = []
  | blk + 1, m, xs, ys => ∃ l a xs' ys', l.length + 1 = len ∧ xs = l ++ [a] ++ xs' ∧
      ys = (r m * a :: l) ++ ys' ∧ SR r len blk (m + 1) xs' ys'

theorem SR_step (z r : Nat → R) (len : Nat) (hlen : 0 < len)
    (he : ∀ k, r (2 * k) = z k) (ho : ∀ k, r (2 * k + 1) = - z k) (blk : Nat) :
    ∀ (m : Nat) (xs ys : List R), (∀ j, j < blk → z (m + j) * z (m + j) = r (m + j)) →
    SR r (2 * len) blk m xs ys →
    SR r len (2 * blk) (2 * m) (layerR z len blk m xs) (layerR z len blk m ys) := by
  induction blk with
  | zero => intro m xs ys _ _; exact ⟨rfl, rfl⟩
  | succ blk ih =>
    intro m xs ys hz h
    obtain ⟨l, a, xs', ys', hl, rfl, rfl, hs⟩ := h
    have h0 : z m * z m = r m := by simpa using hz 0 (by omega)
    have hs' := ih (m + 1) xs' ys' (by
      intro j hj
      have := hz (j + 1) (by omega)
      rwa [show m + (j + 1) = m + 1 + j by omega] at this) hs
    obtain ⟨lo, b, hi, rfl, h1, h2⟩ : ∃ lo b hi, l = lo ++ (b :: hi) ∧ lo.length + 1 = len ∧
        hi.length + 1 = len := by
      have hd : (l.drop (len - 1)).length = len := by simp; omega
      cases hc : l.drop (len - 1) with
      | nil => rw [hc] at hd; simp at hd; omega
      | cons b hi =>
        rw [hc] at hd
        refine ⟨l.take (len - 1), b, hi, ?_, ?_, ?_⟩
        · rw [← hc, List.take_append_drop]
        · simp; omega
        · simpa using hd
    have e1 : lo ++ b :: hi ++ [a] ++ xs' = (lo ++ [b]) ++ (hi ++ [a]) ++ xs' := by simp
    have e2 : (r m * a :: (lo ++ b :: hi)) ++ ys' = (r m * a :: lo) ++ (b :: hi) ++ ys' := by simp
    rw [e1, e2, layerR_app _ _ _ _ _ _ _ (by simpa using h1) (by simpa using h2),
      layerR_app _ _ _ _ _ _ _ (by simpa using h1) (by simpa using h2)]
    have hlh : lo.length = hi.length := by omega
    refine ⟨List.zipWith (fun u v => u + z m * v) lo hi, b + z m * a,
      List.zipWith (fun u v => u - z m * v) (lo ++ [b]) (hi ++ [a]) ++
        layerR z len blk (m + 1) xs',
      List.zipWith (fun u v => u - z m * v) (r m * a :: lo) (b :: hi) ++
        layerR z len blk (m + 1) ys', by simp; omega, ?_, ?_,
      List.zipWith (fun u v => u - z m * v) lo hi, b - z m * a, _, _, by simp; omega, ?_, ?_, hs'⟩
    · rw [List.zipWith_append hlh, List.append_assoc]; rfl
    · rw [List.zipWith_cons_cons, List.append_assoc]
      congr 2
      rw [he]; grind
    · rw [List.zipWith_append hlh]; rfl
    · rw [List.zipWith_cons_cons]
      congr 2
      rw [ho]; grind

theorem SR_final (r : Nat → R) (blk : Nat) : ∀ (m : Nat) (xs ys : List R), SR r 1 blk m xs ys →
    ys = List.zipWith (· * ·) ((List.range' m blk).map r) xs := by
  induction blk with
  | zero => rintro m xs ys ⟨rfl, rfl⟩; rfl
  | succ blk ih =>
    rintro m xs ys ⟨l, a, xs', ys', hl, rfl, rfl, hs⟩
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    rw [ih _ _ _ hs]
    simp [List.range'_succ]

/-! ### The full transforms -/

/-- Forward transform over `R`. -/
def nttR (z : Nat → R) (xs : List R) : List R :=
  layerR z 1 128 128 (layerR z 2 64 64 (layerR z 4 32 32 (layerR z 8 16 16
    (layerR z 16 8 8 (layerR z 32 4 4 (layerR z 64 2 2 (layerR z 128 1 1 xs)))))))

/-- Unscaled inverse transform over `R`. -/
def inttR (w : Nat → R) (xs : List R) : List R :=
  ilayerR w 128 1 1 (ilayerR w 64 2 3 (ilayerR w 32 4 7 (ilayerR w 16 8 15
    (ilayerR w 8 16 31 (ilayerR w 4 32 63 (ilayerR w 2 64 127 (ilayerR w 1 128 255 xs)))))))

theorem nttR_length (z : Nat → R) (xs : List R) (h : xs.length = 256) :
    (nttR z xs).length = 256 := by
  have h0 := h
  have h1 := layerR_length z 128 1 1 xs h0
  have h2 := layerR_length z 64 2 2 _ h1
  have h3 := layerR_length z 32 4 4 _ h2
  have h4 := layerR_length z 16 8 8 _ h3
  have h5 := layerR_length z 8 16 16 _ h4
  have h6 := layerR_length z 4 32 32 _ h5
  have h7 := layerR_length z 2 64 64 _ h6
  have h8 := layerR_length z 1 128 128 _ h7
  exact h8

theorem inttR_length (w : Nat → R) (xs : List R) (h : xs.length = 256) :
    (inttR w xs).length = 256 := by
  have h0 := h
  have h1 := ilayerR_length w 1 128 255 xs h0
  have h2 := ilayerR_length w 2 64 127 _ h1
  have h3 := ilayerR_length w 4 32 63 _ h2
  have h4 := ilayerR_length w 8 16 31 _ h3
  have h5 := ilayerR_length w 16 8 15 _ h4
  have h6 := ilayerR_length w 32 4 7 _ h5
  have h7 := ilayerR_length w 64 2 3 _ h6
  have h8 := ilayerR_length w 128 1 1 _ h7
  exact h8

theorem nttR_lc (z : Nat → R) (α β : R) (as bs : List R) (ha : as.length = 256)
    (hb : bs.length = 256) : nttR z (lc α β as bs) = lc α β (nttR z as) (nttR z bs) := by
  have a1 := layerR_length z 128 1 1 as ha
  have a2 := layerR_length z 64 2 2 _ a1
  have a3 := layerR_length z 32 4 4 _ a2
  have a4 := layerR_length z 16 8 8 _ a3
  have a5 := layerR_length z 8 16 16 _ a4
  have a6 := layerR_length z 4 32 32 _ a5
  have a7 := layerR_length z 2 64 64 _ a6
  have b1 := layerR_length z 128 1 1 bs hb
  have b2 := layerR_length z 64 2 2 _ b1
  have b3 := layerR_length z 32 4 4 _ b2
  have b4 := layerR_length z 16 8 8 _ b3
  have b5 := layerR_length z 8 16 16 _ b4
  have b6 := layerR_length z 4 32 32 _ b5
  have b7 := layerR_length z 2 64 64 _ b6
  unfold nttR
  rw [layerR_lc z _ _ 128 1 1 _ _ ha hb,
    layerR_lc z _ _ 64 2 2 _ _ a1 b1,
    layerR_lc z _ _ 32 4 4 _ _ a2 b2,
    layerR_lc z _ _ 16 8 8 _ _ a3 b3,
    layerR_lc z _ _ 8 16 16 _ _ a4 b4,
    layerR_lc z _ _ 4 32 32 _ _ a5 b5,
    layerR_lc z _ _ 2 64 64 _ _ a6 b6,
    layerR_lc z _ _ 1 128 128 _ _ a7 b7]

theorem inttR_lc (w : Nat → R) (α β : R) (as bs : List R) (ha : as.length = 256)
    (hb : bs.length = 256) : inttR w (lc α β as bs) = lc α β (inttR w as) (inttR w bs) := by
  have a1 := ilayerR_length w 1 128 255 as ha
  have a2 := ilayerR_length w 2 64 127 _ a1
  have a3 := ilayerR_length w 4 32 63 _ a2
  have a4 := ilayerR_length w 8 16 31 _ a3
  have a5 := ilayerR_length w 16 8 15 _ a4
  have a6 := ilayerR_length w 32 4 7 _ a5
  have a7 := ilayerR_length w 64 2 3 _ a6
  have b1 := ilayerR_length w 1 128 255 bs hb
  have b2 := ilayerR_length w 2 64 127 _ b1
  have b3 := ilayerR_length w 4 32 63 _ b2
  have b4 := ilayerR_length w 8 16 31 _ b3
  have b5 := ilayerR_length w 16 8 15 _ b4
  have b6 := ilayerR_length w 32 4 7 _ b5
  have b7 := ilayerR_length w 64 2 3 _ b6
  unfold inttR
  rw [ilayerR_lc w _ _ 1 128 255 _ _ ha hb,
    ilayerR_lc w _ _ 2 64 127 _ _ a1 b1,
    ilayerR_lc w _ _ 4 32 63 _ _ a2 b2,
    ilayerR_lc w _ _ 8 16 31 _ _ a3 b3,
    ilayerR_lc w _ _ 16 8 15 _ _ a4 b4,
    ilayerR_lc w _ _ 32 4 7 _ _ a5 b5,
    ilayerR_lc w _ _ 64 2 3 _ _ a6 b6,
    ilayerR_lc w _ _ 128 1 1 _ _ a7 b7]

theorem nttR_sc (z : Nat → R) (c : R) (xs : List R) (h : xs.length = 256) :
    nttR z (sc c xs) = sc c (nttR z xs) := by
  rw [sc_eq_lc, sc_eq_lc, nttR_lc _ _ _ _ _ h h]

/-- Twiddle inverse relation for the layer with `B` blocks. -/
def InvTw (z w : Nat → R) (B : Nat) : Prop := ∀ j, j < B → w (2 * B - 1 - j) * z (B + j) = 1

/-- Scaling accumulated by eight butterfly round trips. -/
def two8 : R := 2 * 2 * 2 * 2 * 2 * 2 * 2 * 2

theorem inttR_nttR (z w : Nat → R)
    (h : ∀ B, B ∈ [1, 2, 4, 8, 16, 32, 64, 128] → InvTw z w B)
    (xs : List R) (hx : xs.length = 256) : inttR w (nttR z xs) = sc two8 xs := by
  have a1 := layerR_length z 128 1 1 xs hx
  have a2 := layerR_length z 64 2 2 _ a1
  have a3 := layerR_length z 32 4 4 _ a2
  have a4 := layerR_length z 16 8 8 _ a3
  have a5 := layerR_length z 8 16 16 _ a4
  have a6 := layerR_length z 4 32 32 _ a5
  have a7 := layerR_length z 2 64 64 _ a6
  unfold inttR nttR two8
  rw [ilayerR_layerR z w 1 128 128 255 _ a7 (h 128 (by simp)),
    ilayerR_sc _ _ _ _ _ _ a7, ilayerR_layerR z w 2 64 64 127 _ a6 (h 64 (by simp)), sc_sc,
    ilayerR_sc _ _ _ _ _ _ a6, ilayerR_layerR z w 4 32 32 63 _ a5 (h 32 (by simp)), sc_sc,
    ilayerR_sc _ _ _ _ _ _ a5, ilayerR_layerR z w 8 16 16 31 _ a4 (h 16 (by simp)), sc_sc,
    ilayerR_sc _ _ _ _ _ _ a4, ilayerR_layerR z w 16 8 8 15 _ a3 (h 8 (by simp)), sc_sc,
    ilayerR_sc _ _ _ _ _ _ a3, ilayerR_layerR z w 32 4 4 7 _ a2 (h 4 (by simp)), sc_sc,
    ilayerR_sc _ _ _ _ _ _ a2, ilayerR_layerR z w 64 2 2 3 _ a1 (h 2 (by simp)), sc_sc,
    ilayerR_sc _ _ _ _ _ _ a1, ilayerR_layerR z w 128 1 1 1 _ hx (h 1 (by simp)), sc_sc]

theorem nttR_inttR (z w : Nat → R)
    (h : ∀ B, B ∈ [1, 2, 4, 8, 16, 32, 64, 128] → InvTw z w B)
    (xs : List R) (hx : xs.length = 256) : nttR z (inttR w xs) = sc two8 xs := by
  have a1 := ilayerR_length w 1 128 255 xs hx
  have a2 := ilayerR_length w 2 64 127 _ a1
  have a3 := ilayerR_length w 4 32 63 _ a2
  have a4 := ilayerR_length w 8 16 31 _ a3
  have a5 := ilayerR_length w 16 8 15 _ a4
  have a6 := ilayerR_length w 32 4 7 _ a5
  have a7 := ilayerR_length w 64 2 3 _ a6
  unfold inttR nttR two8
  rw [layerR_ilayerR z w 128 1 1 1 _ a7 (h 1 (by simp)),
    layerR_sc _ _ _ _ _ _ a7, layerR_ilayerR z w 64 2 2 3 _ a6 (h 2 (by simp)), sc_sc,
    layerR_sc _ _ _ _ _ _ a6, layerR_ilayerR z w 32 4 4 7 _ a5 (h 4 (by simp)), sc_sc,
    layerR_sc _ _ _ _ _ _ a5, layerR_ilayerR z w 16 8 8 15 _ a4 (h 8 (by simp)), sc_sc,
    layerR_sc _ _ _ _ _ _ a4, layerR_ilayerR z w 8 16 16 31 _ a3 (h 16 (by simp)), sc_sc,
    layerR_sc _ _ _ _ _ _ a3, layerR_ilayerR z w 4 32 32 63 _ a2 (h 32 (by simp)), sc_sc,
    layerR_sc _ _ _ _ _ _ a2, layerR_ilayerR z w 2 64 64 127 _ a1 (h 64 (by simp)), sc_sc,
    layerR_sc _ _ _ _ _ _ a1, layerR_ilayerR z w 1 128 128 255 _ hx (h 128 (by simp)), sc_sc]

/-- Square of the twiddle at tree node `k`: `z` of the parent, negated for right children. -/
def par (z : Nat → R) (k : Nat) : R := if k % 2 = 0 then z (k / 2) else - z (k / 2)

/-- Pointwise product. -/
def mul (xs ys : List R) : List R := List.zipWith (· * ·) xs ys

theorem mul_length (xs ys : List R) (h : xs.length = ys.length) :
    (mul xs ys).length = ys.length := by simp [mul, h]

/-- Evaluation points of the forward transform. -/
def rho (z : Nat → R) : List R := (List.range' 256 256).map (par z)

theorem nttR_shift (z : Nat → R) (hz : ∀ m, m < 256 → 1 ≤ m → z m * z m = par z m)
    (l : List R) (a : R) (hl : l.length = 255) :
    nttR z (par z 1 * a :: l) = mul (rho z) (nttR z (l ++ [a])) := by
  have he : ∀ k, par z (2 * k) = z k := by intro k; simp [par]
  have ho : ∀ k, par z (2 * k + 1) = - z k := by
    intro k
    rw [par, ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]
  have s0 : SR (par z) (2 * 128) 1 1 (l ++ [a]) (par z 1 * a :: l) :=
    ⟨l, a, [], [], by omega, by simp, by simp, rfl, rfl⟩
  have s1 := SR_step z (par z) 128 (by omega) he ho 1 1 _ _
    (fun j hj => hz _ (by omega) (by omega)) s0
  have s2 := SR_step z (par z) 64 (by omega) he ho 2 2 _ _
    (fun j hj => hz _ (by omega) (by omega)) s1
  have s3 := SR_step z (par z) 32 (by omega) he ho 4 4 _ _
    (fun j hj => hz _ (by omega) (by omega)) s2
  have s4 := SR_step z (par z) 16 (by omega) he ho 8 8 _ _
    (fun j hj => hz _ (by omega) (by omega)) s3
  have s5 := SR_step z (par z) 8 (by omega) he ho 16 16 _ _
    (fun j hj => hz _ (by omega) (by omega)) s4
  have s6 := SR_step z (par z) 4 (by omega) he ho 32 32 _ _
    (fun j hj => hz _ (by omega) (by omega)) s5
  have s7 := SR_step z (par z) 2 (by omega) he ho 64 64 _ _
    (fun j hj => hz _ (by omega) (by omega)) s6
  have s8 := SR_step z (par z) 1 (by omega) he ho 128 128 _ _
    (fun j hj => hz _ (by omega) (by omega)) s7
  exact SR_final (par z) 256 256 _ _ s8

theorem mul_assoc' : ∀ (a b c : List R), mul a (mul b c) = mul (mul a b) c := by
  intro a
  induction a with
  | nil => intro b c; simp [mul]
  | cons x a ih =>
    intro b c
    cases b with
    | nil => simp [mul]
    | cons y b =>
      cases c with
      | nil => simp [mul]
      | cons u c =>
        have := ih b c
        simp only [mul] at this
        simp only [mul, List.zipWith_cons_cons, this]
        congr 1
        grind

theorem mul_lc (α β : R) : ∀ (a b c : List R),
    mul (lc α β a b) c = lc α β (mul a c) (mul b c) := by
  intro a
  induction a with
  | nil => intro b c; simp [mul, lc]
  | cons x a ih =>
    intro b c
    cases b with
    | nil => simp [mul, lc]
    | cons y b =>
      cases c with
      | nil => simp [mul, lc]
      | cons u c =>
        have := ih b c
        simp only [mul, lc] at this
        simp only [mul, lc, List.zipWith_cons_cons, this]
        congr 1
        grind

theorem mul_replicate (c : R) : ∀ (n : Nat) (xs : List R), xs.length = n →
    mul (List.replicate n c) xs = sc c xs := by
  intro n
  induction n with
  | zero => intro xs h; rw [List.length_eq_zero_iff.mp h]; rfl
  | succ n ih =>
    intro xs h
    cases xs with
    | nil => simp at h
    | cons x xs =>
      have := ih xs (by simpa using h)
      simp only [mul, sc] at this
      simp [mul, sc, List.replicate_succ, this]

theorem sc_zero (xs : List R) : sc 0 xs = List.replicate xs.length 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sc] at ih
    simp only [sc, List.map_cons, List.length_cons, List.replicate_succ, ih]
    congr 1
    grind

theorem nttR_zero (z : Nat → R) :
    nttR z (List.replicate 256 0) = List.replicate 256 0 := by
  have h := sc_zero (List.replicate 256 (0 : R))
  rw [List.length_replicate] at h
  have h2 := sc_zero (nttR z (List.replicate 256 0))
  rw [nttR_length _ _ List.length_replicate] at h2
  have h3 := nttR_sc z 0 (List.replicate 256 0) List.length_replicate
  rw [h, h2] at h3
  exact h3

theorem zero_sub_eq (c : R) : 0 - c = -1 * c := by grind

theorem lin_zero (c : R) : 1 * 0 + c * 0 = 0 := by grind

theorem lc_map {α : Type} (a b : R) (f g : α → R) (l : List α) :
    lc a b (l.map f) (l.map g) = l.map fun i => a * f i + b * g i := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [lc] at ih; simp [lc, ih]

theorem mul_map {α : Type} (f g : α → R) (l : List α) :
    mul (l.map f) (l.map g) = l.map fun i => f i * g i := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [mul] at ih; simp [mul, ih]

end Ring

/-! ## Transport to residues -/

instance : NeZero q := ⟨by decide⟩

/-- Reduction map to the ring `Fin q`. -/
def phi (a : Nat) : Fin q := Fin.ofNat q a

theorem phi_mod (a : Nat) : phi (a % q) = phi a := Fin.ext (Nat.mod_mod a q)

theorem phi_add (a b : Nat) : phi (a + b) = phi a + phi b := Fin.ext (Nat.add_mod a b q)

theorem phi_mul (a b : Nat) : phi (a * b) = phi a * phi b := Fin.ext (Nat.mul_mod a b q)

theorem phi_q : phi q = 0 := by decide +kernel
theorem phi_zero : phi 0 = 0 := by decide +kernel
theorem phi_one : phi 1 = 1 := by decide +kernel

theorem phi_sub (u t : Nat) (h : t ≤ u + q) : phi (u + q - t) = phi u - phi t := by
  have h1 : phi (u + q - t) + phi t = phi u + phi q := by
    rw [← phi_add, ← phi_add, Nat.sub_add_cancel h]
  rw [phi_q] at h1
  grind

theorem phi_inj {a b : Nat} (ha : a < q) (hb : b < q) (h : phi a = phi b) : a = b := by
  have := congrArg Fin.val h
  simp only [phi, Fin.val_ofNat] at this
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem q_pos : 0 < q := by decide

/-- Forward twiddles as residues. -/
def Z (k : Nat) : Fin q := phi zetas[k]!

/-- Inverse twiddles as residues. -/
def W (k : Nat) : Fin q := phi ((q - zetas[k]!) % q)

/-- Every entry is reduced. -/
def AllLt (l : List Nat) : Prop := ∀ x, x ∈ l → x < q

theorem AllLt_append {a b : List Nat} (ha : AllLt a) (hb : AllLt b) : AllLt (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ha x h
  · exact hb x h

theorem AllLt_cons {a : Nat} {b : List Nat} (ha : a < q) (hb : AllLt b) : AllLt (a :: b) := by
  intro x hx
  rcases List.mem_cons.mp hx with h | h
  · exact h ▸ ha
  · exact hb x h

theorem AllLt_nil : AllLt [] := by intro x hx; cases hx

theorem bf_map (z : Nat) : ∀ (us vs : List Nat),
    (nttButterflyPair z us vs).1.map phi =
      List.zipWith (fun u v => u + phi z * v) (us.map phi) (vs.map phi) ∧
    (nttButterflyPair z us vs).2.map phi =
      List.zipWith (fun u v => u - phi z * v) (us.map phi) (vs.map phi) ∧
    AllLt (nttButterflyPair z us vs).1 ∧ AllLt (nttButterflyPair z us vs).2 := by
  intro us
  induction us with
  | nil => intro vs; exact ⟨rfl, rfl, AllLt_nil, AllLt_nil⟩
  | cons u us ih =>
    intro vs
    cases vs with
    | nil => exact ⟨rfl, rfl, AllLt_nil, AllLt_nil⟩
    | cons v vs =>
      obtain ⟨h1, h2, h3, h4⟩ := ih vs
      have hlt : z * v % q < q := Nat.mod_lt _ q_pos
      refine ⟨?_, ?_, AllLt_cons (Nat.mod_lt _ q_pos) h3, AllLt_cons (Nat.mod_lt _ q_pos) h4⟩
      · simp only [nttButterflyPair, List.map_cons, List.zipWith_cons_cons, h1]
        rw [phi_mod, phi_add, phi_mod, phi_mul]
      · simp only [nttButterflyPair, List.map_cons, List.zipWith_cons_cons, h2]
        rw [phi_mod, phi_sub _ _ (by omega), phi_mod, phi_mul]

theorem ibf_map (z : Nat) : ∀ (us vs : List Nat), AllLt vs →
    (invNttButterflyPair z us vs).1.map phi =
      List.zipWith (fun u v => u + v) (us.map phi) (vs.map phi) ∧
    (invNttButterflyPair z us vs).2.map phi =
      List.zipWith (fun u v => phi z * (u - v)) (us.map phi) (vs.map phi) := by
  intro us
  induction us with
  | nil => intro vs _; exact ⟨rfl, rfl⟩
  | cons u us ih =>
    intro vs hvs
    cases vs with
    | nil => exact ⟨rfl, rfl⟩
    | cons v vs =>
      obtain ⟨h1, h2⟩ := ih vs (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
      have hlt : v < q := hvs v List.mem_cons_self
      refine ⟨?_, ?_⟩
      · simp only [invNttButterflyPair, List.map_cons, List.zipWith_cons_cons, h1]
        rw [phi_mod, phi_add]
      · simp only [invNttButterflyPair, List.map_cons, List.zipWith_cons_cons, h2]
        rw [phi_mod, phi_mul, phi_mod, phi_sub _ _ (by omega)]

theorem ibf_lt (z : Nat) : ∀ (us vs : List Nat),
    AllLt (invNttButterflyPair z us vs).1 ∧ AllLt (invNttButterflyPair z us vs).2 := by
  intro us
  induction us with
  | nil => intro vs; exact ⟨AllLt_nil, AllLt_nil⟩
  | cons u us ih =>
    intro vs
    cases vs with
    | nil => exact ⟨AllLt_nil, AllLt_nil⟩
    | cons v vs =>
      exact ⟨AllLt_cons (Nat.mod_lt _ q_pos) (ih vs).1, AllLt_cons (Nat.mod_lt _ q_pos) (ih vs).2⟩

theorem layer_unfold (len blk m : Nat) (xs : List Nat) :
    nttLayerBlocks len (blk + 1) m xs =
      let p := nttButterflyPair zetas[m + 1]! (xs.take len) ((xs.drop len).take len)
      let t := nttLayerBlocks len blk (m + 1) ((xs.drop len).drop len)
      (p.1 ++ p.2 ++ t.1, t.2) := by
  simp only [nttLayerBlocks, List.splitAt_eq]

theorem ilayer_unfold (len blk m : Nat) (xs : List Nat) :
    invNttLayerBlocks len (blk + 1) m xs =
      let p := invNttButterflyPair ((q - zetas[m - 1]!) % q) (xs.take len) ((xs.drop len).take len)
      let t := invNttLayerBlocks len blk (m - 1) ((xs.drop len).drop len)
      (p.1 ++ p.2 ++ t.1, t.2) := by
  simp only [invNttLayerBlocks, List.splitAt_eq]

theorem layer_snd (len blk : Nat) : ∀ (m : Nat) (xs : List Nat),
    (nttLayerBlocks len blk m xs).2 = m + blk := by
  induction blk with
  | zero => intro m xs; rfl
  | succ blk ih => intro m xs; rw [layer_unfold]; simp only [ih]; omega

theorem ilayer_snd (len blk : Nat) : ∀ (m : Nat) (xs : List Nat),
    (invNttLayerBlocks len blk m xs).2 = m - blk := by
  induction blk with
  | zero => intro m xs; rfl
  | succ blk ih => intro m xs; rw [ilayer_unfold]; simp only [ih]; omega

theorem layer_lt (len blk : Nat) : ∀ (m : Nat) (xs : List Nat),
    AllLt (nttLayerBlocks len blk m xs).1 := by
  induction blk with
  | zero => intro m xs; exact AllLt_nil
  | succ blk ih =>
    intro m xs
    rw [layer_unfold]
    obtain ⟨_, _, h3, h4⟩ := bf_map zetas[m + 1]! (xs.take len) ((xs.drop len).take len)
    exact AllLt_append (AllLt_append h3 h4) (ih _ _)

theorem ilayer_lt (len blk : Nat) : ∀ (m : Nat) (xs : List Nat),
    AllLt (invNttLayerBlocks len blk m xs).1 := by
  induction blk with
  | zero => intro m xs; exact AllLt_nil
  | succ blk ih =>
    intro m xs
    rw [ilayer_unfold]
    exact AllLt_append (AllLt_append (ibf_lt _ _ _).1 (ibf_lt _ _ _).2) (ih _ _)

theorem layer_map (len blk : Nat) : ∀ (m : Nat) (xs : List Nat),
    (nttLayerBlocks len blk m xs).1.map phi = layerR Z len blk (m + 1) (xs.map phi) := by
  induction blk with
  | zero => intro m xs; rfl
  | succ blk ih =>
    intro m xs
    rw [layer_unfold]
    obtain ⟨h1, h2, _, _⟩ := bf_map zetas[m + 1]! (xs.take len) ((xs.drop len).take len)
    simp only [List.map_append, h1, h2, ih, layerR, Z, List.map_take, List.map_drop]

theorem ilayer_map (len blk : Nat) : ∀ (m : Nat) (xs : List Nat), AllLt xs →
    (invNttLayerBlocks len blk m xs).1.map phi = ilayerR W len blk (m - 1) (xs.map phi) := by
  induction blk with
  | zero => intro m xs _; rfl
  | succ blk ih =>
    intro m xs hx
    rw [ilayer_unfold]
    obtain ⟨h1, h2⟩ := ibf_map ((q - zetas[m - 1]!) % q) (xs.take len) ((xs.drop len).take len)
      (fun x h => hx x (List.mem_of_mem_drop (List.mem_of_mem_take h)))
    have h3 := ih (m - 1) ((xs.drop len).drop len)
      (fun x h => hx x (List.mem_of_mem_drop (List.mem_of_mem_drop h)))
    simp only [List.map_append, h1, h2, h3, ilayerR, W, List.map_take, List.map_drop]

/-- The reduced, zero-padded coefficient list both transforms start from. -/
def pad (f : Poly) : List Nat := (List.range 256).map fun i => f[i]! % q

theorem pad_eq (f : Poly) :
    (f.toList.take n).map (· % q) ++
      List.replicate (n - ((f.toList.take n).map (· % q)).length) 0 = pad f := by
  apply List.ext_getElem
  · simp [pad, n]; omega
  · intro i h1 h2
    have hi : i < 256 := by simpa [pad] using h2
    simp only [pad, List.getElem_map, List.getElem_range]
    by_cases hf : i < f.size
    · rw [List.getElem_append_left (by simp [n]; omega)]
      simp [getElem!_pos f i hf]
    · rw [List.getElem_append_right (by simp [n]; omega), getElem!_neg f i hf]
      simp

theorem pad_length (f : Poly) : (pad f).length = 256 := by simp [pad]

theorem pad_lt (f : Poly) : AllLt (pad f) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.mod_lt _ q_pos

/-- Residues of the first 256 coefficients. -/
def P (f : Poly) : List (Fin q) := (List.range 256).map fun i => phi f[i]!

theorem pad_map (f : Poly) : (pad f).map phi = P f := by
  simp only [pad, P, List.map_map]
  apply List.map_congr_left
  intro i _
  exact phi_mod _

theorem P_length (f : Poly) : (P f).length = 256 := by simp [P]

theorem ntt_eq (f : Poly) : ntt f =
    Array.mk (([128, 64, 32, 16, 8, 4, 2, 1] : List Nat).foldl nttLayer (pad f, 0)).1 := by
  rw [← pad_eq]; rfl

theorem invNtt_eq (f : Poly) : invNtt f =
    Array.mk ((([1, 2, 4, 8, 16, 32, 64, 128] : List Nat).foldl invNttLayer (pad f, 256)).1.map
      fun x => (x * nInv) % q) := by
  rw [← pad_eq]; rfl

theorem ntt_map (f : Poly) : (ntt f).toList.map phi = nttR Z (P f) := by
  rw [ntt_eq, ← pad_map]
  simp only [List.foldl_cons, List.foldl_nil, nttLayer, layer_map, layer_snd, n, nttR,
    Nat.reduceMul, Nat.reduceDiv, Nat.reduceAdd, Nat.zero_add]

theorem invNtt_map (f : Poly) : (invNtt f).toList.map phi = sc (phi nInv) (inttR W (P f)) := by
  rw [invNtt_eq, ← pad_map]
  have key : (([1, 2, 4, 8, 16, 32, 64, 128] : List Nat).foldl invNttLayer (pad f, 256)).1.map phi
      = inttR W ((pad f).map phi) := by
    simp only [List.foldl_cons, List.foldl_nil, invNttLayer, ilayer_snd, n, inttR,
      Nat.reduceMul, Nat.reduceDiv, Nat.reduceSub]
    repeat rw [ilayer_map _ _ _ _ (ilayer_lt _ _ _ _)]
    rw [ilayer_map _ _ _ _ (pad_lt f)]
  rw [← key]
  simp only [sc, List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp, phi_mod, phi_mul]
  exact Lean.Grind.CommSemiring.mul_comm _ _

/-! ### Canonical arrays -/

/-- Size 256 with every coefficient reduced. -/
def Can (a : Poly) : Prop := a.size = 256 ∧ ∀ i, i < 256 → a[i]! < q

theorem can_of_list (l : List Nat) (h : l.length = 256) (hl : AllLt l) : Can (Array.mk l) := by
  refine ⟨h, fun i hi => ?_⟩
  have hs : i < (Array.mk l).size := by simpa [h] using hi
  rw [getElem!_pos _ i hs]
  exact hl _ (List.getElem_mem _)

theorem can_of_toList (a : Poly) (h : a.toList.length = 256) (hl : AllLt a.toList) : Can a :=
  can_of_list a.toList h hl

theorem can_P (a : Poly) (h : Can a) : P a = a.toList.map phi := by
  apply List.ext_getElem
  · simp [P, h.1]
  · intro i h1 h2
    have hi : i < a.size := by simpa using h2
    simp [P, getElem!_pos a i hi]

theorem can_ext {a b : Poly} (ha : Can a) (hb : Can b) (h : P a = P b) : a = b := by
  apply Array.ext
  · rw [ha.1, hb.1]
  · intro i h1 h2
    have hi : i < 256 := ha.1 ▸ h1
    have e : (P a)[i]'(by rw [P_length]; exact hi) = (P b)[i]'(by rw [P_length]; exact hi) := by
      simp only [h]
    simp only [P, List.getElem_map, List.getElem_range] at e
    have := phi_inj (ha.2 i hi) (hb.2 i hi) e
    rwa [getElem!_pos a i h1, getElem!_pos b i h2] at this

theorem AllLt_scale (l : List Nat) : AllLt (l.map fun x => (x * nInv) % q) := by
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact Nat.mod_lt _ q_pos

theorem ntt_can (f : Poly) : Can (ntt f) := by
  have hl : (ntt f).toList.length = 256 := by
    have := congrArg List.length (ntt_map f)
    rwa [List.length_map, nttR_length _ _ (P_length f)] at this
  refine can_of_toList (ntt f) hl ?_
  rw [ntt_eq]
  simp only [List.foldl_cons, List.foldl_nil, nttLayer]
  exact layer_lt _ _ _ _

theorem invNtt_can (f : Poly) : Can (invNtt f) := by
  have hl : (invNtt f).toList.length = 256 := by
    have := congrArg List.length (invNtt_map f)
    rwa [List.length_map, sc_length, inttR_length _ _ (P_length f)] at this
  refine can_of_toList (invNtt f) hl ?_
  rw [invNtt_eq]
  generalize (List.foldl invNttLayer (pad f, 256) [1, 2, 4, 8, 16, 32, 64, 128]).1 = l
  exact AllLt_scale l

theorem P_ntt (f : Poly) : P (ntt f) = nttR Z (P f) := by
  rw [can_P _ (ntt_can f), ntt_map]

theorem P_invNtt (f : Poly) : P (invNtt f) = sc (phi nInv) (inttR W (P f)) := by
  rw [can_P _ (invNtt_can f), invNtt_map]

theorem ofFn_get (g : Nat → Nat) (i : Nat) (hi : i < 256) :
    (Array.ofFn (n := 256) fun i => g i.val)[i]! = g i := by
  rw [getElem!_pos _ i (by simpa using hi)]; simp

theorem ofFn_can (g : Nat → Nat) (hg : ∀ i, g i < q) :
    Can (Array.ofFn (n := 256) fun i => g i.val) :=
  ⟨by simp, fun i hi => by rw [ofFn_get g i hi]; exact hg i⟩

theorem ofFn_P (g : Nat → Nat) :
    P (Array.ofFn (n := 256) fun i => g i.val) = (List.range 256).map fun i => phi (g i) := by
  unfold P
  apply List.map_congr_left
  intro i hi
  rw [ofFn_get g i (List.mem_range.mp hi)]

theorem polyAdd_can (f g : Poly) : Can (polyAdd f g) :=
  ofFn_can (fun i => addModQ f[i]! g[i]!) fun _ => Nat.mod_lt _ q_pos

theorem polySub_can (f g : Poly) : Can (polySub f g) :=
  ofFn_can (fun i => subModQ f[i]! g[i]!) fun _ => Nat.mod_lt _ q_pos

theorem multiplyNTTs_can (f g : Poly) : Can (multiplyNTTs f g) :=
  ofFn_can (fun i => mulModQ f[i]! g[i]!) fun _ => Nat.mod_lt _ q_pos

theorem canon_can (f : Poly) : Can (canon f) :=
  ofFn_can (fun i => f[i]! % q) fun _ => Nat.mod_lt _ q_pos

theorem foldl_lt (g : Nat → Nat → Nat) (l : List Nat) : ∀ s, s < q →
    l.foldl (fun acc i => g acc i % q) s < q := by
  induction l with
  | nil => intro s h; exact h
  | cons x l ih => intro s _; exact ih _ (Nat.mod_lt _ q_pos)

theorem negacyclicMul_can (a b : Poly) : Can (negacyclicMul a b) :=
  ofFn_can (fun k => (List.range 256).foldl
    (fun acc i => (acc + a[i]! * shiftCoeff b i k) % q) 0) fun _ => foldl_lt _ _ _ q_pos

theorem P_polyAdd (f g : Poly) : P (polyAdd f g) = lc 1 1 (P f) (P g) := by
  rw [show P (polyAdd f g) = _ from ofFn_P fun i => addModQ f[i]! g[i]!]
  unfold P
  rw [lc_map]
  apply List.map_congr_left
  intro i _
  rw [addModQ, phi_mod, phi_add]
  grind

theorem P_polySub (f g : Poly) : P (polySub f g) = lc 1 (-1) (P f) (P g) := by
  rw [show P (polySub f g) = _ from ofFn_P fun i => subModQ f[i]! g[i]!]
  unfold P
  rw [lc_map]
  apply List.map_congr_left
  intro i _
  have : g[i]! % q < q := Nat.mod_lt _ q_pos
  rw [subModQ, phi_mod, phi_sub _ _ (by omega), phi_mod, phi_mod]
  grind

theorem P_multiplyNTTs (f g : Poly) : P (multiplyNTTs f g) = mul (P f) (P g) := by
  rw [show P (multiplyNTTs f g) = _ from ofFn_P fun i => mulModQ f[i]! g[i]!]
  unfold P
  rw [mul_map]
  apply List.map_congr_left
  intro i _
  rw [mulModQ, phi_mod, phi_mul]

theorem P_canon (f : Poly) : P (canon f) = P f := by
  rw [show P (canon f) = _ from ofFn_P fun i => f[i]! % q]
  apply List.map_congr_left
  intro i _
  exact phi_mod _

/-! ## Size, bound, congruence and linearity -/

theorem ntt_size (f : Poly) : (ntt f).size = 256 := (ntt_can f).1
theorem invNtt_size (f : Poly) : (invNtt f).size = 256 := (invNtt_can f).1
theorem ntt_lt (f : Poly) (i : Nat) (hi : i < 256) : (ntt f)[i]! < q := (ntt_can f).2 i hi
theorem invNtt_lt (f : Poly) (i : Nat) (hi : i < 256) : (invNtt f)[i]! < q :=
  (invNtt_can f).2 i hi

theorem polyAdd_size (f g : Poly) : (polyAdd f g).size = 256 := (polyAdd_can f g).1
theorem polyAdd_lt (f g : Poly) (i : Nat) (hi : i < 256) : (polyAdd f g)[i]! < q :=
  (polyAdd_can f g).2 i hi
theorem polySub_size (f g : Poly) : (polySub f g).size = 256 := (polySub_can f g).1
theorem polySub_lt (f g : Poly) (i : Nat) (hi : i < 256) : (polySub f g)[i]! < q :=
  (polySub_can f g).2 i hi
theorem multiplyNTTs_size (f g : Poly) : (multiplyNTTs f g).size = 256 := (multiplyNTTs_can f g).1
theorem multiplyNTTs_lt (f g : Poly) (i : Nat) (hi : i < 256) : (multiplyNTTs f g)[i]! < q :=
  (multiplyNTTs_can f g).2 i hi
theorem negacyclicMul_size (a b : Poly) : (negacyclicMul a b).size = 256 :=
  (negacyclicMul_can a b).1
theorem negacyclicMul_lt (a b : Poly) (i : Nat) (hi : i < 256) : (negacyclicMul a b)[i]! < q :=
  (negacyclicMul_can a b).2 i hi
theorem canon_size (f : Poly) : (canon f).size = 256 := (canon_can f).1
theorem canon_lt (f : Poly) (i : Nat) (hi : i < 256) : (canon f)[i]! < q := (canon_can f).2 i hi

theorem canon_eq_self (f : Poly) (hs : f.size = 256) (hlt : ∀ i, i < 256 → f[i]! < q) :
    canon f = f := can_ext (canon_can f) ⟨hs, hlt⟩ (P_canon f)

theorem pad_congr (f g : Poly) (h : ∀ i, i < 256 → f[i]! % q = g[i]! % q) : pad f = pad g :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem ntt_congr (f g : Poly) (h : ∀ i, i < 256 → f[i]! % q = g[i]! % q) : ntt f = ntt g := by
  rw [ntt_eq, ntt_eq, pad_congr f g h]

theorem invNtt_congr (f g : Poly) (h : ∀ i, i < 256 → f[i]! % q = g[i]! % q) :
    invNtt f = invNtt g := by
  rw [invNtt_eq, invNtt_eq, pad_congr f g h]

theorem ntt_add (f g : Poly) : ntt (polyAdd f g) = polyAdd (ntt f) (ntt g) := by
  apply can_ext (ntt_can _) (polyAdd_can _ _)
  rw [P_ntt, P_polyAdd, P_polyAdd, P_ntt, P_ntt, nttR_lc _ _ _ _ _ (P_length f) (P_length g)]

theorem ntt_sub (f g : Poly) : ntt (polySub f g) = polySub (ntt f) (ntt g) := by
  apply can_ext (ntt_can _) (polySub_can _ _)
  rw [P_ntt, P_polySub, P_polySub, P_ntt, P_ntt, nttR_lc _ _ _ _ _ (P_length f) (P_length g)]

theorem sc_lc (c α β : Fin q) (a b : List (Fin q)) : sc c (lc α β a b) = lc α β (sc c a) (sc c b) := by
  simp only [sc, lc, List.map_zipWith, List.zipWith_map]
  congr 1
  funext x y
  grind

theorem invNtt_add (f g : Poly) : invNtt (polyAdd f g) = polyAdd (invNtt f) (invNtt g) := by
  apply can_ext (invNtt_can _) (polyAdd_can _ _)
  rw [P_invNtt, P_polyAdd, P_polyAdd, P_invNtt, P_invNtt,
    inttR_lc _ _ _ _ _ (P_length f) (P_length g), sc_lc]

theorem invNtt_sub (f g : Poly) : invNtt (polySub f g) = polySub (invNtt f) (invNtt g) := by
  apply can_ext (invNtt_can _) (polySub_can _ _)
  rw [P_invNtt, P_polySub, P_polySub, P_invNtt, P_invNtt,
    inttR_lc _ _ _ _ _ (P_length f) (P_length g), sc_lc]

theorem replicate_eq_map (c : Fin q) :
    List.replicate 256 c = (List.range 256).map fun _ => c := by
  rw [List.map_const', List.length_range]

theorem zeroPoly_size : zeroPoly.size = 256 := Array.size_replicate

theorem zeroPoly_get (i : Nat) (hi : i < 256) : zeroPoly[i]! = 0 := by
  rw [getElem!_pos zeroPoly i (by rw [zeroPoly_size]; exact hi)]
  exact Array.getElem_replicate _

theorem P_zeroPoly : P zeroPoly = List.replicate 256 0 := by
  rw [replicate_eq_map]
  apply List.map_congr_left
  intro i hi
  rw [zeroPoly_get i (List.mem_range.mp hi), phi_zero]

theorem zeroPoly_can : Can zeroPoly :=
  ⟨zeroPoly_size, fun i hi => by rw [zeroPoly_get i hi]; exact q_pos⟩

theorem ntt_zeroPoly : ntt zeroPoly = zeroPoly := by
  apply can_ext (ntt_can _) zeroPoly_can
  rw [P_ntt, P_zeroPoly, nttR_zero]

/-! ## Inversion -/

theorem invTw_table : ∀ B, B ∈ [1, 2, 4, 8, 16, 32, 64, 128] → InvTw Z W B := by
  have h : ∀ B, B ∈ [1, 2, 4, 8, 16, 32, 64, 128] → ∀ j, j < B →
      W (2 * B - 1 - j) * Z (B + j) = 1 := by decide +kernel
  exact h

theorem nInv_two8 : phi nInv * two8 = 1 := by unfold two8; decide +kernel

theorem ntt_invNtt (f : Poly) : ntt (invNtt f) = canon f := by
  apply can_ext (ntt_can _) (canon_can _)
  rw [P_ntt, P_invNtt, P_canon, nttR_sc _ _ _ (inttR_length _ _ (P_length f)),
    nttR_inttR _ _ invTw_table _ (P_length f), sc_sc, sc_one _ nInv_two8]

theorem invNtt_ntt (f : Poly) : invNtt (ntt f) = canon f := by
  apply can_ext (invNtt_can _) (canon_can _)
  rw [P_invNtt, P_ntt, P_canon, inttR_nttR _ _ invTw_table _ (P_length f), sc_sc,
    sc_one _ nInv_two8]

/-! ## Convolution -/

theorem sq_table : ∀ m, m < 256 → 1 ≤ m → Z m * Z m = par Z m := by
  unfold par; decide +kernel

theorem par_one : par Z 1 = -1 := by unfold par; decide +kernel

/-- Residues of `X^i * b`. -/
def S (b : Poly) (i : Nat) : List (Fin q) := (List.range 256).map fun k => phi (shiftCoeff b i k)

theorem S_length (b : Poly) (i : Nat) : (S b i).length = 256 := by simp [S]

theorem S_zero (b : Poly) : S b 0 = P b := by
  apply List.map_congr_left
  intro k _
  simp [shiftCoeff, phi_mod]

theorem S_succ (b : Poly) (i : Nat) (hi : i < 256) :
    nttR Z (S b (i + 1)) = mul (rho Z) (nttR Z (S b i)) := by
  have h1 : S b i = (List.range 255).map (fun k => phi (shiftCoeff b i k)) ++
      [phi (shiftCoeff b i 255)] := by
    unfold S
    rw [show List.range 256 = List.range 255 ++ [255] from List.range_succ, List.map_append]; rfl
  have h2 : S b (i + 1) = par Z 1 * phi (shiftCoeff b i 255) ::
      (List.range 255).map (fun k => phi (shiftCoeff b i k)) := by
    unfold S
    rw [show List.range 256 = 0 :: (List.range 255).map Nat.succ from List.range_succ_eq_map,
      List.map_cons, List.map_map]
    refine congr (congrArg List.cons ?_) ?_
    · have hlt : b[255 - i]! % q < q := Nat.mod_lt _ q_pos
      rw [par_one, shiftCoeff, ite_eq_right (by omega), shiftCoeff, ite_eq_left (by omega),
        show 0 + 256 - (i + 1) = 255 - i by omega, phi_mod]
      have := phi_sub 0 (b[255 - i]! % q) (by omega)
      rw [Nat.zero_add, phi_zero] at this
      rw [this]
      exact zero_sub_eq _
    · apply List.map_congr_left
      intro k _
      simp only [Function.comp, shiftCoeff, Nat.succ_eq_add_one]
      by_cases hk : i ≤ k
      · rw [ite_eq_left (by omega), ite_eq_left hk, show k + 1 - (i + 1) = k - i by omega]
      · rw [ite_eq_right (by omega), ite_eq_right hk, show k + 1 + 256 - (i + 1) = k + 256 - i by omega]
  rw [h1, h2, nttR_shift Z sq_table _ _ (by simp)]

/-- The constant polynomial one. -/
def one : Poly := #[1]

theorem ntt_one : ntt one = Array.replicate 256 1 := by decide +kernel

theorem nttR_one : nttR Z (P one) = List.replicate 256 1 := by
  rw [← ntt_map, ntt_one]
  rw [Array.toList_replicate, List.map_replicate, phi_one]

theorem nttR_S (b : Poly) (i : Nat) : i ≤ 256 →
    nttR Z (S b i) = mul (nttR Z (S one i)) (nttR Z (P b)) := by
  induction i with
  | zero =>
    intro _
    rw [S_zero, S_zero, nttR_one, mul_replicate _ _ _ (nttR_length _ _ (P_length b)),
      sc_one _ rfl]
  | succ i ih =>
    intro hi
    rw [S_succ _ _ (by omega), S_succ _ _ (by omega), ih (by omega), mul_assoc']

/-- Partial sums of `a_i * X^i * b`. -/
def psum (a b : Poly) : Nat → List (Fin q)
  | 0 => List.replicate 256 0
  | i + 1 => lc 1 (phi a[i]!) (psum a b i) (S b i)

theorem psum_length (a b : Poly) (i : Nat) : (psum a b i).length = 256 := by
  cases i with
  | zero => exact List.length_replicate
  | succ i =>
    rw [psum, lc_length _ _ _ _ (by rw [psum_length a b i, S_length]), S_length]

theorem nttR_psum (a b : Poly) (i : Nat) : i ≤ 256 →
    nttR Z (psum a b i) = mul (nttR Z (psum a one i)) (nttR Z (P b)) := by
  induction i with
  | zero =>
    intro _
    have hl := nttR_length Z _ (P_length b)
    simp only [psum]
    rw [nttR_zero, mul_replicate _ _ _ hl, sc_zero, hl]
  | succ i ih =>
    intro hi
    simp only [psum]
    rw [nttR_lc _ _ _ _ _ (psum_length a b i) (S_length b i),
      nttR_lc _ _ _ _ _ (psum_length a one i) (S_length one i), mul_lc, ih (by omega),
      nttR_S b i (by omega)]

theorem psum_eq (a b : Poly) (i : Nat) : psum a b i = (List.range 256).map fun k =>
    phi ((List.range i).foldl (fun acc i => (acc + a[i]! * shiftCoeff b i k) % q) 0) := by
  induction i with
  | zero => simp only [psum, List.range_zero, List.foldl_nil, phi_zero, replicate_eq_map]
  | succ i ih =>
    rw [psum, ih, S, lc_map]
    apply List.map_congr_left
    intro k _
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, phi_mod, phi_add,
      phi_mul]
    grind

theorem P_negacyclicMul (a b : Poly) : P (negacyclicMul a b) = psum a b 256 := by
  rw [psum_eq]
  exact ofFn_P fun k => (List.range 256).foldl
    (fun acc i => (acc + a[i]! * shiftCoeff b i k) % q) 0

theorem one_get (i : Nat) : one[i]! = if i = 0 then 1 else 0 := by
  cases i with
  | zero => rfl
  | succ i => rw [getElem!_neg _ _ (by simp [one])]; rfl

theorem shift_one (i k : Nat) (hi : i < 256) :
    phi (shiftCoeff one i k) = if i = k then 1 else 0 := by
  unfold shiftCoeff
  rw [one_get, one_get]
  by_cases h : i ≤ k
  · rw [ite_eq_left h, phi_mod]
    by_cases h2 : i = k
    · rw [ite_eq_left (by omega), ite_eq_left h2, phi_one]
    · rw [ite_eq_right (by omega), ite_eq_right h2, phi_zero]
  · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega), phi_mod, Nat.zero_mod, Nat.sub_zero, phi_q]

theorem psum_one (a : Poly) (i : Nat) : i ≤ 256 →
    psum a one i = (List.range 256).map fun k => if k < i then phi a[k]! else 0 := by
  induction i with
  | zero => intro _; simp only [psum, replicate_eq_map, Nat.not_lt_zero, ite_false]
  | succ i ih =>
    intro hi
    rw [psum, ih (by omega), S, lc_map]
    apply List.map_congr_left
    intro k _
    rw [shift_one i k (by omega)]
    by_cases h1 : k < i
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left (by omega)]; grind
    · by_cases h2 : i = k
      · subst h2
        rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left (by omega)]; grind
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega)]; exact lin_zero _

theorem psum_one_full (a : Poly) : psum a one 256 = P a := by
  rw [psum_one a 256 (by omega)]
  apply List.map_congr_left
  intro k hk
  rw [ite_eq_left (List.mem_range.mp hk)]

/-- The forward transform turns the negacyclic product into the pointwise product. -/
theorem ntt_negacyclicMul (a b : Poly) :
    ntt (negacyclicMul a b) = multiplyNTTs (ntt a) (ntt b) := by
  apply can_ext (ntt_can _) (multiplyNTTs_can _ _)
  rw [P_ntt, P_multiplyNTTs, P_ntt, P_ntt, P_negacyclicMul, nttR_psum a b 256 (by omega),
    psum_one_full]

theorem invNtt_multiplyNTTs (a b : Poly) :
    invNtt (multiplyNTTs (ntt a) (ntt b)) = negacyclicMul a b := by
  rw [← ntt_negacyclicMul, invNtt_ntt]
  exact canon_eq_self _ (negacyclicMul_size a b) (negacyclicMul_lt a b)

end MlDsaGateB.NttAlgebra
