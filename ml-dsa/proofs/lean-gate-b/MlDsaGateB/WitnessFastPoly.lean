import MlDsaGateB.WitnessFastSample

/-!
# Polynomial arithmetic, NTT, packing and rounding on lists
-/

set_option maxRecDepth 10000
set_option autoImplicit false

namespace MlDsaGateB.WitnessFast

open Spec.Keccak Spec.Fips204

noncomputable section

/-! ### Tabulation and coefficientwise operations -/

theorem getD_nil' {α : Type} (i : Nat) (d : α) : ([] : List α).getD i d = d := by simp

theorem zipT_eq {α β γ : Type} (da : α) (db : β) (op : α → β → γ) (n : Nat) (xs : List α) (ys : List β) :
    zipT da db op n xs ys = (List.range n).map fun i => op (xs.getD i da) (ys.getD i db) := by
  induction n generalizing xs ys with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    cases xs with
    | nil =>
      show op da _ :: zipT da db op n [] (tl ys) = _
      rw [ih]
      cases ys <;> simp [tl_eq, Function.comp_def]
    | cons x xs =>
      cases ys with
      | nil => show op x db :: zipT da db op n xs [] = _; rw [ih]; simp [Function.comp_def]
      | cons y ys => show op x y :: zipT da db op n xs ys = _; rw [ih]; simp [Function.comp_def]

theorem ofFn_range {α : Type} (n : Nat) (g : Nat → α) :
    Array.ofFn (n := n) (fun i => g i.val) = ((List.range n).map g).toArray := by
  apply Array.ext
  · simp
  · intro i h1 h2; simp

theorem get_toArray {α : Type} [Inhabited α] (l : List α) (i : Nat) : l.toArray[i]! = l.getD i default := by
  rw [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]

theorem polyAdd_eq (a b : List Nat) : Spec.Ntt.polyAdd a.toArray b.toArray = (addF a b).toArray := by
  unfold Spec.Ntt.polyAdd
  rw [ofFn_range _ (fun i => Spec.Ntt.addModQ a.toArray[i]! b.toArray[i]!), addF, zipT_eq]
  simp only [get_toArray]; rfl

theorem polySub_eq (a b : List Nat) : Spec.Ntt.polySub a.toArray b.toArray = (subF a b).toArray := by
  unfold Spec.Ntt.polySub
  rw [ofFn_range _ (fun i => Spec.Ntt.subModQ a.toArray[i]! b.toArray[i]!), subF, zipT_eq]
  simp only [get_toArray]; rfl

theorem polyMul_eq (a b : List Nat) : Spec.Ntt.multiplyNTTs a.toArray b.toArray = (mulF a b).toArray := by
  unfold Spec.Ntt.multiplyNTTs
  rw [ofFn_range _ (fun i => Spec.Ntt.mulModQ a.toArray[i]! b.toArray[i]!), mulF, zipT_eq]
  simp only [get_toArray]; rfl

theorem getA {α : Type} (x : List (List α)) (i : Nat) : (toA x)[i]! = (getF [] i x).toArray := by
  rw [toA, get_toArray, getF_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x[i]? <;> rfl

theorem getAA {α : Type} (x : List (List (List α))) (i : Nat) : (x.map toA).toArray[i]! = toA (getF [] i x) := by
  rw [get_toArray, getF_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x[i]? <;> rfl

theorem ofFn_toA {α : Type} (n : Nat) (f : Nat → Array α) (g : Nat → List α)
    (h : ∀ i, i < n → f i = (g i).toArray) :
    Array.ofFn (n := n) (fun i => f i.val) = toA (tabF g n 0) := by
  rw [ofFn_range, tabF_eq, toA, List.map_map, List.range_eq_range']
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [← List.range_eq_range', List.mem_range] at hi
  exact h i hi

theorem map_toA {α β : Type} (x : List (List α)) (f : Array α → Array β) (g : List α → List β)
    (h : ∀ l, l ∈ x → f l.toArray = (g l).toArray) : (toA x).map f = toA (mapF g x) := by
  rw [toA, toA, mapF_eq, List.map_toArray, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun l hl => h l hl

theorem map_poly {α β : Type} (l : List α) (f : α → β) : l.toArray.map f = (mapF f l).toArray := by
  rw [mapF_eq, List.map_toArray]

/-! ### NTT -/

theorem normF_eq (n : Nat) (l : List Nat) :
    normF n l = (l.take n).map (· % Spec.Ntt.q)
      ++ List.replicate (n - ((l.take n).map (· % Spec.Ntt.q)).length) 0 := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil =>
      show 0 :: normF n [] = _
      rw [ih]; simp [List.replicate_succ]
    | cons x l =>
      show x % 8380417 :: normF n l = _
      rw [ih]; simp [Spec.Ntt.q]

theorem normF_length (n : Nat) (l : List Nat) : (normF n l).length = n := by
  rw [normF_eq]; simp; omega

theorem loF_eq (z n : Nat) (xs hs rest : List Nat) (h1 : n ≤ xs.length) (h2 : n ≤ hs.length) :
    loF z n xs hs rest = (Spec.Ntt.nttButterflyPair z (xs.take n) (hs.take n)).1 ++ rest := by
  induction n generalizing xs hs with
  | zero => simp [Spec.Ntt.nttButterflyPair]; rfl
  | succ n ih =>
    match xs, hs, h1, h2 with
    | x :: xs, y :: hs, h1, h2 =>
      show _ :: loF z n xs hs rest = _
      rw [ih _ _ (by simpa using h1) (by simpa using h2)]
      rfl

theorem hiF_eq (z n : Nat) (xs hs : List Nat) (k : List Nat → List Nat) (h1 : n ≤ xs.length) (h2 : n ≤ hs.length) :
    hiF z n xs hs k = (Spec.Ntt.nttButterflyPair z (xs.take n) (hs.take n)).2 ++ k (hs.drop n) := by
  induction n generalizing xs hs with
  | zero => simp [Spec.Ntt.nttButterflyPair]; rfl
  | succ n ih =>
    match xs, hs, h1, h2 with
    | x :: xs, y :: hs, h1, h2 =>
      show _ :: hiF z n xs hs k = _
      rw [ih _ _ (by simpa using h1) (by simpa using h2)]
      rfl

theorem iloF_eq (z n : Nat) (xs hs rest : List Nat) (h1 : n ≤ xs.length) (h2 : n ≤ hs.length) :
    iloF n xs hs rest = (Spec.Ntt.invNttButterflyPair z (xs.take n) (hs.take n)).1 ++ rest := by
  induction n generalizing xs hs with
  | zero => simp [Spec.Ntt.invNttButterflyPair]; rfl
  | succ n ih =>
    match xs, hs, h1, h2 with
    | x :: xs, y :: hs, h1, h2 =>
      show _ :: iloF n xs hs rest = _
      rw [ih _ _ (by simpa using h1) (by simpa using h2)]
      rfl

theorem ihiF_eq (z n : Nat) (xs hs : List Nat) (k : List Nat → List Nat) (h1 : n ≤ xs.length) (h2 : n ≤ hs.length) :
    ihiF z n xs hs k = (Spec.Ntt.invNttButterflyPair z (xs.take n) (hs.take n)).2 ++ k (hs.drop n) := by
  induction n generalizing xs hs with
  | zero => simp [Spec.Ntt.invNttButterflyPair]; rfl
  | succ n ih =>
    match xs, hs, h1, h2 with
    | x :: xs, y :: hs, h1, h2 =>
      show _ :: ihiF z n xs hs k = _
      rw [ih _ _ (by simpa using h1) (by simpa using h2)]
      rfl

theorem bf_length (z n : Nat) (a b : List Nat) (ha : a.length = n) (hb : b.length = n) :
    (Spec.Ntt.nttButterflyPair z a b).1.length = n ∧ (Spec.Ntt.nttButterflyPair z a b).2.length = n := by
  induction n generalizing a b with
  | zero => cases a <;> simp at ha; simp [Spec.Ntt.nttButterflyPair]
  | succ n ih =>
    match a, b, ha, hb with
    | x :: a, y :: b, ha, hb =>
      have := ih a b (by simpa using ha) (by simpa using hb)
      simp [Spec.Ntt.nttButterflyPair, this]

theorem ibf_length (z n : Nat) (a b : List Nat) (ha : a.length = n) (hb : b.length = n) :
    (Spec.Ntt.invNttButterflyPair z a b).1.length = n ∧ (Spec.Ntt.invNttButterflyPair z a b).2.length = n := by
  induction n generalizing a b with
  | zero => cases a <;> simp at ha; simp [Spec.Ntt.invNttButterflyPair]
  | succ n ih =>
    match a, b, ha, hb with
    | x :: a, y :: b, ha, hb =>
      have := ih a b (by simpa using ha) (by simpa using hb)
      simp [Spec.Ntt.invNttButterflyPair, this]

theorem hd_drop (xs : List Nat) (m : Nat) : hd (xs.drop m) = xs.getD m 0 := by
  rw [List.getD_eq_getElem?_getD, ← List.head?_drop]
  cases xs.drop m <;> rfl

theorem tl_drop (xs : List Nat) (m : Nat) : tl (xs.drop m) = xs.drop (m + 1) := by
  rw [tl_eq, List.drop_drop]

theorem layerF_eq (len blk m : Nat) (xs : List Nat) (h : xs.length = blk * (2 * len)) :
    Spec.Ntt.nttLayerBlocks len blk m xs = (layerF len blk (zL.drop (m + 1)) xs, m + blk) ∧
      (layerF len blk (zL.drop (m + 1)) xs).length = blk * (2 * len) := by
  induction blk generalizing m xs with
  | zero => exact ⟨rfl, by simp; rfl⟩
  | succ blk ih =>
    rw [Nat.succ_mul] at h
    have e : layerF len (blk + 1) (zL.drop (m + 1)) xs
        = loF (hd (zL.drop (m + 1))) len xs (dropF len xs)
          (hiF (hd (zL.drop (m + 1))) len xs (dropF len xs) fun rest => layerF len blk (tl (zL.drop (m + 1))) rest) := rfl
    have hz : hd (zL.drop (m + 1)) = Spec.Ntt.zetas[m + 1]! := by
      rw [hd_drop]; exact (get_toArray (α := Nat) zL (m + 1)).symm
    have h1 : len ≤ xs.length := by omega
    have h2 : len ≤ (xs.drop len).length := by rw [List.length_drop]; omega
    obtain ⟨ih1, ih2⟩ := ih (m + 1) ((xs.drop len).drop len) (by rw [List.length_drop, List.length_drop]; omega)
    have hb := bf_length Spec.Ntt.zetas[m + 1]! len (xs.take len) ((xs.drop len).take len)
      (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
    rw [e, dropF_eq, loF_eq _ _ _ _ _ h1 h2, hiF_eq _ _ _ _ _ h1 h2, tl_drop, hz]
    constructor
    · rw [Spec.Ntt.nttLayerBlocks]
      simp only [List.splitAt_eq, ih1]
      rw [List.append_assoc, show m + 1 + blk = m + (blk + 1) by omega]
    · rw [List.length_append, List.length_append, hb.1, hb.2, ih2, Nat.succ_mul blk]; omega

theorem invZetasL_get (j : Nat) (h : j < 256) :
    invZetasL.getD j 0 = (Spec.Ntt.q - Spec.Ntt.zetas[255 - j]!) % Spec.Ntt.q := by
  have hl : zL.length = 256 := by decide
  have hz : Spec.Ntt.zetas[255 - j]! = zL.getD (255 - j) 0 := (get_toArray (α := Nat) zL (255 - j))
  rw [hz, invZetasL, revF_eq, mapF_eq, List.append_nil, List.getD_eq_getElem?_getD,
    List.getElem?_reverse (by simp [hl, h]), List.getElem?_map, List.length_map, hl,
    List.getD_eq_getElem?_getD, show 256 - 1 - j = 255 - j from rfl, List.getElem?_eq_getElem (by omega)]
  rfl

theorem ilayerF_eq (len blk j : Nat) (xs : List Nat) (h : xs.length = blk * (2 * len)) (hj : j + blk ≤ 256) :
    Spec.Ntt.invNttLayerBlocks len blk (256 - j) xs = (ilayerF len blk (invZetasL.drop j) xs, 256 - (j + blk)) ∧
      (ilayerF len blk (invZetasL.drop j) xs).length = blk * (2 * len) := by
  induction blk generalizing j xs with
  | zero => exact ⟨rfl, by simp; rfl⟩
  | succ blk ih =>
    rw [Nat.succ_mul] at h
    have e : ilayerF len (blk + 1) (invZetasL.drop j) xs
        = iloF len xs (dropF len xs)
          (ihiF (hd (invZetasL.drop j)) len xs (dropF len xs) fun rest => ilayerF len blk (tl (invZetasL.drop j)) rest) := rfl
    have hz : hd (invZetasL.drop j) = (Spec.Ntt.q - Spec.Ntt.zetas[255 - j]!) % Spec.Ntt.q := by
      rw [hd_drop, invZetasL_get j (by omega)]
    have h1 : len ≤ xs.length := by omega
    have h2 : len ≤ (xs.drop len).length := by rw [List.length_drop]; omega
    obtain ⟨ih1, ih2⟩ := ih (j + 1) ((xs.drop len).drop len) (by rw [List.length_drop, List.length_drop]; omega) (by omega)
    have hb := ibf_length ((Spec.Ntt.q - Spec.Ntt.zetas[255 - j]!) % Spec.Ntt.q) len (xs.take len) ((xs.drop len).take len)
      (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
    have hm : 256 - j - 1 = 255 - j := by omega
    have hm2 : 255 - j = 256 - (j + 1) := by omega
    rw [e, dropF_eq, hz, iloF_eq _ _ _ _ _ h1 h2, ihiF_eq _ _ _ _ _ h1 h2, tl_drop]
    constructor
    · rw [Spec.Ntt.invNttLayerBlocks]
      simp only [List.splitAt_eq, hm]
      rw [← hm2] at ih1
      simp only [ih1]
      rw [List.append_assoc, show j + 1 + blk = j + (blk + 1) by omega]
    · rw [List.length_append, List.length_append, hb.1, hb.2, ih2, Nat.succ_mul blk]; omega

theorem nttLayer_eq (len blk m : Nat) (xs : List Nat) (hb : 256 / (2 * len) = blk) (hl : blk * (2 * len) = 256)
    (h : xs.length = 256) :
    Spec.Ntt.nttLayer (xs, m) len = (layerF len blk (dropF (m + 1) zL) xs, m + blk) ∧
      (layerF len blk (dropF (m + 1) zL) xs).length = 256 := by
  have := layerF_eq len blk m xs (by omega)
  rw [dropF_eq]
  refine ⟨?_, by rw [this.2, hl]⟩
  rw [Spec.Ntt.nttLayer, Spec.Ntt.n, hb]; exact this.1

theorem inttLayer_eq (len blk j : Nat) (xs : List Nat) (hb : 256 / (2 * len) = blk) (hl : blk * (2 * len) = 256)
    (h : xs.length = 256) (hj : j + blk ≤ 256) :
    Spec.Ntt.invNttLayer (xs, 256 - j) len = (ilayerF len blk (dropF j invZetasL) xs, 256 - (j + blk)) ∧
      (ilayerF len blk (dropF j invZetasL) xs).length = 256 := by
  have := ilayerF_eq len blk j xs (by omega) hj
  rw [dropF_eq]
  refine ⟨?_, by rw [this.2, hl]⟩
  rw [Spec.Ntt.invNttLayer, Spec.Ntt.n, hb]; exact this.1

theorem ntt_eq (l : List Nat) : Spec.Ntt.ntt l.toArray = (nttF l).toArray := by
  unfold Spec.Ntt.ntt nttF
  dsimp only
  rw [Spec.Ntt.n, ← normF_eq 256 l]
  have h0 := normF_length 256 l
  generalize normF 256 l = x0 at h0 ⊢
  obtain ⟨e1, h1⟩ := nttLayer_eq 128 1 0 x0 rfl rfl h0
  obtain ⟨e2, h2⟩ := nttLayer_eq 64 2 1 _ rfl rfl h1
  obtain ⟨e3, h3⟩ := nttLayer_eq 32 4 3 _ rfl rfl h2
  obtain ⟨e4, h4⟩ := nttLayer_eq 16 8 7 _ rfl rfl h3
  obtain ⟨e5, h5⟩ := nttLayer_eq 8 16 15 _ rfl rfl h4
  obtain ⟨e6, h6⟩ := nttLayer_eq 4 32 31 _ rfl rfl h5
  obtain ⟨e7, h7⟩ := nttLayer_eq 2 64 63 _ rfl rfl h6
  obtain ⟨e8, h8⟩ := nttLayer_eq 1 128 127 _ rfl rfl h7
  simp only [List.foldl, Nat.reduceAdd] at e1 e2 e3 e4 e5 e6 e7 e8 ⊢
  rw [e1, e2, e3, e4, e5, e6, e7, e8]

theorem intt_eq (l : List Nat) : Spec.Ntt.invNtt l.toArray = (inttF l).toArray := by
  unfold Spec.Ntt.invNtt inttF
  dsimp only
  rw [Spec.Ntt.n, ← normF_eq 256 l]
  have h0 := normF_length 256 l
  generalize normF 256 l = x0 at h0 ⊢
  obtain ⟨e1, h1⟩ := inttLayer_eq 1 128 0 x0 rfl rfl h0 (by decide)
  obtain ⟨e2, h2⟩ := inttLayer_eq 2 64 128 _ rfl rfl h1 (by decide)
  obtain ⟨e3, h3⟩ := inttLayer_eq 4 32 192 _ rfl rfl h2 (by decide)
  obtain ⟨e4, h4⟩ := inttLayer_eq 8 16 224 _ rfl rfl h3 (by decide)
  obtain ⟨e5, h5⟩ := inttLayer_eq 16 8 240 _ rfl rfl h4 (by decide)
  obtain ⟨e6, h6⟩ := inttLayer_eq 32 4 248 _ rfl rfl h5 (by decide)
  obtain ⟨e7, h7⟩ := inttLayer_eq 64 2 252 _ rfl rfl h6 (by decide)
  obtain ⟨e8, h8⟩ := inttLayer_eq 128 1 254 _ rfl rfl h7 (by decide)
  simp only [List.foldl, Nat.reduceAdd, Nat.reduceSub, Nat.sub_zero] at e1 e2 e3 e4 e5 e6 e7 e8 ⊢
  rw [e1, e2, e3, e4, e5, e6, e7, e8, mapF_eq]
  rfl

/-! ### Vectors -/

theorem dotF_eq (row v : List (List Nat)) (n i : Nat) (acc : List Nat) :
    (List.range' i n).foldl (fun acc j => Spec.Ntt.polyAdd acc
      (Spec.Ntt.multiplyNTTs (toA row)[j]! (toA v)[j]!)) acc.toArray = (dotF row v n i acc).toArray := by
  induction n generalizing i acc with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_succ, List.foldl_cons, getA, getA, polyMul_eq, polyAdd_eq, ih]
    rfl

theorem rowDot_eq (l : Nat) (row v : List (List Nat)) :
    rowDot l (toA row) (toA v) = (dotF row v l 0 zeroF).toArray := by
  rw [rowDot, List.range_eq_range', zero_eq]; exact dotF_eq row v l 0 zeroF

theorem matVecInv_eq (p : Params) (a : List (List (List Nat))) (v : List (List Nat)) :
    matVecInv p (a.map toA).toArray (toA v) = toA (matF p a v) := by
  unfold matVecInv matF
  exact ofFn_toA p.k (fun i => Spec.Ntt.invNtt (rowDot p.l (a.map toA).toArray[i]! (toA v))) _
    fun i _ => by rw [getAA, rowDot_eq, intt_eq]

theorem scalarVecInv_eq (c : List Nat) (v : List (List Nat)) :
    scalarVecInv c.toArray (toA v) = toA (mapF (fun x => inttF (mulF c x)) v) :=
  map_toA v _ _ fun l _ => by rw [polyMul_eq, intt_eq]

theorem mapNtt_eq (v : List (List Nat)) : (toA v).map Spec.Ntt.ntt = toA (mapF nttF v) :=
  map_toA v _ _ fun l _ => ntt_eq l

/-! ### Packing -/

theorem packF_eq (w : Nat) (xs : List Nat) : packF (2 ^ w) xs = packNat w xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => show x % 2 ^ w + 2 ^ w * packF (2 ^ w) xs = _; rw [ih]; rfl

theorem packPoly_eq (w : Nat) (xs : List Nat) : packPoly w xs = natToBytesLE (packF (2 ^ w) xs) (32 * w) := by
  rw [packPoly, packF_eq]

theorem catF_lt (M : Nat) (hM : 0 < M) (g : Nat → Nat) (n i : Nat) : catF M g n i < M ^ n := by
  induction n generalizing i with
  | zero => show 0 < 1; decide
  | succ n ih =>
    show g i % M + M * catF M g n (i + 1) < _
    have h1 := Nat.mod_lt (g i) hM
    have h2 := Nat.mul_le_mul_left M (ih (i + 1))
    rw [Nat.pow_succ, Nat.mul_comm (M ^ n)]
    rw [Nat.succ_eq_add_one, Nat.mul_add] at h2; omega

theorem catF_eq (m : Nat) (f : Nat → List UInt8) (g : Nat → Nat) (n i : Nat)
    (h : ∀ j, i ≤ j → j < i + n → f j = natToBytesLE (g j) m) :
    (List.range' i n).flatMap f = natToBytesLE (catF (256 ^ m) g n i) (n * m) := by
  induction n generalizing i with
  | zero => simp [natToBytesLE]
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, ih (i + 1) (fun j h1 h2 => h j (by omega) (by omega)),
      h i (Nat.le_refl _) (by omega), ← nb_mod (g i), nb_append _ _ _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide))),
      Nat.succ_mul, Nat.add_comm (n * m)]
    rfl

theorem flatMap_nb (m : Nat) (f : Nat → List UInt8) (g : Nat → Nat) (n : Nat)
    (h : ∀ j, j < n → f j = natToBytesLE (g j) m) :
    (List.range n).flatMap f = natToBytesLE (catF (256 ^ m) g n 0) (n * m) := by
  rw [List.range_eq_range']; exact catF_eq m f g n 0 fun j _ h2 => h j (by omega)

theorem unpF_eq (M : Nat) (f : Nat → Nat) (n V : Nat) :
    unpF M f n V = (List.range n).map fun i => f (V / M ^ i % M) := by
  induction n generalizing V with
  | zero => rfl
  | succ n ih =>
    show f (V % M) :: unpF M f n (V / M) = _
    rw [ih, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.pow_zero, Nat.div_one]
    congr 1
    apply List.map_congr_left; intro i _
    simp only [Function.comp_apply, Nat.succ_eq_add_one]
    rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm M]

theorem unpackPoly_eq (w V : Nat) :
    unpackPoly w (natToBytesLE V (32 * w)) = (List.range 256).map fun i => V / (2 ^ w) ^ i % 2 ^ w := by
  unfold unpackPoly
  dsimp only
  apply List.map_congr_left; intro i hi
  rw [List.mem_range] at hi
  rw [bn_nb, two56, ← Nat.pow_mul]
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_mod_two_pow]
  by_cases hj : j < w
  · have h1 : w * i + w ≤ 256 * w := by
      have := Nat.mul_le_mul_left w (show i + 1 ≤ 256 from hi)
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    have h2 : j + w * i < 8 * (32 * w) := by omega
    simp [hj, h2]
  · simp [hj]

theorem intToModQ_sub (g d : Nat) (h : d ≤ 8380417 + g) :
    intToModQ ((g : Int) - (d : Int)) = (8380417 + g - d) % 8380417 := by
  unfold intToModQ
  simp only [Spec.Ntt.q]
  omega

theorem resF_eq (w g V : Nat) (hg : 2 ^ w ≤ 8380417 + g) :
    ((unpackPoly w (natToBytesLE V (32 * w))).map fun (c : Nat) => intToModQ ((g : Int) - (c : Int)))
      = resF w g V := by
  rw [unpackPoly_eq w V, resF, unpF_eq, List.map_map]
  apply List.map_congr_left; intro i _
  have := Nat.mod_lt (V / (2 ^ w) ^ i) (Nat.two_pow_pos w)
  exact intToModQ_sub g (V / (2 ^ w) ^ i % 2 ^ w) (by omega)

/-! ### Rounding -/

theorem centered_eq (x : Nat) : centeredModQ x
    = if x % 8380417 ≤ 4190208 then ((x % 8380417 : Nat) : Int) else ((x % 8380417 : Nat) : Int) - 8380417 := rfl

theorem cenSub_eq (g x : Nat) : ((g : Int) - centeredModQ x).toNat = cenSub g x := by
  rw [centered_eq]
  simp only [cenSub, bc_ble, nmod, nsub, nadd]
  have := Nat.mod_lt x (show 0 < 8380417 by decide)
  split <;> omega

theorem p2_lo (x : Nat) (h : x % 8380417 % 8192 ≤ 4096) :
    Spec.Rounding.power2Round x = (x % 8380417 / 8192, ((x % 8380417 % 8192 : Nat) : Int)) := ite_eq_left h
theorem p2_hi (x : Nat) (h : ¬ x % 8380417 % 8192 ≤ 4096) :
    Spec.Rounding.power2Round x = (x % 8380417 / 8192 + 1, ((x % 8380417 % 8192 : Nat) : Int) - ((8192 : Nat) : Int)) :=
  ite_eq_right h

theorem p2hi_eq (x : Nat) : (Spec.Rounding.power2Round x).1 = p2hi x := by
  simp only [p2hi, bc_ble, nmod, ndiv]
  by_cases h : x % 8380417 % 8192 ≤ 4096
  · rw [p2_lo x h, ite_eq_left h]
  · rw [p2_hi x h, ite_eq_right h]

theorem p2lo_eq (x : Nat) : intToModQ (Spec.Rounding.power2Round x).2 = p2lo x := by
  simp only [p2lo, bc_ble, nmod, nsub, nadd]
  by_cases h : x % 8380417 % 8192 ≤ 4096
  · rw [p2_lo x h, ite_eq_left h]
    simp only [intToModQ, Spec.Ntt.q]; omega
  · rw [p2_hi x h, ite_eq_right h]
    simp only [intToModQ, Spec.Ntt.q]; omega

theorem dec_lo (g x : Nat) (h : x % 8380417 % (2 * g) ≤ g) : Spec.Rounding.decompose x g
    = if 2 * g * (x % 8380417 / (2 * g)) = 8380416 then (0, ((x % 8380417 % (2 * g) : Nat) : Int) - 1)
      else (x % 8380417 / (2 * g), ((x % 8380417 % (2 * g) : Nat) : Int)) := by
  have h' : x % 8380417 % (2 * g) ≤ 2 * g / 2 := by omega
  exact dite_eq_left h'

theorem dec_hi (g x : Nat) (h : ¬ x % 8380417 % (2 * g) ≤ g) : Spec.Rounding.decompose x g
    = if 2 * g * (x % 8380417 / (2 * g) + 1) = 8380416
        then (0, ((x % 8380417 % (2 * g) : Nat) : Int) - ((2 * g : Nat) : Int) - 1)
      else (x % 8380417 / (2 * g) + 1, ((x % 8380417 % (2 * g) : Nat) : Int) - ((2 * g : Nat) : Int)) := by
  have h' : ¬ x % 8380417 % (2 * g) ≤ 2 * g / 2 := by omega
  exact dite_eq_right h'

theorem hbF_eq (g x : Nat) : Spec.Rounding.highBits x g = hbF g x := by
  rw [Spec.Rounding.highBits]
  simp only [hbF, bc_ble, bc_beq, nmod, ndiv, nmul, nsucc]
  by_cases h : x % 8380417 % (2 * g) ≤ g
  · rw [dec_lo g x h, ite_eq_left h]; split <;> rfl
  · rw [dec_hi g x h, ite_eq_right h]; split <;> rfl

theorem lbOk_eq (g bd x : Nat) (hg : 0 < g) :
    decide ((Spec.Rounding.lowBits x g).natAbs < bd) = lbOk g bd x := by
  rw [Spec.Rounding.lowBits]
  simp only [lbOk, bc_ble, bc_beq, nmod, ndiv, nmul, nsucc, nsub]
  have hlt := Nat.mod_lt (x % 8380417) (show 0 < 2 * g by omega)
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  by_cases h : x % 8380417 % (2 * g) ≤ g
  · rw [dec_lo g x h, ite_eq_left h]
    generalize x % 8380417 % (2 * g) = t at *
    split
    · split <;> simp only [Nat.ble_eq] <;> omega
    · simp only [Nat.ble_eq]; omega
  · rw [dec_hi g x h, ite_eq_right h]
    generalize x % 8380417 % (2 * g) = t at *
    split <;> simp only [Nat.ble_eq] <;> omega

theorem nmOk_eq (bd x : Nat) : decide ((centeredModQ x).natAbs < bd) = nmOk bd x := by
  rw [centered_eq]
  simp only [nmOk, bc_ble, nmod, nsub, nsucc]
  have := Nat.mod_lt x (show 0 < 8380417 by decide)
  rw [Bool.eq_iff_iff]
  split <;> simp only [decide_eq_true_eq, Nat.ble_eq] <;> omega

theorem allF_eq {α : Type} (f : α → Bool) (xs : List α) : allF f xs = xs.all f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    show bc (f x) (allF f xs) false = _
    rw [ih, List.all_cons]; cases f x <;> rfl

theorem all_toA {α : Type} (x : List (List α)) (f : α → Bool) :
    ((toA x).all fun poly => poly.all f) = allF (allF f) x := by
  rw [allF_eq, toA, List.all_toArray, List.all_map]
  congr 1; funext l
  simp only [Function.comp_apply, List.all_toArray, allF_eq]

theorem hintBit_eq (g z r : Nat) : Spec.Rounding.makeHint z r g = hintBit g z r := by
  unfold Spec.Rounding.makeHint hintBit
  rw [hbF_eq, hbF_eq, bc_beq]
  simp only [nmod, nadd, Spec.Rounding.q]
  split
  · next h => simp [h]
  · next h => simp [h]

/-! ### High-bits encoding -/

theorem hd_eq (xs : List Nat) : hd xs = xs.getD 0 0 := by cases xs <;> rfl

theorem pack4F_eq (n : Nat) (xs : List Nat) :
    (List.range n).map (fun g => UInt8.ofNat (xs.getD (2 * g) 0 % 16 + xs.getD (2 * g + 1) 0 % 16 * 16))
      = natToBytesLE (pack4F n xs) n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    have e : pack4F (n + 1) xs = hd xs % 16 + hd (tl xs) % 16 * 16 + 256 * pack4F n (tl (tl xs)) := rfl
    have h1 : (hd xs % 16 + hd (tl xs) % 16 * 16 + 256 * pack4F n (tl (tl xs))) % 256
        = hd xs % 16 + hd (tl xs) % 16 * 16 := by omega
    have h2 : (hd xs % 16 + hd (tl xs) % 16 * 16 + 256 * pack4F n (tl (tl xs))) / 256 = pack4F n (tl (tl xs)) := by omega
    rw [e, natToBytesLE, h1, h2, ← ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp [hd_eq, tl_eq]
    · apply List.map_congr_left; intro i _
      simp only [Function.comp_apply, tl_eq, List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [show 1 + (1 + 2 * i) = 2 * (i + 1) by omega, show 1 + (1 + (2 * i + 1)) = 2 * (i + 1) + 1 by omega]

theorem nb3 (v : Nat) : [UInt8.ofNat (v % 256), UInt8.ofNat (v / 256 % 256), UInt8.ofNat (v / 65536 % 256)]
    = natToBytesLE (v % 16777216) 3 := by
  have h1 : v % 16777216 % 256 = v % 256 := by omega
  have h2 : v % 16777216 / 256 % 256 = v / 256 % 256 := by omega
  have h3 : v % 16777216 / 256 / 256 % 256 = v / 65536 % 256 := by omega
  simp only [natToBytesLE, h1, h2, h3]

theorem pack6F_eq (n : Nat) (xs : List Nat) :
    (List.range n).flatMap (fun g =>
      let packed := xs.getD (4 * g) 0 + xs.getD (4 * g + 1) 0 * 64 + xs.getD (4 * g + 2) 0 * 4096
        + xs.getD (4 * g + 3) 0 * 262144
      [UInt8.ofNat (packed % 256), UInt8.ofNat (packed / 256 % 256), UInt8.ofNat (packed / 65536 % 256)])
      = natToBytesLE (pack6F n xs) (3 * n) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    have e : pack6F (n + 1) xs = (hd xs + hd (tl xs) * 64 + hd (tl (tl xs)) * 4096 + hd (tl (tl (tl xs))) * 262144) % 16777216
        + 256 ^ 3 * pack6F n (tl (tl (tl (tl xs)))) := rfl
    rw [e, show 3 * (n + 1) = 3 + 3 * n by omega, ← nb_append _ _ 3 _ (show _ % 16777216 < 256 ^ 3 from Nat.mod_lt _ (by decide)), ← nb3, ← ih,
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    congr 1
    · simp [hd_eq, tl_eq]
    · congr 1; funext i
      simp only [tl_eq, List.getD_eq_getElem?_getD, List.getElem?_drop]
      rw [show 1 + (1 + (1 + (1 + 4 * i))) = 4 * (i + 1) by omega,
        show 1 + (1 + (1 + (1 + (4 * i + 1)))) = 4 * (i + 1) + 1 by omega,
        show 1 + (1 + (1 + (1 + (4 * i + 2)))) = 4 * (i + 1) + 2 by omega,
        show 1 + (1 + (1 + (1 + (4 * i + 3)))) = 4 * (i + 1) + 3 by omega]

theorem w1F_eq (bits : Nat) (xs : List Nat) (h : bits = 6 ∨ bits = 4) :
    encodeW1Poly bits xs.toArray = natToBytesLE (w1F bits xs) (32 * bits) := by
  unfold encodeW1Poly w1F
  simp only [get_toArray, bc_beq]
  rcases h with rfl | rfl
  · exact pack6F_eq 64 xs
  · exact pack4F_eq 128 xs

end

end MlDsaGateB.WitnessFast
