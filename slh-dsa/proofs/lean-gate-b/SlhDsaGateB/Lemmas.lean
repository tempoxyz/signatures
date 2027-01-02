import Spec.Fips205

/-!
# SLH-DSA Gate B — Shared Lemmas over Spec.Fips205

Length lemmas for every tweakable hash, WOTS+ chain composition, base-2^b digit bounds,
uniform-block extraction from concatenated signatures, and the generic Merkle
authentication-path reconstruction lemma (climb_correct) used for both XMSS and FORS trees.
-/

namespace SlhDsaGateB

open Spec.Fips205

/-! ## Generic list lemmas -/

theorem foldl_inv {α β : Type} {P : β → Prop} (f : β → α → β) (l : List α) (b : β)
    (hb : P b) (hf : ∀ b a, P b → P (f b a)) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons a l ih => exact ih _ (hf _ _ hb)

theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Nat.succ_mul]; omega

theorem length_flatMap_range {α : Type} (c n : Nat) (f : Nat → List α)
    (h : ∀ i < c, (f i).length = n) : ((List.range c).flatMap f).length = c * n := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih (fun i hi => h i (by omega))]
    simp [h c (by omega), Nat.succ_mul]

theorem slice_flatMap_range {α : Type} (c n : Nat) (f : Nat → List α)
    (h : ∀ i < c, (f i).length = n) (i : Nat) (hi : i < c) :
    (((List.range c).flatMap f).drop (i * n)).take n = f i := by
  induction c with
  | zero => omega
  | succ c ih =>
    have hL := length_flatMap_range c n f (fun j hj => h j (by omega))
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hic : i < c
    · have h1 : (i + 1) * n ≤ c * n := Nat.mul_le_mul_right _ hic
      have h2 : (i + 1) * n = i * n + n := Nat.succ_mul _ _
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length
        (by rw [List.length_drop]; omega)]
      exact ih (fun j hj => h j (by omega)) hic
    · have hic' : i = c := by omega
      subst hic'
      rw [List.drop_left' hL, List.take_of_length_le (by rw [h i (by omega)]; omega)]

theorem block_flatMap_range (p : Params) (c : Nat) (f : Nat → Bytes)
    (h : ∀ i < c, (f i).length = p.n) (i : Nat) (hi : i < c) :
    block p ((List.range c).flatMap f) i = f i :=
  slice_flatMap_range c p.n f h i hi

theorem flatMap_range_congr {α : Type} (c : Nat) (f g : Nat → List α)
    (h : ∀ i < c, f i = g i) : (List.range c).flatMap f = (List.range c).flatMap g := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_append,
      ih (fun i hi => h i (by omega))]
    simp only [List.flatMap_cons, List.flatMap_nil, h c (by omega)]

/-! ## Hash output lengths -/

theorem toByte_length (x n : Nat) : (toByte x n).length = n := by simp [toByte]

theorem sha256_length (m : Bytes) : (sha256 m).length = 32 := by
  have hc : ∀ st p o, (SHA256.compress st p o).size = 8 := by
    intro st p o; simp only [SHA256.compress]; rfl
  have hf : ∀ (l : List Nat) (p : Array UInt8) (st : Array SHA256.Word), st.size = 8 →
      (l.foldl (fun st k => SHA256.compress st p (64 * k)) st).size = 8 := by
    intro l p st hst
    exact foldl_inv (P := fun st : Array SHA256.Word => st.size = 8) _ l st hst
      (fun _ _ _ => hc _ _ _)
  simp only [sha256, SHA256.sha256]
  rw [List.length_flatMap]
  simp only [toByte_length]
  rw [sum_map_const, Array.length_toList, hf _ _ _ rfl]

theorem sha512_length (m : Bytes) : (sha512 m).length = 64 := by
  have hc : ∀ st p o, (SHA512.compress st p o).size = 8 := by
    intro st p o; simp only [SHA512.compress]; rfl
  have hf : ∀ (l : List Nat) (p : Array UInt8) (st : Array SHA512.Word), st.size = 8 →
      (l.foldl (fun st k => SHA512.compress st p (128 * k)) st).size = 8 := by
    intro l p st hst
    exact foldl_inv (P := fun st : Array SHA512.Word => st.size = 8) _ l st hst
      (fun _ _ _ => hc _ _ _)
  simp only [sha512, SHA512.sha512]
  rw [List.length_flatMap]
  simp only [toByte_length]
  rw [sum_map_const, Array.length_toList, hf _ _ _ rfl]

theorem F_length (p : Params) (hn : p.n ≤ 32) (s : Bytes) (a : Adrs) (m : Bytes) :
    (F p s a m).length = p.n := by
  unfold F; split <;> simp [Spec.Keccak.shake256_length, sha256_length] <;> omega

theorem PRF_length (p : Params) (hn : p.n ≤ 32) (s k : Bytes) (a : Adrs) :
    (PRF p s k a).length = p.n := by
  unfold PRF; split <;> simp [Spec.Keccak.shake256_length, sha256_length] <;> omega

theorem H_length (p : Params) (hn : p.n ≤ 32) (s : Bytes) (a : Adrs) (m : Bytes) :
    (H p s a m).length = p.n := by
  unfold H; split
  · simp [Spec.Keccak.shake256_length]
  · split <;> simp [sha256_length, sha512_length] <;> omega

theorem T_length (p : Params) (hn : p.n ≤ 32) (s : Bytes) (a : Adrs) (m : Bytes) :
    (T p s a m).length = p.n := H_length p hn s a m

theorem PRFmsg_length (p : Params) (hn : p.n ≤ 32) (k r m : Bytes) :
    (PRFmsg p k r m).length = p.n := by
  unfold PRFmsg; split
  · simp [Spec.Keccak.shake256_length]
  · split <;> simp [hmacSha256, hmacSha512, sha256_length, sha512_length] <;> omega

/-! ## WOTS+ chains -/

theorem chain_length (p : Params) (hn : p.n ≤ 32) (x : Bytes) (hx : x.length = p.n)
    (i s : Nat) (pk : Bytes) (a : Adrs) : (chain p x i s pk a).length = p.n := by
  unfold chain
  exact foldl_inv (P := fun b : Bytes => b.length = p.n) _ _ _ hx
    (fun _ _ _ => F_length p hn _ _ _)

/-- WOTS+ chain composition: chaining s steps from position i, then t more steps from
position i + s, equals chaining s + t steps from position i. -/
theorem chain_chain (p : Params) (x : Bytes) (i s t : Nat) (pk : Bytes) (a : Adrs) :
    chain p (chain p x i s pk a) (i + s) t pk a = chain p x i (s + t) pk a := by
  unfold chain
  rw [List.range_add, List.foldl_append, List.foldl_map]
  simp only [Nat.add_assoc]

theorem base2bGo_lt (x : Bytes) (b : Nat) :
    ∀ out inp bits total, ∀ v ∈ base2bGo x b out inp bits total, v < 2 ^ b := by
  intro out
  induction out with
  | zero => intro _ _ _ v hv; simp [base2bGo] at hv
  | succ out ih =>
    intro inp bits total v hv
    simp only [base2bGo, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact Nat.mod_lt _ (Nat.two_pow_pos b)
    · exact ih _ _ _ v hv

theorem base2b_lt (x : Bytes) (b outLen : Nat) : ∀ v ∈ base2b x b outLen, v < 2 ^ b :=
  base2bGo_lt x b outLen 0 0 0

theorem getElem!_lt (l : List Nat) (w : Nat) (hw : 0 < w) (h : ∀ v ∈ l, v < w) (i : Nat) :
    l[i]! < w := by
  rw [List.getElem!_eq_getElem?_getD]
  cases hl : l[i]? with
  | none => exact hw
  | some v => exact h v (List.mem_of_getElem? hl)

theorem wotsDigits_lt (p : Params) (msg : Bytes) (i : Nat) : (wotsDigits p msg)[i]! < p.w := by
  apply getElem!_lt _ _ (Nat.two_pow_pos _)
  intro v hv
  simp only [wotsDigits, List.mem_append] at hv
  rcases hv with hv | hv <;> exact base2b_lt _ _ _ v hv

theorem wotsSk_length (p : Params) (hn : p.n ≤ 32) (skSeed pkSeed : Bytes) (adrs : Adrs) (i : Nat) :
    (wotsSk p skSeed pkSeed adrs i).length = p.n := PRF_length p hn _ _ _

/-! ## Generic Merkle authentication-path reconstruction -/

/-- The climb step of Spec.Fips205.climb, with projections in place of the pattern match. -/
def climbStep (p : Params) (idx : Nat) (auth pkSeed : Bytes) (adrs : Adrs) (st : Bytes × Nat)
    (j : Nat) : Bytes × Nat :=
  if (idx / 2 ^ j) % 2 = 0 then
    (H p pkSeed { adrs with word2 := j + 1, word3 := st.2 / 2 } (st.1 ++ block p auth j), st.2 / 2)
  else
    (H p pkSeed { adrs with word2 := j + 1, word3 := (st.2 - 1) / 2 } (block p auth j ++ st.1),
      (st.2 - 1) / 2)

theorem climb_eq_fold (p : Params) (node : Bytes) (idx treeIdx : Nat) (auth : Bytes)
    (height : Nat) (pkSeed : Bytes) (adrs : Adrs) :
    climb p node idx treeIdx auth height pkSeed adrs =
      ((List.range height).foldl (climbStep p idx auth pkSeed adrs) (node, treeIdx)).1 := rfl

theorem div_pow_parity (base idx height m : Nat) (hm : m < height) :
    ((base * 2 ^ height + idx) / 2 ^ m) % 2 = (idx / 2 ^ m) % 2 := by
  have hp : 2 ^ height = 2 ^ (height - m - 1) * 2 * 2 ^ m := by
    rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
  rw [hp, show base * (2 ^ (height - m - 1) * 2 * 2 ^ m) + idx
      = idx + (2 * (base * 2 ^ (height - m - 1))) * 2 ^ m by
    simp only [Nat.mul_comm, Nat.mul_left_comm]; omega,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos m)]
  omega

theorem div_pow_succ (t m : Nat) : t / 2 ^ (m + 1) = t / 2 ^ m / 2 := by
  rw [Nat.pow_succ, Nat.div_div_eq_div_mul]

theorem div_pow_top (base idx height : Nat) (hidx : idx < 2 ^ height) :
    (base * 2 ^ height + idx) / 2 ^ height = base := by
  rw [show base * 2 ^ height + idx = idx + base * 2 ^ height by omega,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos height), Nat.div_eq_of_lt hidx]
  omega

/-- Generic Merkle reconstruction: if N is a Merkle tree (N (z+1) t = H(N z (2t) || N z (2t+1)))
whose nodes all have length n, and auth holds the siblings of leaf ti0 = base * 2^height + idx,
then climbing from the leaf reaches the subtree root N height base. -/
theorem climb_correct (p : Params) (N : Nat → Nat → Bytes) (pkSeed : Bytes) (adrs : Adrs)
    (hN : ∀ z t, N (z + 1) t =
      H p pkSeed { adrs with word2 := z + 1, word3 := t } (N z (2 * t) ++ N z (2 * t + 1)))
    (height base idx : Nat) (hidx : idx < 2 ^ height) (auth : Bytes)
    (hauth : ∀ j < height, block p auth j = N j (sibling ((base * 2 ^ height + idx) / 2 ^ j))) :
    climb p (N 0 (base * 2 ^ height + idx)) idx (base * 2 ^ height + idx) auth height pkSeed adrs
      = N height base := by
  rw [climb_eq_fold]
  generalize hti : base * 2 ^ height + idx = ti0 at hauth
  have key : ∀ m ≤ height, (List.range m).foldl (climbStep p idx auth pkSeed adrs) (N 0 ti0, ti0)
      = (N m (ti0 / 2 ^ m), ti0 / 2 ^ m) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      have hpar : (idx / 2 ^ m) % 2 = (ti0 / 2 ^ m) % 2 := by
        rw [← hti, div_pow_parity base idx height m (by omega)]
      rw [div_pow_succ ti0 m]
      generalize hq : ti0 / 2 ^ m = q at hpar
      have ha := hauth m (by omega)
      rw [hq] at ha
      unfold climbStep
      by_cases he : (idx / 2 ^ m) % 2 = 0
      · simp only [he, ↓reduceIte]
        have hq0 : q % 2 = 0 := by omega
        have hsib : sibling q = 2 * (q / 2) + 1 := by unfold sibling; simp only [hq0, ↓reduceIte]; omega
        rw [ha, hsib, hN m (q / 2), show 2 * (q / 2) = q by omega]
      · simp only [he, ↓reduceIte]
        have hq1 : q % 2 = 1 := by omega
        have hsib : sibling q = 2 * (q / 2) := by unfold sibling; simp only [hq1]; simp; omega
        rw [ha, hsib, hN m (q / 2), show (q - 1) / 2 = q / 2 by omega,
          show 2 * (q / 2) + 1 = q by omega]
  rw [key height (Nat.le_refl _), ← hti, div_pow_top base idx height hidx]

end SlhDsaGateB
