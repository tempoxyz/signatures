import Spec.Fips205

/-!
# Completeness of FIPS 205 signing and verification

Both sides reconstruct the FORS key from the same encoded signature. Similarly, the
hypertree signer computes each next message with the verifier's XMSS reconstruction.
We show that all slices agree and that the final XMSS reconstruction is precisely
the root computed at key generation. No digest distribution assumptions are needed.
-/

namespace Spec.Fips205

private theorem parameters {p : Params} (hp : p ∈ allParams) :
    p.n ≤ 32 ∧ 0 < p.d ∧ p.h / p.d = p.hp ∧ p.h - p.h / p.d = (p.d - 1) * p.hp ∧
    p.sigBytes = p.n + p.forsSigBytes + p.d * p.xmssSigBytes := by
  have h : allParams.all (fun q => decide (q.n ≤ 32 ∧ 0 < q.d ∧ q.h / q.d = q.hp ∧
      q.h - q.h / q.d = (q.d - 1) * q.hp ∧
      q.sigBytes = q.n + q.forsSigBytes + q.d * q.xmssSigBytes)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

private theorem flat_length {α : Type} (xs : List α) (f : α → Bytes) {n : Nat}
    (hf : ∀ i, (f i).length = n) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, hf, ih,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem range_length (k : Nat) (f : Nat → Bytes) {n : Nat}
    (hf : ∀ i, (f i).length = n) :
    ((List.range k).flatMap f).length = k * n := by
  rw [flat_length _ _ hf, List.length_range]

private theorem block_flat (p : Params) (f : Nat → Bytes)
    (hf : ∀ i, (f i).length = p.n) {i k : Nat} (hi : i < k) :
    block p ((List.range k).flatMap f) i = f i := by
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hi
  rw [ht, List.range_add, List.range_succ, List.flatMap_append, List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, block]
  rw [List.drop_left' (range_length i f hf), List.take_left' (hf i)]

private theorem sha256_length (m : Bytes) : (sha256 m).length = 32 := by
  unfold sha256 SHA256.sha256
  generalize (SHA256.pad m).toArray = a
  rw [flat_length _ _ (n := 4) (fun _ => by simp [toByte]), Array.length_toList]
  suffices ((List.range (a.size / 64)).foldl
      (fun st k => SHA256.compress st a (64 * k)) SHA256.H0).size = 8 by rw [this]
  exact List.foldlRecOn (motive := fun st : Array SHA256.Word => st.size = 8) _ _
    rfl (fun _ _ _ _ => rfl)

private theorem sha512_length (m : Bytes) : (sha512 m).length = 64 := by
  unfold sha512 SHA512.sha512
  generalize (SHA512.pad m).toArray = a
  rw [flat_length _ _ (n := 8) (fun _ => by simp [toByte]), Array.length_toList]
  suffices ((List.range (a.size / 128)).foldl
      (fun st k => SHA512.compress st a (128 * k)) SHA512.H0).size = 8 by rw [this]
  exact List.foldlRecOn (motive := fun st : Array SHA512.Word => st.size = 8) _ _
    rfl (fun _ _ _ _ => rfl)

variable {p : Params}

private theorem F_length (hn : p.n ≤ 32) (pk : Bytes) (a : Adrs) (m : Bytes) :
    (F p pk a m).length = p.n := by
  unfold F
  split <;> simp only [Keccak.shake256_length, List.length_take, sha256_length, Nat.min_eq_left hn]

private theorem PRF_length (hn : p.n ≤ 32) (pk sk : Bytes) (a : Adrs) :
    (PRF p pk sk a).length = p.n := by
  exact F_length hn pk a sk

private theorem H_length (hn : p.n ≤ 32) (pk : Bytes) (a : Adrs) (m : Bytes) :
    (H p pk a m).length = p.n := by
  have h64 : p.n ≤ 64 := by omega
  unfold H
  split
  · exact Keccak.shake256_length _ _
  · split <;> simp only [List.length_take, sha256_length, sha512_length, Nat.min_eq_left hn,
      Nat.min_eq_left h64]

private theorem PRFmsg_length (hn : p.n ≤ 32) (skPrf rand m : Bytes) :
    (PRFmsg p skPrf rand m).length = p.n := by
  have h64 : p.n ≤ 64 := by omega
  unfold PRFmsg
  split
  · exact Keccak.shake256_length _ _
  · split <;> simp only [hmacSha256, hmacSha512, List.length_take, sha256_length,
      sha512_length, Nat.min_eq_left hn, Nat.min_eq_left h64]

/-! ## WOTS+ chain reconstruction -/

private theorem base_digits (m : Bytes) (b k inp bits total : Nat) :
    (base2bGo m b k inp bits total).length = k ∧
    ∀ x ∈ base2bGo m b k inp bits total, x < 2 ^ b := by
  induction k generalizing inp bits total with
  | zero => simp [base2bGo]
  | succ k ih =>
    simp only [base2bGo, List.length_cons, List.mem_cons]
    generalize base2bFill m b inp bits total = s
    obtain ⟨i, r, t⟩ := s
    have h := ih i (r - b) t
    refine ⟨congrArg Nat.succ h.1, ?_⟩
    intro x hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact h.2 _ hx

private theorem digit_bound (p : Params) (m : Bytes) {i : Nat} (hi : i < p.len) :
    (wotsDigits p m)[i]! ≤ p.w - 1 := by
  have h : ∀ x : Bytes, ∀ k, (base2b x p.lgw k).length = k ∧
      ∀ y ∈ base2b x p.lgw k, y < p.w := fun x k => base_digits x p.lgw k 0 0 0
  have hl : (wotsDigits p m).length = p.len := by
    unfold wotsDigits Params.len
    rw [List.length_append, (h _ _).1, (h _ _).1]
  have hm : (wotsDigits p m)[i]! ∈ wotsDigits p m := by
    rw [getElem!_pos (wotsDigits p m) i (show i < (wotsDigits p m).length by omega)]
    exact List.getElem_mem _
  generalize (wotsDigits p m)[i]! = d at *
  have hd : d < p.w := by
    unfold wotsDigits at hm
    rcases List.mem_append.mp hm with hm | hm <;> exact (h _ _).2 _ hm
  omega

private theorem chain_length (hn : p.n ≤ 32) {x : Bytes} (hx : x.length = p.n)
    (i s : Nat) (pk : Bytes) (a : Adrs) :
    (chain p x i s pk a).length = p.n := by
  exact List.foldlRecOn (motive := fun y : Bytes => y.length = p.n) _ _ hx
    (fun _ _ _ _ => F_length hn _ _ _)

private theorem chain_join (p : Params) (x : Bytes) (d : Nat) (pk : Bytes) (a : Adrs)
    (hd : d ≤ p.w - 1) :
    chain p (chain p x 0 d pk a) d (p.w - 1 - d) pk a = chain p x 0 (p.w - 1) pk a := by
  have he : List.range (p.w - 1) =
      List.range d ++ (List.range (p.w - 1 - d)).map (fun j => d + j) :=
    (congrArg List.range (Nat.add_sub_of_le hd).symm).trans List.range_add
  unfold chain
  rw [he, List.foldl_append, List.foldl_map]
  simp only [Nat.zero_add]

private theorem wots_part_length (hn : p.n ≤ 32) (sk pk : Bytes) (a : Adrs) (i d : Nat) :
    (chain p (wotsSk p sk pk a i) 0 d pk { a with word2 := i }).length = p.n :=
  chain_length hn (PRF_length hn _ _ _) _ _ _ _

private theorem wots_length (hn : p.n ≤ 32) (m sk pk : Bytes) (a : Adrs) :
    (wotsSign p m sk pk a).length = p.len * p.n :=
  range_length _ _ (fun i => wots_part_length hn sk pk a i _)

private theorem wots_reconstruct (hn : p.n ≤ 32) (m sk pk : Bytes) (a : Adrs) :
    wotsPkFromSig p (wotsSign p m sk pk a) m pk a = wotsPkGen p sk pk a := by
  unfold wotsPkFromSig wotsPkGen
  apply congrArg (T p pk (wotsPkAdrs a))
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  unfold wotsSign
  rw [block_flat p _ (fun j => wots_part_length hn sk pk a j _) hi']
  exact chain_join p _ _ pk _ (digit_bound p m hi')

/-! ## XMSS authentication paths -/

private theorem xmssNode_length (hn : p.n ≤ 32) (sk : Bytes) (i z : Nat) (pk : Bytes)
    (a : Adrs) : (xmssNode p sk i z pk a).length = p.n := by
  cases z with
  | zero => rw [xmssNode]; exact H_length hn _ _ _
  | succ z => rw [xmssNode]; exact H_length hn _ _ _

private theorem xmssAuth_length (hn : p.n ≤ 32) (sk : Bytes) (i : Nat) (pk : Bytes)
    (a : Adrs) : (xmssAuth p sk i pk a).length = p.hp * p.n :=
  range_length _ _ (fun _ => xmssNode_length hn _ _ _ _ _)

private theorem xmssSign_length (hn : p.n ≤ 32) (m sk : Bytes) (i : Nat) (pk : Bytes)
    (a : Adrs) : (xmssSign p m sk i pk a).length = p.xmssSigBytes := by
  rw [xmssSign, List.length_append, wots_length hn, xmssAuth_length hn,
    Params.xmssSigBytes, Nat.add_mul]

private theorem fold_range {α : Type} (k : Nat) (step : α → Nat → α) (start : α)
    (state : Nat → α) (h0 : start = state 0)
    (hs : ∀ j < k, step (state j) j = state (j + 1)) :
    (List.range k).foldl step start = state k := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih (fun j hj => hs j (by omega))]
    exact hs k (by omega)

private theorem xmss_climb (hn : p.n ≤ 32) (sk : Bytes) (idx : Nat) (pk : Bytes)
    (a : Adrs) (hi : idx < 2 ^ p.hp) :
    climb p (xmssNode p sk idx 0 pk a) idx idx (xmssAuth p sk idx pk a) p.hp pk
      (a.setTypeAndClear TREE) = xmssNode p sk 0 p.hp pk a := by
  let state := fun j => (xmssNode p sk (idx / 2 ^ j) j pk a, idx / 2 ^ j)
  unfold climb
  rw [fold_range _ _ _ state]
  · simp only [state, Nat.div_eq_of_lt hi]
  · simp only [state, Nat.pow_zero, Nat.div_one]
  · intro j hj
    have hb : block p (xmssAuth p sk idx pk a) j =
        xmssNode p sk (sibling (idx / 2 ^ j)) j pk a :=
      block_flat p _ (fun _ => xmssNode_length hn _ _ _ _ _) hj
    have hd : idx / 2 ^ (j + 1) = idx / 2 ^ j / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    dsimp only [state]
    rw [hb, hd, xmssNode.eq_2]
    generalize idx / 2 ^ j = t
    unfold sibling
    split
    · rw [show 2 * (t / 2) = t by omega]
    · rw [show (t - 1) / 2 = t / 2 by omega,
        show 2 * (t / 2) + 1 = t by omega, show 2 * (t / 2) = t - 1 by omega]

private theorem xmss_reconstruct (hn : p.n ≤ 32) (m sk : Bytes) (idx : Nat)
    (pk : Bytes) (a : Adrs) (hi : idx < 2 ^ p.hp) :
    xmssPkFromSig p idx (xmssSign p m sk idx pk a) m pk a = xmssNode p sk 0 p.hp pk a := by
  have hw := wots_length hn m sk pk (wotsLeafAdrs a idx)
  unfold xmssPkFromSig xmssSign
  rw [List.take_left' hw, List.drop_left' hw,
    List.take_of_length_le (Nat.le_of_eq (xmssAuth_length hn sk idx pk a))]
  dsimp only [wotsLeafAdrs]
  rw [wots_reconstruct hn]
  exact xmss_climb hn sk idx pk a hi

/-! ## Hypertree

The signed prefix after j layers carries exactly the node, tree and leaf that
verification will have after reading the same j layers of the final signature.
-/

private def layers (p : Params) (m sk pk : Bytes) (tree leaf k : Nat) :=
  (List.range k).foldl (htStep p sk pk) ([], m, tree, leaf)

private theorem layers_succ (p : Params) (m sk pk : Bytes) (tree leaf k : Nat) :
    layers p m sk pk tree leaf (k + 1) = htStep p sk pk (layers p m sk pk tree leaf k) k := by
  unfold layers
  rw [List.range_succ, List.foldl_append]
  rfl

private theorem layers_length (hn : p.n ≤ 32) (m sk pk : Bytes) (tree leaf k : Nat) :
    (layers p m sk pk tree leaf k).1.length = k * p.xmssSigBytes := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    rw [layers_succ]
    simp only [htStep, List.length_append, ih, xmssSign_length hn, Nat.succ_mul]

private theorem htSign_length (hn : p.n ≤ 32) (m sk pk : Bytes) (tree leaf : Nat) :
    (htSign p m sk pk tree leaf).length = p.d * p.xmssSigBytes :=
  layers_length hn m sk pk tree leaf p.d

private theorem layers_indices (p : Params) (m sk pk : Bytes) (tree leaf k : Nat)
    (hl : leaf < 2 ^ p.hp) :
    (layers p m sk pk tree leaf k).2.2.1 = tree / 2 ^ (k * p.hp) ∧
    (layers p m sk pk tree leaf k).2.2.2 < 2 ^ p.hp := by
  induction k with
  | zero => simp only [Nat.zero_mul, Nat.pow_zero, Nat.div_one]; exact ⟨rfl, hl⟩
  | succ k ih =>
    rw [layers_succ]
    constructor
    · dsimp only [htStep]
      rw [Nat.shiftRight_eq_div_pow, ih.1,
        Nat.succ_mul, Nat.pow_add, Nat.div_div_eq_div_mul]
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem layers_prefix (p : Params) (m sk pk : Bytes) (tree leaf j k : Nat) (hj : j ≤ k) :
    ∃ tail : Bytes, (layers p m sk pk tree leaf k).1 =
      (layers p m sk pk tree leaf j).1 ++ tail := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact ⟨[], (List.append_nil _).symm⟩
  | succ k ih =>
    by_cases he : j = k + 1
    · subst j; exact ⟨[], (List.append_nil _).symm⟩
    obtain ⟨tail, ht⟩ := ih (by omega)
    rw [layers_succ]
    dsimp only [htStep]
    rw [ht, List.append_assoc]
    exact ⟨_, rfl⟩

private theorem layer_slice (hn : p.n ≤ 32) (m sk pk : Bytes) (tree leaf j : Nat)
    (hj : j < p.d) :
    let st := layers p m sk pk tree leaf j
    ((htSign p m sk pk tree leaf).drop (j * p.xmssSigBytes)).take p.xmssSigBytes =
      xmssSign p st.2.1 sk st.2.2.2 pk { Adrs.zero with layer := j, tree := st.2.2.1 } := by
  obtain ⟨tail, ht⟩ := layers_prefix p m sk pk tree leaf (j + 1) p.d hj
  rw [layers_succ] at ht
  unfold htSign
  change ((layers p m sk pk tree leaf p.d).1.drop _).take _ = _
  rw [ht]
  dsimp only [htStep]
  rw [List.append_assoc, List.drop_left' (layers_length hn m sk pk tree leaf j),
    List.take_left' (xmssSign_length hn _ _ _ _ _)]

private theorem top_root (hn : p.n ≤ 32) (m sk pk : Bytes) (tree leaf k : Nat)
    (ht : tree < 2 ^ (k * p.hp)) (hl : leaf < 2 ^ p.hp) :
    (layers p m sk pk tree leaf (k + 1)).2.1 =
      xmssNode p sk 0 p.hp pk { Adrs.zero with layer := k } := by
  obtain ⟨htree, hleaf⟩ := layers_indices p m sk pk tree leaf k hl
  rw [layers_succ]
  dsimp only [htStep]
  rw [xmss_reconstruct hn _ _ _ _ _ hleaf, htree, Nat.div_eq_of_lt ht]
  rfl

private theorem hypertree (hp : p ∈ allParams) (m sk pk : Bytes) (tree leaf : Nat)
    (ht : tree < 2 ^ ((p.d - 1) * p.hp)) (hl : leaf < 2 ^ p.hp) :
    htVerify p m (htSign p m sk pk tree leaf) pk tree leaf
      (xmssNode p sk 0 p.hp pk { Adrs.zero with layer := p.d - 1 }) = true := by
  obtain ⟨hn, hd, _⟩ := parameters hp
  have hr := top_root hn m sk pk tree leaf (p.d - 1) ht hl
  rw [Nat.sub_add_cancel hd] at hr
  unfold htVerify
  rw [fold_range _ _ _ (fun j => (layers p m sk pk tree leaf j).2)]
  · exact beq_iff_eq.mpr hr
  · rfl
  · intro j hj
    dsimp only
    rw [layer_slice hn m sk pk tree leaf j hj, layers_succ]
    rfl

/-! ## Byte layout and strict decoding -/

private theorem forsNode_length (hn : p.n ≤ 32) (sk : Bytes) (i z : Nat) (pk : Bytes)
    (a : Adrs) : (forsNode p sk i z pk a).length = p.n := by
  cases z with
  | zero => rw [forsNode]; exact F_length hn _ _ _
  | succ z => rw [forsNode]; exact H_length hn _ _ _

private theorem forsSign_length (hn : p.n ≤ 32) (md sk pk : Bytes) (a : Adrs) :
    (forsSign p md sk pk a).length = p.forsSigBytes := by
  unfold forsSign Params.forsSigBytes
  rw [Nat.mul_assoc]
  apply range_length
  intro i
  rw [List.length_append, forsSkGen, PRF_length hn, forsAuth,
    range_length _ _ (fun _ => forsNode_length hn _ _ _ _ _), Nat.add_mul, Nat.one_mul]

private theorem sk_roundtrip (sk prf pk root : Bytes)
    (hs : sk.length = p.n) (hf : prf.length = p.n) (hk : pk.length = p.n) :
    skParts p (encodeSk ⟨sk, prf, pk, root⟩) = ⟨sk, prf, pk, root⟩ := by
  simp only [skParts, encodeSk, List.append_assoc]
  rw [show 3 * p.n = p.n + p.n + p.n by omega, show 2 * p.n = p.n + p.n by omega,
    ← List.drop_drop, ← List.drop_drop, ← List.drop_drop, List.take_left' hs, List.drop_left' hs,
    List.take_left' hf, List.drop_left' hf, List.take_left' hk, List.drop_left' hk]

private theorem pk_roundtrip (pk root : Bytes) (hk : pk.length = p.n) (hr : root.length = p.n) :
    decodePk p (encodePk ⟨pk, root⟩) = some ⟨pk, root⟩ := by
  have h : (pk ++ root).length = p.pkBytes := by
    rw [List.length_append, hk, hr, Params.pkBytes, Nat.two_mul]
  simp only [decodePk, encodePk, h, ne_eq, not_true_eq_false, ↓reduceIte,
    List.take_left' hk, List.drop_left' hk]

private theorem sig_roundtrip (hp : p ∈ allParams) (r fors ht : Bytes)
    (hr : r.length = p.n) (hf : fors.length = p.forsSigBytes)
    (htl : ht.length = p.d * p.xmssSigBytes) :
    decodeSig p (encodeSig ⟨r, fors, ht⟩) = some ⟨r, fors, ht⟩ := by
  have h : (r ++ fors ++ ht).length = p.sigBytes := by
    rw [List.length_append, List.length_append, hr, hf, htl, (parameters hp).2.2.2.2]
  simp only [decodeSig, encodeSig, h, ne_eq, not_true_eq_false, ↓reduceIte]
  rw [List.append_assoc, ← List.drop_drop, List.take_left' hr, List.drop_left' hr,
    List.take_left' hf, List.drop_left' hf]

/-- Algorithms 18–20: verification accepts the encoded signature made with the
matching generated secret key, for each of the twelve rows of Table 2. -/
theorem signInternal_then_verifyInternal (p : Params) (hp : p ∈ allParams)
    (skSeed skPrf pkSeed optRand msg : Bytes) (hs : skSeed.length = p.n)
    (hf : skPrf.length = p.n) (hk : pkSeed.length = p.n) (_hr : optRand.length = p.n) :
    let keys := keyGenInternal p skSeed skPrf pkSeed
    verifyInternal p keys.2 msg (signInternal p keys.1 msg optRand) = true := by
  obtain ⟨hn, _, hleaf, htree, _⟩ := parameters hp
  dsimp only [keyGenInternal, signInternal, verifyInternal]
  rw [sk_roundtrip _ _ _ _ hs hf hk, pk_roundtrip _ _ hk (xmssNode_length hn _ _ _ _ _)]
  dsimp only
  rw [sig_roundtrip hp _ _ _ (PRFmsg_length hn _ _ _) (forsSign_length hn _ _ _ _)
    (htSign_length hn _ _ _ _ _)]
  dsimp only
  apply hypertree hp
  · unfold digestTree
    rw [htree]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · unfold digestLeaf
    rw [hleaf]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Algorithms 18, 22 and 24: for every allowed context, signing succeeds and the
returned signature verifies on the original message and context. -/
theorem sign_then_verify (p : Params) (hp : p ∈ allParams)
    (skSeed skPrf pkSeed optRand msg ctx : Bytes) (hs : skSeed.length = p.n)
    (hf : skPrf.length = p.n) (hk : pkSeed.length = p.n) (hr : optRand.length = p.n)
    (hc : ctx.length ≤ 255) :
    let keys := keyGenInternal p skSeed skPrf pkSeed
    ∃ sig, sign p keys.1 msg ctx optRand = some sig ∧ verify p keys.2 msg ctx sig = true := by
  dsimp only [sign, verify]
  simp only [ite_eq_right (show ¬ ctx.length > 255 from Nat.not_lt.mpr hc)]
  exact ⟨_, rfl, signInternal_then_verifyInternal p hp skSeed skPrf pkSeed optRand _ hs hf hk hr⟩

/-- Concrete SHAKE-128s instance with a nonempty message and context. -/
theorem shake_128s_sign_then_verify :
    let keys := keyGenInternal shake_128s (List.replicate 16 0) (List.replicate 16 1)
      (List.replicate 16 2)
    ∃ sig, sign shake_128s keys.1 [0x61, 0x62, 0x63] [0x01] (List.replicate 16 3) = some sig ∧
      verify shake_128s keys.2 [0x61, 0x62, 0x63] [0x01] sig = true :=
  sign_then_verify shake_128s (by decide) _ _ _ _ _ _ rfl rfl rfl rfl (by decide)

end Spec.Fips205
