import SlhDsaGateB.Lemmas

/-!
# SLH-DSA Gate B — Signing Correctness for All 12 FIPS 205 Parameter Sets

Proves sign_correct: for every shipped parameter set, every n-byte (SK.seed, SK.prf, PK.seed),
every message and every addrnd, the FIPS 205 signature produced by Spec.Fips205.signInternal
under the key pair of Spec.Fips205.keyGenInternal is accepted by Spec.Fips205.verifyInternal,
plus the pure slh_sign / slh_verify corollary sign_verify_correct.

Proof structure:
1. WOTS+ (wots_correct): chain composition (chain_chain) with every digit < w.
2. XMSS (xmss_correct): Merkle root reconstruction from the WOTS+ leaf and the
   authentication path (climb_correct).
3. FORS (fors_correct): per-tree Merkle reconstruction from the revealed secret leaf.
4. Hypertree (ht_correct): d-layer induction over the sign/verify folds (htSign_fold),
   with the top layer pinned to PK.root by tree-index arithmetic.
5. Encodings: skParts / decodePk / decodeSig round-trips on the exact lengths.

No hash-function assumptions are used: these are exact functional identities of the
executable specification.
-/

namespace SlhDsaGateB

open Spec.Fips205

/-! ## Parameter well-formedness -/

/-- Arithmetic facts about a FIPS 205 parameter set used by the correctness proof. -/
structure WF (p : Params) : Prop where
  n_le : p.n ≤ 32
  d_pos : 0 < p.d
  hp_eq : p.h / p.d = p.hp
  tree_bits : p.h - p.h / p.d = p.hp * (p.d - 1)
  sig_bytes : p.sigBytes = p.n + p.forsSigBytes + p.d * p.xmssSigBytes

theorem wf_sha2_128s : WF sha2_128s := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem wf_sha2_128f : WF sha2_128f := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem wf_sha2_192s : WF sha2_192s := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem wf_sha2_192f : WF sha2_192f := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem wf_sha2_256s : WF sha2_256s := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem wf_sha2_256f : WF sha2_256f := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem wf_shake_128s : WF shake_128s := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem wf_shake_128f : WF shake_128f := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem wf_shake_192s : WF shake_192s := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem wf_shake_192f : WF shake_192f := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem wf_shake_256s : WF shake_256s := ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem wf_shake_256f : WF shake_256f := ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Every shipped parameter set is well-formed. -/
theorem wf_all : ∀ p ∈ allParams, WF p := by
  intro p hp
  simp only [allParams, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
    | exact wf_sha2_128s | exact wf_sha2_128f | exact wf_sha2_192s | exact wf_sha2_192f
    | exact wf_sha2_256s | exact wf_sha2_256f | exact wf_shake_128s | exact wf_shake_128f
    | exact wf_shake_192s | exact wf_shake_192f | exact wf_shake_256s | exact wf_shake_256f

/-! ## Lengths of signing outputs -/

theorem wotsSign_length (p : Params) (hn : p.n ≤ 32) (msg skSeed pkSeed : Bytes) (adrs : Adrs) :
    (wotsSign p msg skSeed pkSeed adrs).length = p.len * p.n := by
  unfold wotsSign
  exact length_flatMap_range _ _ _ fun i _ =>
    chain_length p hn _ (wotsSk_length p hn _ _ _ _) _ _ _ _

theorem wotsPkGen_length (p : Params) (hn : p.n ≤ 32) (skSeed pkSeed : Bytes) (adrs : Adrs) :
    (wotsPkGen p skSeed pkSeed adrs).length = p.n := T_length p hn _ _ _

theorem xmssNode_length (p : Params) (hn : p.n ≤ 32) (skSeed : Bytes) (z : Nat) :
    ∀ (i : Nat) (pkSeed : Bytes) (adrs : Adrs), (xmssNode p skSeed i z pkSeed adrs).length = p.n := by
  induction z with
  | zero => intro i pkSeed adrs; exact wotsPkGen_length p hn _ _ _
  | succ z _ => intro i pkSeed adrs; exact H_length p hn _ _ _

theorem xmssAuth_length (p : Params) (hn : p.n ≤ 32) (skSeed : Bytes) (idx : Nat) (pkSeed : Bytes)
    (adrs : Adrs) : (xmssAuth p skSeed idx pkSeed adrs).length = p.hp * p.n :=
  length_flatMap_range _ _ _ fun _ _ => xmssNode_length p hn _ _ _ _ _

theorem xmssSign_length (p : Params) (hn : p.n ≤ 32) (msg skSeed : Bytes) (idx : Nat)
    (pkSeed : Bytes) (adrs : Adrs) : (xmssSign p msg skSeed idx pkSeed adrs).length = p.xmssSigBytes := by
  unfold xmssSign Params.xmssSigBytes
  rw [List.length_append, wotsSign_length p hn, xmssAuth_length p hn, Nat.add_mul]

theorem forsNode_length (p : Params) (hn : p.n ≤ 32) (skSeed : Bytes) (z : Nat) :
    ∀ (i : Nat) (pkSeed : Bytes) (adrs : Adrs), (forsNode p skSeed i z pkSeed adrs).length = p.n := by
  induction z with
  | zero => intro i pkSeed adrs; exact F_length p hn _ _ _
  | succ z _ => intro i pkSeed adrs; exact H_length p hn _ _ _

theorem forsSkGen_length (p : Params) (hn : p.n ≤ 32) (skSeed pkSeed : Bytes) (adrs : Adrs)
    (idx : Nat) : (forsSkGen p skSeed pkSeed adrs idx).length = p.n := PRF_length p hn _ _ _

theorem forsAuth_length (p : Params) (hn : p.n ≤ 32) (skSeed : Bytes) (i idx : Nat) (pkSeed : Bytes)
    (adrs : Adrs) : (forsAuth p skSeed i idx pkSeed adrs).length = p.a * p.n :=
  length_flatMap_range _ _ _ fun _ _ => forsNode_length p hn _ _ _ _ _

theorem forsSign_length (p : Params) (hn : p.n ≤ 32) (md skSeed pkSeed : Bytes) (adrs : Adrs) :
    (forsSign p md skSeed pkSeed adrs).length = p.forsSigBytes := by
  unfold forsSign Params.forsSigBytes
  rw [length_flatMap_range p.k ((1 + p.a) * p.n) _ fun i _ => by
    rw [List.length_append, forsSkGen_length p hn, forsAuth_length p hn, Nat.add_mul, Nat.one_mul]]
  rw [Nat.mul_assoc]

/-! ## WOTS+ correctness -/

theorem wotsSign_block (p : Params) (hn : p.n ≤ 32) (msg skSeed pkSeed : Bytes) (adrs : Adrs)
    (i : Nat) (hi : i < p.len) :
    block p (wotsSign p msg skSeed pkSeed adrs) i =
      chain p (wotsSk p skSeed pkSeed adrs i) 0 (wotsDigits p msg)[i]! pkSeed { adrs with word2 := i } := by
  unfold wotsSign
  exact block_flatMap_range p p.len _
    (fun j _ => chain_length p hn _ (wotsSk_length p hn _ _ _ _) _ _ _ _) i hi

/-- WOTS+ correctness: recomputing the public key from a WOTS+ signature yields wots_pkGen. -/
theorem wots_correct (p : Params) (hn : p.n ≤ 32) (msg skSeed pkSeed : Bytes) (adrs : Adrs) :
    wotsPkFromSig p (wotsSign p msg skSeed pkSeed adrs) msg pkSeed adrs =
      wotsPkGen p skSeed pkSeed adrs := by
  have hl : ((List.range p.len).flatMap fun i =>
      chain p (block p (wotsSign p msg skSeed pkSeed adrs) i) (wotsDigits p msg)[i]!
        (p.w - 1 - (wotsDigits p msg)[i]!) pkSeed { adrs with word2 := i }) =
      ((List.range p.len).flatMap fun i =>
        chain p (wotsSk p skSeed pkSeed adrs i) 0 (p.w - 1) pkSeed { adrs with word2 := i }) := by
    apply flatMap_range_congr
    intro i hi
    rw [wotsSign_block p hn msg skSeed pkSeed adrs i hi]
    have hc := chain_chain p (wotsSk p skSeed pkSeed adrs i) 0 (wotsDigits p msg)[i]!
      (p.w - 1 - (wotsDigits p msg)[i]!) pkSeed { adrs with word2 := i }
    rw [Nat.zero_add] at hc
    have := wotsDigits_lt p msg i
    rw [hc, show (wotsDigits p msg)[i]! + (p.w - 1 - (wotsDigits p msg)[i]!) = p.w - 1 by omega]
  exact congrArg (T p pkSeed (wotsPkAdrs adrs)) hl

/-! ## XMSS correctness -/

/-- XMSS correctness: xmss_pkFromSig of xmss_sign recovers the XMSS root xmss_node(0, h'). -/
theorem xmss_correct (p : Params) (hn : p.n ≤ 32) (msg skSeed : Bytes) (idx : Nat) (pkSeed : Bytes)
    (adrs : Adrs) (hidx : idx < 2 ^ p.hp) :
    xmssPkFromSig p idx (xmssSign p msg skSeed idx pkSeed adrs) msg pkSeed adrs =
      xmssNode p skSeed 0 p.hp pkSeed adrs := by
  unfold xmssPkFromSig xmssSign
  try simp only
  rw [List.take_left' (wotsSign_length p hn _ _ _ _), List.drop_left' (wotsSign_length p hn _ _ _ _),
    List.take_of_length_le (Nat.le_of_eq (xmssAuth_length p hn _ _ _ _))]
  rw [show { adrs.setTypeAndClear WOTS_HASH with keypair := idx } = wotsLeafAdrs adrs idx from rfl,
    wots_correct p hn]
  have h0 : 0 * 2 ^ p.hp + idx = idx := by simp
  have key := climb_correct p (fun z t => xmssNode p skSeed t z pkSeed adrs) pkSeed
    (adrs.setTypeAndClear TREE) (fun z t => rfl) p.hp 0 idx hidx (xmssAuth p skSeed idx pkSeed adrs)
    (fun j hj => by
      rw [h0]
      exact block_flatMap_range p p.hp _ (fun _ _ => xmssNode_length p hn _ _ _ _ _) j hj)
  rw [h0] at key
  exact key

/-! ## FORS correctness -/

theorem fors_tree_index (i idx a j : Nat) (hj : j < a) :
    i * 2 ^ (a - j) + sibling (idx / 2 ^ j) = sibling ((i * 2 ^ a + idx) / 2 ^ j) := by
  have hp : 2 ^ a = 2 ^ (a - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
  rw [hp, show i * (2 ^ (a - j) * 2 ^ j) + idx = idx + (i * 2 ^ (a - j)) * 2 ^ j by
      rw [Nat.mul_assoc]; omega,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
  have he : 2 ^ (a - j) = 2 * 2 ^ (a - j - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  rw [he]
  unfold sibling
  generalize idx / 2 ^ j = q
  generalize hcdef : i * (2 * 2 ^ (a - j - 1)) = c
  have hc : c % 2 = 0 := by rw [← hcdef, Nat.mul_left_comm]; exact Nat.mul_mod_right 2 _
  by_cases hq : q % 2 = 0
  · have : (q + c) % 2 = 0 := by omega
    simp only [hq, this, ↓reduceIte]; omega
  · have : ¬ (q + c) % 2 = 0 := by omega
    simp only [hq, this, ↓reduceIte]; omega

theorem forsSign_tree (p : Params) (hn : p.n ≤ 32) (md skSeed pkSeed : Bytes) (adrs : Adrs)
    (i : Nat) (hi : i < p.k) :
    ((forsSign p md skSeed pkSeed adrs).drop (i * ((1 + p.a) * p.n))).take ((1 + p.a) * p.n) =
      forsSkGen p skSeed pkSeed adrs (i * 2 ^ p.a + (base2b md p.a p.k)[i]!) ++
        forsAuth p skSeed i (base2b md p.a p.k)[i]! pkSeed adrs := by
  unfold forsSign
  exact slice_flatMap_range p.k ((1 + p.a) * p.n) _ (fun j _ => by
    rw [List.length_append, forsSkGen_length p hn, forsAuth_length p hn, Nat.add_mul, Nat.one_mul]) i hi

/-- FORS correctness: fors_pkFromSig of fors_sign equals the FORS public key built from the
k FORS tree roots. -/
theorem fors_correct (p : Params) (hn : p.n ≤ 32) (md skSeed pkSeed : Bytes) (adrs : Adrs) :
    forsPkFromSig p (forsSign p md skSeed pkSeed adrs) md pkSeed adrs = forsPkGen p skSeed pkSeed adrs := by
  unfold forsPkFromSig forsPkGen
  try simp only
  refine congrArg (T p pkSeed { adrs.setTypeAndClear FORS_ROOTS with keypair := adrs.keypair }) ?_
  apply flatMap_range_congr
  intro i hi
  have ht := forsSign_tree p hn md skSeed pkSeed adrs i hi
  generalize hS : forsSign p md skSeed pkSeed adrs = S at ht
  generalize hI : (base2b md p.a p.k)[i]! = idx at ht
  have hidx : idx < 2 ^ p.a := hI ▸ getElem!_lt _ _ (Nat.two_pow_pos _) (base2b_lt _ _ _) i
  have hlenSk := forsSkGen_length p hn skSeed pkSeed adrs (i * 2 ^ p.a + idx)
  have hlenA := forsAuth_length p hn skSeed i idx pkSeed adrs
  -- the secret leaf value
  have hsk : block p S (i * (p.a + 1)) = forsSkGen p skSeed pkSeed adrs (i * 2 ^ p.a + idx) := by
    unfold block
    have e : i * (p.a + 1) * p.n = i * ((1 + p.a) * p.n) := by
      rw [Nat.add_comm p.a 1, Nat.mul_assoc]
    have hle : p.n ≤ (1 + p.a) * p.n := by rw [Nat.add_mul, Nat.one_mul]; omega
    have tp : ∀ l : Bytes, l.take p.n = (l.take ((1 + p.a) * p.n)).take p.n := by
      intro l; rw [List.take_take, Nat.min_eq_left hle]
    rw [e, tp, ht]
    exact List.take_left' hlenSk
  -- the authentication path
  have hauth : (S.drop ((i * (p.a + 1) + 1) * p.n)).take (p.a * p.n) = forsAuth p skSeed i idx pkSeed adrs := by
    have e : (i * (p.a + 1) + 1) * p.n = i * ((1 + p.a) * p.n) + p.n := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm p.a 1, Nat.mul_assoc]
    rw [e, ← List.drop_drop]
    have e2 : p.a * p.n = (1 + p.a) * p.n - p.n := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [e2, ← List.drop_take, ht, List.drop_left' hlenSk]
  rw [hsk, hauth]
  have key := climb_correct p (fun z t => forsNode p skSeed t z pkSeed adrs) pkSeed adrs
    (fun z t => rfl) p.a i idx hidx (forsAuth p skSeed i idx pkSeed adrs)
    (fun j hj => by
      unfold forsAuth
      rw [block_flatMap_range p p.a _ (fun _ _ => forsNode_length p hn _ _ _ _ _) j hj,
        fors_tree_index i idx p.a j hj])
  exact key

/-! ## Hypertree correctness -/

/-- The verification step of Spec.Fips205.htVerify, with projections in place of the match. -/
def vstep (p : Params) (sig pkSeed : Bytes) (st : Bytes × Nat × Nat) (j : Nat) : Bytes × Nat × Nat :=
  (xmssPkFromSig p st.2.2 ((sig.drop (j * p.xmssSigBytes)).take p.xmssSigBytes) st.1 pkSeed
      { Adrs.zero with layer := j, tree := st.2.1 },
    st.2.1 >>> p.hp, st.2.1 % 2 ^ p.hp)

theorem htVerify_eq (p : Params) (msg sig pkSeed : Bytes) (idxTree idxLeaf : Nat) (pkRoot : Bytes) :
    htVerify p msg sig pkSeed idxTree idxLeaf pkRoot =
      (((List.range p.d).foldl (vstep p sig pkSeed) (msg, idxTree, idxLeaf)).1 == pkRoot) := rfl

/-- d-layer induction: after m layers, the signer's accumulated signature has m XMSS
signatures, the verifier (on any extension of it) reproduces the signer's state, and the
tree/leaf indices follow the FIPS 205 index schedule. -/
theorem htSign_fold (p : Params) (hn : p.n ≤ 32) (msg skSeed pkSeed : Bytes) (idxTree idxLeaf : Nat)
    (hleaf : idxLeaf < 2 ^ p.hp) (m : Nat) :
    let st := (List.range m).foldl (htStep p skSeed pkSeed) ([], msg, idxTree, idxLeaf)
    st.1.length = m * p.xmssSigBytes ∧
    (∀ rest, (List.range m).foldl (vstep p (st.1 ++ rest) pkSeed) (msg, idxTree, idxLeaf) = st.2) ∧
    st.2.2.1 = idxTree / 2 ^ (p.hp * m) ∧ st.2.2.2 < 2 ^ p.hp := by
  induction m with
  | zero => simp [hleaf]
  | succ m ih =>
    obtain ⟨hl, hv, ht, hlf⟩ := ih
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize hst : (List.range m).foldl (htStep p skSeed pkSeed) ([], msg, idxTree, idxLeaf) = st
      at hl hv ht hlf
    have hs := xmssSign_length p hn st.2.1 skSeed st.2.2.2 pkSeed
      { Adrs.zero with layer := m, tree := st.2.2.1 }
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [htStep, List.length_append, hl, hs, Nat.succ_mul]
    · intro rest
      simp only [htStep, List.append_assoc]
      rw [hv]
      simp only [vstep]
      rw [List.drop_left' hl, List.take_left' hs]
    · simp only [htStep, ht, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add,
        Nat.mul_succ]
    · simp only [htStep]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Hypertree correctness: verifying an ht_sign signature reaches the top-layer XMSS root
xmss_node(0, h') of layer d - 1, tree 0 (i.e. PK.root). -/
theorem ht_correct (p : Params) (hn : p.n ≤ 32) (hd : 0 < p.d) (msg skSeed pkSeed : Bytes)
    (idxTree idxLeaf : Nat) (htree : idxTree < 2 ^ (p.hp * (p.d - 1))) (hleaf : idxLeaf < 2 ^ p.hp) :
    htVerify p msg (htSign p msg skSeed pkSeed idxTree idxLeaf) pkSeed idxTree idxLeaf
      (xmssNode p skSeed 0 p.hp pkSeed { Adrs.zero with layer := p.d - 1 }) = true := by
  rw [htVerify_eq]
  unfold htSign
  obtain ⟨m, hm⟩ : ∃ m, p.d = m + 1 := ⟨p.d - 1, by omega⟩
  rw [hm] at htree ⊢
  simp only [Nat.add_sub_cancel] at htree ⊢
  obtain ⟨hl, hv, ht, hlf⟩ := htSign_fold p hn msg skSeed pkSeed idxTree idxLeaf hleaf m
  simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize hst : (List.range m).foldl (htStep p skSeed pkSeed) ([], msg, idxTree, idxLeaf) = st
    at hl hv ht hlf
  have hs := xmssSign_length p hn st.2.1 skSeed st.2.2.2 pkSeed
    { Adrs.zero with layer := m, tree := st.2.2.1 }
  simp only [htStep]
  rw [hv]
  simp only [vstep]
  rw [List.drop_left' hl, List.take_of_length_le (Nat.le_of_eq hs), xmss_correct p hn _ _ _ _ _ hlf,
    ht, Nat.div_eq_of_lt htree]
  exact beq_self_eq_true _

/-! ## Encoding round-trips -/

theorem skParts_encodeSk (p : Params) (sk : SecretKey) (h1 : sk.skSeed.length = p.n)
    (h2 : sk.skPrf.length = p.n) (h3 : sk.pkSeed.length = p.n) :
    skParts p (encodeSk sk) = sk := by
  obtain ⟨a, b, c, d⟩ := sk
  simp only at h1 h2 h3
  simp only [skParts, encodeSk, List.append_assoc]
  rw [show 2 * p.n = p.n + p.n by omega, show 3 * p.n = p.n + p.n + p.n by omega]
  simp only [← List.drop_drop]
  simp only [List.take_left' h1, List.drop_left' h1, List.take_left' h2, List.drop_left' h2,
    List.take_left' h3, List.drop_left' h3]

theorem decodeSk_encodeSk (p : Params) (sk : SecretKey) (h1 : sk.skSeed.length = p.n)
    (h2 : sk.skPrf.length = p.n) (h3 : sk.pkSeed.length = p.n) (h4 : sk.pkRoot.length = p.n) :
    decodeSk p (encodeSk sk) = some sk := by
  unfold decodeSk
  have : (encodeSk sk).length = p.skBytes := by
    simp only [encodeSk, List.length_append, h1, h2, h3, h4, Params.skBytes]; omega
  split
  · omega
  · rw [skParts_encodeSk p sk h1 h2 h3]

theorem decodePk_encodePk (p : Params) (pk : PublicKey) (h1 : pk.pkSeed.length = p.n)
    (h2 : pk.pkRoot.length = p.n) : decodePk p (encodePk pk) = some pk := by
  unfold decodePk encodePk
  have : (pk.pkSeed ++ pk.pkRoot).length = p.pkBytes := by
    simp only [List.length_append, h1, h2, Params.pkBytes]; omega
  split
  · omega
  · rw [List.take_left' h1, List.drop_left' h1]

theorem decodeSig_encodeSig (p : Params) (sig : Signature) (h1 : sig.randomizer.length = p.n)
    (h2 : sig.forsSig.length = p.forsSigBytes)
    (h3 : (encodeSig sig).length = p.sigBytes) : decodeSig p (encodeSig sig) = some sig := by
  unfold decodeSig
  split
  · omega
  obtain ⟨r, f, s⟩ := sig
  simp only at h1 h2
  simp only [encodeSig, List.append_assoc]
  rw [List.take_left' h1, List.drop_left' h1, List.take_left' h2,
    show p.n + p.forsSigBytes = r.length + f.length by omega, ← List.drop_drop,
    List.drop_left' rfl, List.drop_left' rfl]

/-! ## Signing correctness -/

theorem digestTree_lt (p : Params) (hw : WF p) (digest : Bytes) :
    digestTree p digest < 2 ^ (p.hp * (p.d - 1)) := by
  unfold digestTree; rw [← hw.tree_bits]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem digestLeaf_lt (p : Params) (hw : WF p) (digest : Bytes) :
    digestLeaf p digest < 2 ^ p.hp := by
  unfold digestLeaf; rw [← hw.hp_eq]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Signing correctness for any well-formed parameter set. -/
theorem sign_correct_of_wf (p : Params) (hw : WF p) (skSeed skPrf pkSeed msg optRand : Bytes)
    (h1 : skSeed.length = p.n) (h2 : skPrf.length = p.n) (h3 : pkSeed.length = p.n) :
    verifyInternal p (keyGenInternal p skSeed skPrf pkSeed).2 msg
      (signInternal p (keyGenInternal p skSeed skPrf pkSeed).1 msg optRand) = true := by
  have hn := hw.n_le
  generalize hroot : xmssNode p skSeed 0 p.hp pkSeed { Adrs.zero with layer := p.d - 1 } = pkRoot
  have h4 : pkRoot.length = p.n := hroot ▸ xmssNode_length p hn _ _ _ _ _
  simp only [keyGenInternal, hroot]
  unfold signInternal
  rw [skParts_encodeSk p _ h1 h2 h3]
  simp only
  generalize hr : PRFmsg p skPrf optRand msg = r
  have hrl : r.length = p.n := hr ▸ PRFmsg_length p hn _ _ _
  generalize hdig : Hmsg p r pkSeed pkRoot msg = digest
  generalize hadrs : { { Adrs.zero with tree := digestTree p digest }.setTypeAndClear FORS_TREE with
    keypair := digestLeaf p digest } = adrs
  generalize hsf : forsSign p (digest.take p.mdBytes) skSeed pkSeed adrs = sigFors
  have hsfl : sigFors.length = p.forsSigBytes := hsf ▸ forsSign_length p hn _ _ _ _
  generalize hpf : forsPkFromSig p sigFors (digest.take p.mdBytes) pkSeed adrs = pkFors
  generalize hsh : htSign p pkFors skSeed pkSeed (digestTree p digest) (digestLeaf p digest) = sigHt
  have hshl : sigHt.length = p.d * p.xmssSigBytes := by
    have := (htSign_fold p hn pkFors skSeed pkSeed (digestTree p digest) (digestLeaf p digest)
      (digestLeaf_lt p hw digest) p.d).1
    rw [← hsh]; exact this
  unfold verifyInternal
  rw [decodePk_encodePk p _ h3 h4, decodeSig_encodeSig p _ hrl hsfl (by
    simp only [encodeSig, List.length_append, hrl, hsfl, hshl, hw.sig_bytes])]
  simp only [hdig, hadrs, hpf]
  rw [← hsh, ← hroot]
  exact ht_correct p hn hw.d_pos _ _ _ _ _ (digestTree_lt p hw digest) (digestLeaf_lt p hw digest)

/-- **sign_correct**: for every one of the 12 shipped FIPS 205 parameter sets, every
n-byte SK.seed, SK.prf, PK.seed, every message M and every addrnd, the signature from
signInternal under the keyGenInternal key pair verifies under verifyInternal. -/
theorem sign_correct (p : Params) (hp : p ∈ allParams) (skSeed skPrf pkSeed msg optRand : Bytes)
    (h1 : skSeed.length = p.n) (h2 : skPrf.length = p.n) (h3 : pkSeed.length = p.n) :
    verifyInternal p (keyGenInternal p skSeed skPrf pkSeed).2 msg
      (signInternal p (keyGenInternal p skSeed skPrf pkSeed).1 msg optRand) = true :=
  sign_correct_of_wf p (wf_all p hp) skSeed skPrf pkSeed msg optRand h1 h2 h3

/-- Deterministic signing (addrnd = PK.seed) is correct for all 12 parameter sets. -/
theorem sign_det_correct (p : Params) (hp : p ∈ allParams) (skSeed skPrf pkSeed msg : Bytes)
    (h1 : skSeed.length = p.n) (h2 : skPrf.length = p.n) (h3 : pkSeed.length = p.n) :
    verifyInternal p (keyGenInternal p skSeed skPrf pkSeed).2 msg
      (signInternalDet p (keyGenInternal p skSeed skPrf pkSeed).1 msg) = true :=
  sign_correct p hp skSeed skPrf pkSeed msg _ h1 h2 h3

/-- Pure slh_sign / slh_verify corollary: slh_sign succeeds exactly when ctx has at most 255
bytes, and every signature it returns verifies with the same message and context. -/
theorem sign_verify_correct (p : Params) (hp : p ∈ allParams)
    (skSeed skPrf pkSeed msg ctx optRand : Bytes)
    (h1 : skSeed.length = p.n) (h2 : skPrf.length = p.n) (h3 : pkSeed.length = p.n) :
    ((sign p (keyGenInternal p skSeed skPrf pkSeed).1 msg ctx optRand).isSome = true ↔
      ctx.length ≤ 255) ∧
    ∀ sig, sign p (keyGenInternal p skSeed skPrf pkSeed).1 msg ctx optRand = some sig →
      verify p (keyGenInternal p skSeed skPrf pkSeed).2 msg ctx sig = true := by
  constructor
  · unfold sign; split <;> simp <;> omega
  · intro sig hs
    unfold sign at hs
    split at hs
    · cases hs
    · cases hs
      unfold verify
      split
      · omega
      exact sign_correct p hp skSeed skPrf pkSeed _ optRand h1 h2 h3

/-- sign_correct instantiated for each of the 12 shipped parameter sets by name. -/
theorem sign_correct_all12 (skSeed skPrf pkSeed msg optRand : Bytes) :
    ∀ p ∈ allParams, skSeed.length = p.n → skPrf.length = p.n → pkSeed.length = p.n →
      verifyInternal p (keyGenInternal p skSeed skPrf pkSeed).2 msg
        (signInternal p (keyGenInternal p skSeed skPrf pkSeed).1 msg optRand) = true :=
  fun p hp h1 h2 h3 => sign_correct p hp skSeed skPrf pkSeed msg optRand h1 h2 h3

end SlhDsaGateB
