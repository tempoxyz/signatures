import SlhDsaGateA.Params

/-!
# SLH-DSA Gate A — Strict Canonical Public Key & Signature Decoding

Exact byte-level public key (`PK.seed || PK.root`) and signature
(`R || SIG_FORS || SIG_HT`) decoders matching `slh-dsa/src/signature_encoding.rs`,
`verifying_key.rs`, `fors.rs`, `hypertree.rs`, `xmss.rs`, and `wots.rs`.

Proves `decode_pk_strict` and `decode_sig_strict` (exact length guard, round-trip
bijectivity, and canonical injectivity) plus non-vacuity witnesses across all 12
FIPS 205 parameter sets.
-/

namespace SlhDsaGateA

abbrev Bytes := List UInt8

/-! ## Exact Fixed-Size Chunking & Flattening Bijection -/

def chunkExact (count size : Nat) (bs : Bytes) : Option (List Bytes) :=
  match count with
  | 0 => if bs.isEmpty then some [] else none
  | c + 1 =>
    if bs.length < size then none
    else
      match chunkExact c size (bs.drop size) with
      | none => none
      | some rest => some (bs.take size :: rest)

theorem chunkExact_length_iff (count size : Nat) (bs : Bytes) :
    (chunkExact count size bs).isSome = true ↔ bs.length = count * size := by
  induction count generalizing bs with
  | zero =>
    unfold chunkExact
    cases bs with
    | nil => simp
    | cons _ _ => simp
  | succ c ih =>
    unfold chunkExact
    by_cases hlt : bs.length < size
    · simp only [hlt, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      rw [Nat.succ_mul]; omega
    · simp only [hlt, ↓reduceIte]
      have hsub := ih (bs.drop size)
      cases hrec : chunkExact c size (bs.drop size) with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
        rw [hrec] at hsub
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at hsub
        rw [List.length_drop] at hsub
        rw [Nat.succ_mul]; omega
      | some rest =>
        simp only [Option.isSome_some, true_iff]
        rw [hrec] at hsub
        simp only [Option.isSome_some, true_iff, List.length_drop] at hsub
        rw [Nat.succ_mul]; omega

theorem chunkExact_some_props (count size : Nat) (bs : Bytes) (chunks : List Bytes)
    (h : chunkExact count size bs = some chunks) :
    bs.length = count * size ∧ chunks.length = count ∧
    (∀ c ∈ chunks, c.length = size) ∧ chunks.flatten = bs := by
  induction count generalizing bs chunks with
  | zero =>
    unfold chunkExact at h
    cases bs with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h
      subst h; exact ⟨by simp, rfl, (fun _ hm => by cases hm), rfl⟩
    | cons _ _ => simp at h
  | succ c ih =>
    unfold chunkExact at h
    by_cases hlt : bs.length < size
    · simp [hlt] at h
    · simp only [hlt, ↓reduceIte] at h
      cases hrec : chunkExact c size (bs.drop size) with
      | none => rw [hrec] at h; cases h
      | some rest =>
        rw [hrec] at h; injection h with hch; subst hch
        have ⟨hlen, hclen, hall, hflat⟩ := ih (bs.drop size) rest hrec
        rw [List.length_drop] at hlen
        refine ⟨by rw [Nat.succ_mul]; omega, by simp [hclen], ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · rw [List.length_take]; omega
          · exact hall x hmem
        · simp only [List.flatten_cons, hflat, List.take_append_drop]

theorem chunkExact_flatten (count size : Nat) (chunks : List Bytes)
    (hlen : chunks.length = count) (hall : ∀ c ∈ chunks, c.length = size) :
    chunkExact count size chunks.flatten = some chunks := by
  induction count generalizing chunks with
  | zero =>
    cases chunks with
    | nil => rfl
    | cons _ _ => simp at hlen
  | succ c ih =>
    cases chunks with
    | nil => simp at hlen
    | cons hd tl =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hhd : hd.length = size := hall hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, x.length = size := fun x hx => hall x (List.mem_cons_of_mem _ hx)
      unfold chunkExact
      have hnotlt : ¬ (hd ++ tl.flatten).length < size := by simp [hhd]
      simp only [List.flatten_cons, hnotlt, ↓reduceIte]
      have htake : (hd ++ tl.flatten).take size = hd := by
        rw [← hhd, List.take_left]
      have hdrop : (hd ++ tl.flatten).drop size = tl.flatten := by
        rw [← hhd, List.drop_left]
      rw [hdrop, ih tl hlen htl, htake]

theorem flatten_length_of_eq (size : Nat) (chunks : List Bytes)
    (hall : ∀ c ∈ chunks, c.length = size) :
    chunks.flatten.length = chunks.length * size := by
  induction chunks with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    rw [hall hd (List.mem_cons_self ..), ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
    omega

/-! ## Public Key Decoding (`PK.seed || PK.root`) -/

structure VerifyingKey (p : Params) where
  pkSeed : Bytes
  pkRoot : Bytes
  pkSeed_len : pkSeed.length = p.n
  pkRoot_len : pkRoot.length = p.n
deriving DecidableEq, Repr

def encodePk (p : Params) (vk : VerifyingKey p) : Bytes :=
  vk.pkSeed ++ vk.pkRoot

theorem encodePk_length (p : Params) (vk : VerifyingKey p) :
    (encodePk p vk).length = p.pkBytes := by
  unfold encodePk Params.pkBytes
  rw [List.length_append, vk.pkSeed_len, vk.pkRoot_len]; omega

def decodePk (p : Params) (bs : Bytes) : Option (VerifyingKey p) :=
  if h : bs.length = p.pkBytes then
    let seed := bs.take p.n
    let root := bs.drop p.n
    have hseed : seed.length = p.n := by
      simp only [seed, List.length_take]; unfold Params.pkBytes at h; omega
    have hroot : root.length = p.n := by
      simp only [root, List.length_drop]; unfold Params.pkBytes at h; omega
    some { pkSeed := seed, pkRoot := root, pkSeed_len := hseed, pkRoot_len := hroot }
  else none

theorem encodePk_decodePk (p : Params) (bs : Bytes) (vk : VerifyingKey p)
    (h : decodePk p bs = some vk) : encodePk p vk = bs := by
  unfold decodePk at h
  split at h
  · injection h with hvk; subst hvk
    simp only [encodePk, List.take_append_drop]
  · cases h

theorem decodePk_encodePk (p : Params) (vk : VerifyingKey p) :
    decodePk p (encodePk p vk) = some vk := by
  unfold decodePk
  have hlen : (encodePk p vk).length = p.pkBytes := encodePk_length p vk
  simp only [hlen, ↓reduceDIte, Option.some.injEq]
  cases vk with
  | mk seed root hseed hroot =>
    simp only [encodePk]
    have ht : (seed ++ root).take p.n = seed := by rw [← hseed, List.take_left]
    have hd : (seed ++ root).drop p.n = root := by rw [← hseed, List.drop_left]
    simp [ht, hd]

/-! ## Signature Component Structures & Exact Byte Decoders -/

structure ForsMtSig (p : Params) where
  sk : Bytes
  auth : List Bytes
  sk_len : sk.length = p.n
  auth_len : auth.length = p.a
  auth_elem_len : ∀ x ∈ auth, x.length = p.n
deriving DecidableEq, Repr

def encodeForsMtSig (p : Params) (mt : ForsMtSig p) : Bytes :=
  mt.sk ++ mt.auth.flatten

theorem encodeForsMtSig_length (p : Params) (mt : ForsMtSig p) :
    (encodeForsMtSig p mt).length = p.forsMtSigBytes := by
  unfold encodeForsMtSig Params.forsMtSigBytes
  rw [List.length_append, mt.sk_len, flatten_length_of_eq p.n mt.auth mt.auth_elem_len, mt.auth_len, Nat.add_mul, Nat.one_mul]

def decodeForsMtSig (p : Params) (bs : Bytes) : Option (ForsMtSig p) :=
  if h : bs.length = p.forsMtSigBytes then
    let sk := bs.take p.n
    match hch : chunkExact p.a p.n (bs.drop p.n) with
    | none => none
    | some auth =>
      have hsk : sk.length = p.n := by
        simp only [sk, List.length_take]
        have : p.n ≤ p.forsMtSigBytes := by unfold Params.forsMtSigBytes; rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      have hp := chunkExact_some_props p.a p.n (bs.drop p.n) auth hch
      some { sk := sk, auth := auth, sk_len := hsk, auth_len := hp.2.1, auth_elem_len := hp.2.2.1 }
  else none

theorem encodeForsMtSig_decodeForsMtSig (p : Params) (bs : Bytes) (mt : ForsMtSig p)
    (h : decodeForsMtSig p bs = some mt) : encodeForsMtSig p mt = bs := by
  unfold decodeForsMtSig at h
  split at h
  · split at h
    · cases h
    · rename_i auth hch
      injection h with hmt; subst hmt
      have hp := chunkExact_some_props p.a p.n (bs.drop p.n) auth hch
      simp only [encodeForsMtSig, hp.2.2.2, List.take_append_drop]
  · cases h

theorem decodeForsMtSig_encodeForsMtSig (p : Params) (mt : ForsMtSig p) :
    decodeForsMtSig p (encodeForsMtSig p mt) = some mt := by
  unfold decodeForsMtSig
  have hlen := encodeForsMtSig_length p mt
  simp only [hlen, ↓reduceDIte]
  cases mt with
  | mk sk auth hsk hauth hall =>
    have ht : (encodeForsMtSig p ⟨sk, auth, hsk, hauth, hall⟩).take p.n = sk := by
      unfold encodeForsMtSig; rw [← hsk, List.take_left]
    have hd : (encodeForsMtSig p ⟨sk, auth, hsk, hauth, hall⟩).drop p.n = auth.flatten := by
      unfold encodeForsMtSig; rw [← hsk, List.drop_left]
    have hch_eq : chunkExact p.a p.n ((encodeForsMtSig p ⟨sk, auth, hsk, hauth, hall⟩).drop p.n) = some auth := by
      rw [hd]; exact chunkExact_flatten p.a p.n auth hauth hall
    split
    · rename_i heq; rw [hch_eq] at heq; cases heq
    · rename_i auth' heq; rw [hch_eq] at heq; injection heq with h; subst h; simp [ht]

structure ForsSignature (p : Params) where
  trees : List (ForsMtSig p)
  trees_len : trees.length = p.k
deriving DecidableEq, Repr

def encodeForsSig (p : Params) (fs : ForsSignature p) : Bytes :=
  (fs.trees.map (encodeForsMtSig p)).flatten

theorem encodeForsSig_length (p : Params) (fs : ForsSignature p) :
    (encodeForsSig p fs).length = p.forsSigBytes := by
  unfold encodeForsSig Params.forsSigBytes
  rw [flatten_length_of_eq p.forsMtSigBytes (fs.trees.map (encodeForsMtSig p)), List.length_map, fs.trees_len]
  intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨mt, _, rfl⟩; exact encodeForsMtSig_length p mt

private def mapOption {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, mapOption f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

private theorem mapOption_length {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (h : mapOption f xs = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil => simp [mapOption] at h; subst h; rfl
  | cons x rest ih =>
    unfold mapOption at h
    cases hf : f x <;> cases hr : mapOption f rest <;> simp [hf, hr] at h
    subst h; simp [ih _ hr]

private theorem mapOption_map_left_inv {α β : Type} (dec : β → Option α) (enc : α → β)
    (hinv : ∀ a, dec (enc a) = some a) (xs : List α) :
    mapOption dec (xs.map enc) = some xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [mapOption, hinv a, ih]

private theorem mapOption_map_right_inv {α β : Type} (dec : β → Option α) (enc : α → β)
    (hinv : ∀ b a, dec b = some a → enc a = b) (bs : List β) (as : List α)
    (h : mapOption dec bs = some as) : as.map enc = bs := by
  induction bs generalizing as with
  | nil => simp [mapOption] at h; subst h; rfl
  | cons b rest ih =>
    unfold mapOption at h
    cases hd : dec b <;> cases hr : mapOption dec rest <;> simp [hd, hr] at h
    subst h; simp [hinv b _ hd, ih _ hr]

def decodeForsSig (p : Params) (bs : Bytes) : Option (ForsSignature p) :=
  match hch : chunkExact p.k p.forsMtSigBytes bs with
  | none => none
  | some chunks =>
    match hm : mapOption (decodeForsMtSig p) chunks with
    | none => none
    | some trees =>
      have hp := chunkExact_some_props p.k p.forsMtSigBytes bs chunks hch
      have htl : trees.length = p.k := (mapOption_length _ _ _ hm).trans hp.2.1
      some { trees := trees, trees_len := htl }

theorem encodeForsSig_decodeForsSig (p : Params) (bs : Bytes) (fs : ForsSignature p)
    (h : decodeForsSig p bs = some fs) : encodeForsSig p fs = bs := by
  unfold decodeForsSig at h
  split at h
  · cases h
  · rename_i chunks hch
    split at h
    · cases h
    · rename_i trees hm
      injection h with hfs; subst hfs
      have hp := chunkExact_some_props p.k p.forsMtSigBytes bs chunks hch
      unfold encodeForsSig
      rw [mapOption_map_right_inv (decodeForsMtSig p) (encodeForsMtSig p)
            (encodeForsMtSig_decodeForsMtSig p) chunks trees hm, hp.2.2.2]

theorem decodeForsSig_encodeForsSig (p : Params) (fs : ForsSignature p) :
    decodeForsSig p (encodeForsSig p fs) = some fs := by
  cases fs with
  | mk trees hlen =>
    unfold decodeForsSig
    have hch : chunkExact p.k p.forsMtSigBytes (encodeForsSig p ⟨trees, hlen⟩) =
        some (trees.map (encodeForsMtSig p)) :=
      chunkExact_flatten p.k p.forsMtSigBytes _ (by simp [hlen])
        (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨mt, _, rfl⟩; exact encodeForsMtSig_length p mt)
    split
    · rename_i heq; rw [hch] at heq; cases heq
    · rename_i chunks heq; rw [hch] at heq; injection heq with hc; subst hc
      have hm : mapOption (decodeForsMtSig p) (trees.map (encodeForsMtSig p)) = some trees :=
        mapOption_map_left_inv (decodeForsMtSig p) (encodeForsMtSig p) (decodeForsMtSig_encodeForsMtSig p) trees
      split
      · rename_i heq2; rw [hm] at heq2; cases heq2
      · rename_i ts heq2; rw [hm] at heq2; injection heq2 with hts; subst hts; rfl

structure WotsSig (p : Params) where
  chains : List Bytes
  chains_len : chains.length = p.wotsLen
  chains_elem_len : ∀ x ∈ chains, x.length = p.n
deriving DecidableEq, Repr

def encodeWotsSig (p : Params) (ws : WotsSig p) : Bytes := ws.chains.flatten

theorem encodeWotsSig_length (p : Params) (ws : WotsSig p) :
    (encodeWotsSig p ws).length = p.wotsSigBytes := by
  unfold encodeWotsSig Params.wotsSigBytes
  rw [flatten_length_of_eq p.n ws.chains ws.chains_elem_len, ws.chains_len]

def decodeWotsSig (p : Params) (bs : Bytes) : Option (WotsSig p) :=
  match hch : chunkExact p.wotsLen p.n bs with
  | none => none
  | some chains =>
    have hp := chunkExact_some_props p.wotsLen p.n bs chains hch
    some { chains := chains, chains_len := hp.2.1, chains_elem_len := hp.2.2.1 }

theorem encodeWotsSig_decodeWotsSig (p : Params) (bs : Bytes) (ws : WotsSig p)
    (h : decodeWotsSig p bs = some ws) : encodeWotsSig p ws = bs := by
  unfold decodeWotsSig at h
  split at h
  · cases h
  · rename_i chains hch; injection h with hws; subst hws
    exact (chunkExact_some_props p.wotsLen p.n bs chains hch).2.2.2

theorem decodeWotsSig_encodeWotsSig (p : Params) (ws : WotsSig p) :
    decodeWotsSig p (encodeWotsSig p ws) = some ws := by
  cases ws with
  | mk chains hlen hall =>
    unfold decodeWotsSig
    have hch : chunkExact p.wotsLen p.n (encodeWotsSig p ⟨chains, hlen, hall⟩) = some chains :=
      chunkExact_flatten p.wotsLen p.n chains hlen hall
    split
    · rename_i heq; rw [hch] at heq; cases heq
    · rename_i cs heq; rw [hch] at heq; injection heq with hcs; subst hcs; rfl

structure XmssSig (p : Params) where
  wots : WotsSig p
  auth : List Bytes
  auth_len : auth.length = p.hp
  auth_elem_len : ∀ x ∈ auth, x.length = p.n
deriving DecidableEq, Repr

def encodeXmssSig (p : Params) (xs : XmssSig p) : Bytes :=
  encodeWotsSig p xs.wots ++ xs.auth.flatten

theorem encodeXmssSig_length (p : Params) (xs : XmssSig p) :
    (encodeXmssSig p xs).length = p.xmssSigBytes := by
  unfold encodeXmssSig Params.xmssSigBytes Params.xmssAuthBytes
  rw [List.length_append, encodeWotsSig_length p xs.wots,
      flatten_length_of_eq p.n xs.auth xs.auth_elem_len, xs.auth_len]

def decodeXmssSig (p : Params) (bs : Bytes) : Option (XmssSig p) :=
  if _h : bs.length = p.xmssSigBytes then
    match _hw : decodeWotsSig p (bs.take p.wotsSigBytes),
          ha : chunkExact p.hp p.n (bs.drop p.wotsSigBytes) with
    | some wots, some auth =>
      have hp := chunkExact_some_props p.hp p.n (bs.drop p.wotsSigBytes) auth ha
      some { wots := wots, auth := auth, auth_len := hp.2.1, auth_elem_len := hp.2.2.1 }
    | _, _ => none
  else none

theorem encodeXmssSig_decodeXmssSig (p : Params) (bs : Bytes) (xs : XmssSig p)
    (h : decodeXmssSig p bs = some xs) : encodeXmssSig p xs = bs := by
  unfold decodeXmssSig at h
  split at h
  · split at h
    · rename_i wots auth hw ha
      injection h with hxs; subst hxs
      have h1 := encodeWotsSig_decodeWotsSig p _ wots hw
      have h2 := (chunkExact_some_props p.hp p.n (bs.drop p.wotsSigBytes) auth ha).2.2.2
      simp only [encodeXmssSig, h1, h2, List.take_append_drop]
    · cases h
  · cases h

theorem decodeXmssSig_encodeXmssSig (p : Params) (xs : XmssSig p) :
    decodeXmssSig p (encodeXmssSig p xs) = some xs := by
  cases xs with
  | mk wots auth ha hall =>
    unfold decodeXmssSig
    have hlen := encodeXmssSig_length p ⟨wots, auth, ha, hall⟩
    simp only [hlen, ↓reduceDIte]
    have hwl := encodeWotsSig_length p wots
    have hw_eq : decodeWotsSig p ((encodeXmssSig p ⟨wots, auth, ha, hall⟩).take p.wotsSigBytes) = some wots := by
      unfold encodeXmssSig; rw [← hwl, List.take_left]; exact decodeWotsSig_encodeWotsSig p wots
    have ha_eq : chunkExact p.hp p.n ((encodeXmssSig p ⟨wots, auth, ha, hall⟩).drop p.wotsSigBytes) = some auth := by
      unfold encodeXmssSig; rw [← hwl, List.drop_left]; exact chunkExact_flatten p.hp p.n auth ha hall
    split
    · rename_i w' a' hw' ha'
      rw [hw_eq] at hw'; rw [ha_eq] at ha'
      injection hw' with hw'; injection ha' with ha'; subst hw'; subst ha'; rfl
    · rename_i hne; exact False.elim (hne wots auth hw_eq ha_eq)

structure HypertreeSig (p : Params) where
  layers : List (XmssSig p)
  layers_len : layers.length = p.d
deriving DecidableEq, Repr

def encodeHtSig (p : Params) (ht : HypertreeSig p) : Bytes :=
  (ht.layers.map (encodeXmssSig p)).flatten

theorem encodeHtSig_length (p : Params) (ht : HypertreeSig p) :
    (encodeHtSig p ht).length = p.htSigBytes := by
  unfold encodeHtSig Params.htSigBytes
  rw [flatten_length_of_eq p.xmssSigBytes (ht.layers.map (encodeXmssSig p)), List.length_map, ht.layers_len]
  intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨xs, _, rfl⟩; exact encodeXmssSig_length p xs

def decodeHtSig (p : Params) (bs : Bytes) : Option (HypertreeSig p) :=
  match hch : chunkExact p.d p.xmssSigBytes bs with
  | none => none
  | some chunks =>
    match hm : mapOption (decodeXmssSig p) chunks with
    | none => none
    | some layers =>
      have hp := chunkExact_some_props p.d p.xmssSigBytes bs chunks hch
      have hll : layers.length = p.d := (mapOption_length _ _ _ hm).trans hp.2.1
      some { layers := layers, layers_len := hll }

theorem encodeHtSig_decodeHtSig (p : Params) (bs : Bytes) (ht : HypertreeSig p)
    (h : decodeHtSig p bs = some ht) : encodeHtSig p ht = bs := by
  unfold decodeHtSig at h
  split at h
  · cases h
  · rename_i chunks hch
    split at h
    · cases h
    · rename_i layers hm
      injection h with hht; subst hht
      have hp := chunkExact_some_props p.d p.xmssSigBytes bs chunks hch
      unfold encodeHtSig
      rw [mapOption_map_right_inv (decodeXmssSig p) (encodeXmssSig p)
            (encodeXmssSig_decodeXmssSig p) chunks layers hm, hp.2.2.2]

theorem decodeHtSig_encodeHtSig (p : Params) (ht : HypertreeSig p) :
    decodeHtSig p (encodeHtSig p ht) = some ht := by
  cases ht with
  | mk layers hlen =>
    unfold decodeHtSig
    have hch : chunkExact p.d p.xmssSigBytes (encodeHtSig p ⟨layers, hlen⟩) =
        some (layers.map (encodeXmssSig p)) :=
      chunkExact_flatten p.d p.xmssSigBytes _ (by simp [hlen])
        (fun x hx => by rw [List.mem_map] at hx; rcases hx with ⟨xs, _, rfl⟩; exact encodeXmssSig_length p xs)
    split
    · rename_i heq; rw [hch] at heq; cases heq
    · rename_i chunks heq; rw [hch] at heq; injection heq with hc; subst hc
      have hm : mapOption (decodeXmssSig p) (layers.map (encodeXmssSig p)) = some layers :=
        mapOption_map_left_inv (decodeXmssSig p) (encodeXmssSig p) (decodeXmssSig_encodeXmssSig p) layers
      split
      · rename_i heq2; rw [hm] at heq2; cases heq2
      · rename_i ls heq2; rw [hm] at heq2; injection heq2 with hls; subst hls; rfl

structure Signature (p : Params) where
  randomizer : Bytes
  forsSig : ForsSignature p
  htSig : HypertreeSig p
  randomizer_len : randomizer.length = p.n
deriving DecidableEq, Repr

def encodeSig (p : Params) (sig : Signature p) : Bytes :=
  sig.randomizer ++ encodeForsSig p sig.forsSig ++ encodeHtSig p sig.htSig

theorem encodeSig_length (p : Params) (sig : Signature p) :
    (encodeSig p sig).length = p.sigBytes := by
  unfold encodeSig Params.sigBytes
  rw [List.length_append, List.length_append, sig.randomizer_len,
      encodeForsSig_length p sig.forsSig, encodeHtSig_length p sig.htSig]

def decodeSig (p : Params) (bs : Bytes) : Option (Signature p) :=
  if h : bs.length = p.sigBytes then
    let r := bs.take p.n
    let afterR := bs.drop p.n
    let forsBytes := afterR.take p.forsSigBytes
    let htBytes := afterR.drop p.forsSigBytes
    match hf : decodeForsSig p forsBytes, hh : decodeHtSig p htBytes with
    | some fs, some ht =>
      have hr : r.length = p.n := by
        simp only [r, List.length_take]; unfold Params.sigBytes at h; omega
      some { randomizer := r, forsSig := fs, htSig := ht, randomizer_len := hr }
    | _, _ => none
  else none

theorem encodeSig_decodeSig (p : Params) (bs : Bytes) (sig : Signature p)
    (h : decodeSig p bs = some sig) : encodeSig p sig = bs := by
  unfold decodeSig at h
  split at h
  · dsimp only at h
    split at h
    · rename_i fs ht hf hh
      injection h with hsig; subst hsig
      have h1 := encodeForsSig_decodeForsSig p _ fs hf
      have h2 := encodeHtSig_decodeHtSig p _ ht hh
      simp only [encodeSig, h1, h2, List.append_assoc, List.take_append_drop]
    · cases h
  · cases h

theorem decodeSig_encodeSig (p : Params) (sig : Signature p) :
    decodeSig p (encodeSig p sig) = some sig := by
  cases sig with
  | mk r fs ht hr =>
    unfold decodeSig
    have hlen := encodeSig_length p ⟨r, fs, ht, hr⟩
    simp only [hlen, ↓reduceDIte]
    have hfl := encodeForsSig_length p fs
    have h1 : (encodeSig p ⟨r, fs, ht, hr⟩).take p.n = r := by
      unfold encodeSig; rw [List.append_assoc, ← hr, List.take_left]
    have h2 : (encodeSig p ⟨r, fs, ht, hr⟩).drop p.n = encodeForsSig p fs ++ encodeHtSig p ht := by
      unfold encodeSig; rw [List.append_assoc, ← hr, List.drop_left]
    have hf_eq : decodeForsSig p (((encodeSig p ⟨r, fs, ht, hr⟩).drop p.n).take p.forsSigBytes) = some fs := by
      rw [h2, ← hfl, List.take_left]; exact decodeForsSig_encodeForsSig p fs
    have hh_eq : decodeHtSig p (((encodeSig p ⟨r, fs, ht, hr⟩).drop p.n).drop p.forsSigBytes) = some ht := by
      rw [h2, ← hfl, List.drop_left]; exact decodeHtSig_encodeHtSig p ht
    split
    · rename_i fs' ht' hf' hh'
      rw [hf_eq] at hf'; rw [hh_eq] at hh'
      injection hf' with hf'; injection hh' with hh'; subst hf'; subst hh'; simp [h1]
    · rename_i hne; exact False.elim (hne fs ht hf_eq hh_eq)

/-! ## Headline Strict Decoding Theorems (All 12 Parameter Sets) -/

theorem decode_pk_strict (id : ParamId) :
    (∀ bs vk, decodePk id.params bs = some vk → bs.length = id.params.pkBytes) ∧
    (∀ bs, bs.length ≠ id.params.pkBytes → decodePk id.params bs = none) ∧
    (∀ bs vk, decodePk id.params bs = some vk → encodePk id.params vk = bs) ∧
    (∀ vk, decodePk id.params (encodePk id.params vk) = some vk) ∧
    (∀ bs1 bs2 vk, decodePk id.params bs1 = some vk → decodePk id.params bs2 = some vk → bs1 = bs2) := by
  refine ⟨?_, ?_, encodePk_decodePk id.params, decodePk_encodePk id.params, ?_⟩
  · intro bs vk h; rw [← encodePk_decodePk id.params bs vk h]; exact encodePk_length id.params vk
  · intro bs hne; unfold decodePk; simp [hne]
  · intro bs1 bs2 vk h1 h2
    rw [← encodePk_decodePk id.params bs1 vk h1, ← encodePk_decodePk id.params bs2 vk h2]

theorem decode_sig_strict (id : ParamId) :
    (∀ bs sig, decodeSig id.params bs = some sig → bs.length = id.params.sigBytes) ∧
    (∀ bs, bs.length ≠ id.params.sigBytes → decodeSig id.params bs = none) ∧
    (∀ bs sig, decodeSig id.params bs = some sig → encodeSig id.params sig = bs) ∧
    (∀ sig, decodeSig id.params (encodeSig id.params sig) = some sig) ∧
    (∀ bs1 bs2 sig, decodeSig id.params bs1 = some sig → decodeSig id.params bs2 = some sig → bs1 = bs2) := by
  refine ⟨?_, ?_, encodeSig_decodeSig id.params, decodeSig_encodeSig id.params, ?_⟩
  · intro bs sig h; rw [← encodeSig_decodeSig id.params bs sig h]; exact encodeSig_length id.params sig
  · intro bs hne; unfold decodeSig; simp [hne]
  · intro bs1 bs2 sig h1 h2
    rw [← encodeSig_decodeSig id.params bs1 sig h1, ← encodeSig_decodeSig id.params bs2 sig h2]

/-! ## Non-Vacuity Witnesses (All 12 Parameter Sets) -/

def canonicalPk (p : Params) (b : UInt8) : VerifyingKey p :=
  { pkSeed := List.replicate p.n b
  , pkRoot := List.replicate p.n (b + 1)
  , pkSeed_len := List.length_replicate
  , pkRoot_len := List.length_replicate }

def canonicalSig (p : Params) (b : UInt8) : Signature p :=
  let mt : ForsMtSig p :=
    { sk := List.replicate p.n b
    , auth := List.replicate p.a (List.replicate p.n b)
    , sk_len := List.length_replicate
    , auth_len := List.length_replicate
    , auth_elem_len := fun _ hx => by rw [List.mem_replicate] at hx; rw [hx.2]; exact List.length_replicate }
  let fs : ForsSignature p :=
    { trees := List.replicate p.k mt
    , trees_len := List.length_replicate }
  let ws : WotsSig p :=
    { chains := List.replicate p.wotsLen (List.replicate p.n b)
    , chains_len := List.length_replicate
    , chains_elem_len := fun _ hx => by rw [List.mem_replicate] at hx; rw [hx.2]; exact List.length_replicate }
  let xs : XmssSig p :=
    { wots := ws
    , auth := List.replicate p.hp (List.replicate p.n b)
    , auth_len := List.length_replicate
    , auth_elem_len := fun _ hx => by rw [List.mem_replicate] at hx; rw [hx.2]; exact List.length_replicate }
  let ht : HypertreeSig p :=
    { layers := List.replicate p.d xs
    , layers_len := List.length_replicate }
  { randomizer := List.replicate p.n b
  , forsSig := fs
  , htSig := ht
  , randomizer_len := List.length_replicate }

theorem decode_pk_nonvacuous (id : ParamId) :
    ∃ bsGood bsShort bsLong vk,
      decodePk id.params bsGood = some vk ∧
      decodePk id.params bsShort = none ∧
      decodePk id.params bsLong = none := by
  let vk := canonicalPk id.params 7
  let bs := encodePk id.params vk
  have hv := all_params_valid id
  have hpos : 0 < id.params.pkBytes := by
    unfold Params.pkBytes; rcases hv.n_valid with h | h | h <;> omega
  refine ⟨bs, [], 0 :: bs, vk, decodePk_encodePk id.params vk, ?_, ?_⟩
  · exact (decode_pk_strict id).2.1 [] (by simp; omega)
  · exact (decode_pk_strict id).2.1 (0 :: bs) (by simp [bs, encodePk_length])

theorem decode_sig_nonvacuous (id : ParamId) :
    ∃ bsGood bsShort bsLong sig,
      decodeSig id.params bsGood = some sig ∧
      decodeSig id.params bsShort = none ∧
      decodeSig id.params bsLong = none := by
  let sig := canonicalSig id.params 11
  let bs := encodeSig id.params sig
  have hv := all_params_valid id
  have hpos : 0 < id.params.sigBytes := by
    unfold Params.sigBytes; rcases hv.n_valid with h | h | h <;> omega
  refine ⟨bs, [], 0 :: bs, sig, decodeSig_encodeSig id.params sig, ?_, ?_⟩
  · exact (decode_sig_strict id).2.1 [] (by simp; omega)
  · exact (decode_sig_strict id).2.1 (0 :: bs) (by simp [bs, encodeSig_length])

end SlhDsaGateA
