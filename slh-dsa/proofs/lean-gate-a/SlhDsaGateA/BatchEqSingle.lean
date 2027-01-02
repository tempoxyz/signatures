import SlhDsaGateA.KeccakModel

/-!
# SLH-DSA Gate A — Batch Verification Equivalence (`batch_eq_single`)

Orchestration model of `slh-dsa/src/verifying_key.rs` (single verification) and
`slh-dsa/src/batch_verify.rs` (lane-sliced multi-item verification across arbitrary
batch length N, `BATCH_GROUP = 16` chunking, duplicate keys, oversized contexts, and mixed
valid/invalid lanes). Hash primitives (`f1600`, `H_msg`, SHA-2 `F`/`H`/`T`) are abstract
`SlhOracle` fields, not instruction-level models.

Items are raw bytes (`RawVerifyItem`), so the model also covers public-key and signature
bytes that fail to decode (wrong length). Undecodable keys/signatures are a property of this
raw-byte model only: the Rust batch API (`VerifyingKey::verify_batch*`) takes typed
`&VerifyingKey<P>` and `&Signature<P>` values that have already been decoded.

Phases:

- Phase 1: Compaction (`compactGroup`)
- Phase 2a: Lane-sliced FORS leaf hashing (`batchForsLeaves`)
- Phase 2b: Dynamic `lanesW`-lane stream-refill FORS Merkle climbs (`batchForsClimb`)
- Phase 3: Lockstep multi-block FORS root compression `T_k` (`batchForsCompress`)
- Phase 4a: Counting-sorted longest-first WOTS+ chains (`countingSortChains`) with
  `minLeft`-step `parFirstBlockIter` (`word[3] + (1 <<< 56)`) & dynamic refill (`batchWotsChains`)
- Phase 4b: Lockstep multi-block WOTS+ PK compression `T_{len}`
- Phase 4c: Lane-sliced XMSS auth-path climbs (`batchXmssClimb`)
- Phase 5: Root comparison & scatter back to `origIdx` (`runShakeGroup`)

Proves `batch_eq_single`, `verify_batch_all_iff`, and `batch_eq_single_nonvacuous`
across all 12 FIPS 205 parameter sets.
-/

namespace SlhDsaGateA

/-! ## Helper List Lemmas -/

private theorem nodup_flatMap_of {α β : Type} (l : List α) (f : α → List β)
    (h1 : ∀ a ∈ l, (f a).Nodup)
    (h2 : l.Pairwise (fun a b => ∀ x, x ∈ f a → x ∉ f b)) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    simp only [List.flatMap_cons]
    have hpw := List.pairwise_cons.mp h2
    rw [List.nodup_append]
    refine ⟨h1 a (List.mem_cons_self ..), ih (fun b hb => h1 b (List.mem_cons_of_mem _ hb)) hpw.2, ?_⟩
    intro x hxa y hyb hxy
    subst hxy
    rw [List.mem_flatMap] at hyb
    rcases hyb with ⟨b, hb, hxb⟩
    exact hpw.1 b hb x hxa hxb

private theorem nodup_map_getElem_inj {α β : Type} (l : List α) (f : α → β)
    (hnd : (l.map f).Nodup) (i j : Nat) (hi : i < l.length) (hj : j < l.length)
    (heq : f (l[i]'hi) = f (l[j]'hj)) : i = j := by
  have hpw := List.pairwise_iff_getElem.mp hnd
  have heq' : (l.map f)[i]'(by simpa using hi) = (l.map f)[j]'(by simpa using hj) := by
    simp only [List.getElem_map]; exact heq
  by_cases hlt : i < j
  · exact absurd heq' (hpw i j (by simpa using hi) (by simpa using hj) hlt)
  · by_cases hgt : j < i
    · exact absurd heq'.symm (hpw j i (by simpa using hj) (by simpa using hi) hgt)
    · omega

private theorem sum_replicate_nat (k v : Nat) : (List.replicate k v).sum = k * v := by
  induction k with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

private theorem pairwise_lt_range (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy; rw [List.mem_range] at hx; rw [List.mem_singleton] at hy; subst hy; exact hx

/-! ## SLH-DSA Hash Oracle & Single-Item Verifier -/

structure SlhOracle (p : Params) where
  f1600 : State1600 → State1600
  hMsg : Bytes → Bytes → Bytes → Bytes → Bytes → Bytes
  sha2F : Bytes → Adrs → Bytes → Bytes
  sha2H : Bytes → Adrs → Bytes → Bytes → Bytes
  sha2T : Bytes → Adrs → List Bytes → Bytes

def evalF (p : Params) (oracle : SlhOracle p) (pkSeed : Bytes) (adrs : Adrs) (m1 : Bytes) : Bytes :=
  match p.family with
  | .shake => storeWords (shakeFWords p oracle.f1600 (loadWords p.wordCount pkSeed) (loadWords 4 adrs.bytes) (loadWords p.wordCount m1))
  | .sha2 => oracle.sha2F pkSeed adrs m1

def evalH (p : Params) (oracle : SlhOracle p) (pkSeed : Bytes) (adrs : Adrs) (m1 m2 : Bytes) : Bytes :=
  match p.family with
  | .shake => storeWords (shakeHWords p oracle.f1600 (loadWords p.wordCount pkSeed) (loadWords 4 adrs.bytes) (loadWords p.wordCount m1) (loadWords p.wordCount m2))
  | .sha2 => oracle.sha2H pkSeed adrs m1 m2

def evalT (p : Params) (oracle : SlhOracle p) (pkSeed : Bytes) (adrs : Adrs) (msgs : List Bytes) : Bytes :=
  match p.family with
  | .shake => storeWords (shakeTWords p oracle.f1600 (loadWords p.wordCount pkSeed) (loadWords 4 adrs.bytes) (msgs.map (loadWords p.wordCount)))
  | .sha2 => oracle.sha2T pkSeed adrs msgs

def forsClimbSingle (p : Params) (oracle : SlhOracle p) (pkSeed : Bytes)
    (idxTree idxLeaf treeIdx forsIdx : Nat) (mt : ForsMtSig p) : Bytes :=
  let leaf := (treeIdx <<< p.a) + forsIdx
  let init := evalF p oracle pkSeed (Adrs.forsTree idxTree idxLeaf 0 leaf) mt.sk
  ((List.range p.a).foldl (fun (st : Bytes × Nat) j =>
    let (cur, nodeIdx) := st
    let parentIdx := nodeIdx >>> 1
    let isRight := (nodeIdx &&& 1) == 1
    let sib := mt.auth.getD j []
    let adrs := Adrs.forsTree idxTree idxLeaf (j + 1) parentIdx
    let next := if isRight then evalH p oracle pkSeed adrs sib cur
                else evalH p oracle pkSeed adrs cur sib
    (next, parentIdx)) (init, leaf)).1

def forsPkFromSigSingle (p : Params) (oracle : SlhOracle p) (pkSeed : Bytes)
    (idxTree idxLeaf : Nat) (md : Bytes) (fs : ForsSignature p) : Bytes :=
  let indices := base2b md p.a p.k
  let roots := (List.range p.k).map fun t =>
    match fs.trees[t]? with
    | none => []
    | some mt => forsClimbSingle p oracle pkSeed idxTree idxLeaf t (indices.getD t 0) mt
  evalT p oracle pkSeed (Adrs.forsRoots idxTree idxLeaf) roots

def wotsChainSingle (p : Params) (oracle : SlhOracle p) (pkSeed : Bytes)
    (layer tree leaf chain start steps : Nat) (val : Bytes) : Bytes :=
  (List.range steps).foldl (fun cur j =>
    evalF p oracle pkSeed (Adrs.wotsHash layer tree leaf chain (start + j)) cur) val

def wotsPkFromSigSingle (p : Params) (oracle : SlhOracle p) (pkSeed : Bytes)
    (layer tree leaf : Nat) (msg : Bytes) (ws : WotsSig p) : Bytes :=
  let digits := wotsDigitsSingle p msg
  let ends := (List.range p.wotsLen).map fun c =>
    let start := digits.getD c 0
    wotsChainSingle p oracle pkSeed layer tree leaf c start (15 - start) (ws.chains.getD c [])
  evalT p oracle pkSeed (Adrs.wotsPk layer tree leaf) ends

def xmssPkFromSigSingle (p : Params) (oracle : SlhOracle p) (pkSeed : Bytes)
    (layer tree leaf : Nat) (msg : Bytes) (xs : XmssSig p) : Bytes :=
  let node0 := wotsPkFromSigSingle p oracle pkSeed layer tree leaf msg xs.wots
  ((List.range p.hp).foldl (fun (st : Bytes × Nat) h =>
    let (cur, nodeIdx) := st
    let parentIdx := nodeIdx >>> 1
    let isRight := (nodeIdx &&& 1) == 1
    let sib := xs.auth.getD h []
    let adrs := Adrs.hashTree layer tree (h + 1) parentIdx
    let next := if isRight then evalH p oracle pkSeed adrs sib cur
                else evalH p oracle pkSeed adrs cur sib
    (next, parentIdx)) (node0, leaf)).1

def htRootSingle (p : Params) (oracle : SlhOracle p) (pkSeed : Bytes)
    (idxTree idxLeaf : Nat) (forsPk : Bytes) (ht : HypertreeSig p) : Bytes :=
  ((List.range p.d).foldl (fun (st : Bytes × Nat × Nat) layer =>
    let (cur, tree, leaf) := st
    let nextRoot := match ht.layers[layer]? with
      | none => cur
      | some xs => xmssPkFromSigSingle p oracle pkSeed layer tree leaf cur xs
    let nextLeaf := tree % (1 <<< p.hp)
    let nextTree := tree >>> p.hp
    (nextRoot, nextTree, nextLeaf)) (forsPk, idxTree, idxLeaf)).1

def verifySingleParsed (p : Params) (oracle : SlhOracle p) (vk : Spec.Fips205.PublicKey)
    (msg ctx : Bytes) (sig : Spec.Fips205.Signature) : Bool :=
  if ctx.length > 255 then false
  else
    let digest := oracle.hMsg sig.randomizer vk.pkSeed vk.pkRoot msg ctx
    let (md, idxTree, idxLeaf) := splitDigest p digest
    let forsPk := forsPkFromSigSingle p oracle vk.pkSeed idxTree idxLeaf md (forsSlots p sig)
    let root := htRootSingle p oracle vk.pkSeed idxTree idxLeaf forsPk (htSlots p sig)
    decide (root = vk.pkRoot)

structure RawVerifyItem where
  pkBytes : Bytes
  msg : Bytes
  ctx : Bytes
  sigBytes : Bytes
deriving DecidableEq, Repr

def verifySingleBytes (p : Params) (oracle : SlhOracle p) (item : RawVerifyItem) : Bool :=
  if item.ctx.length > 255 then false
  else
    match Spec.Fips205.decodePk p.toSpec item.pkBytes, Spec.Fips205.decodeSig p.toSpec item.sigBytes with
    | some vk, some sig => verifySingleParsed p oracle vk item.msg item.ctx sig
    | _, _ => false

/-! ## Word-Level Climbing Definitions & Byte-Bridge Theorems -/

def forsClimbWords (p : Params) (f1600 : State1600 → State1600)
    (pkSeedW : List UInt64) (idxTree idxLeaf treeIdx forsIdx : Nat)
    (mt : ForsMtSig p) (steps : Nat) : List UInt64 :=
  let leaf := (treeIdx <<< p.a) + forsIdx
  let init := shakeFWords p f1600 pkSeedW
    (loadWords 4 (Adrs.forsTree idxTree idxLeaf 0 leaf).bytes) (loadWords p.wordCount mt.sk)
  ((List.range steps).foldl (fun (st : List UInt64 × Nat) j =>
    let (cur, nodeIdx) := st
    let parentIdx := nodeIdx >>> 1
    let isRight := (nodeIdx &&& 1) == 1
    let sib := loadWords p.wordCount (mt.auth.getD j [])
    let adrsW := loadWords 4 (Adrs.forsTree idxTree idxLeaf (j + 1) parentIdx).bytes
    let next := if isRight then shakeHWords p f1600 pkSeedW adrsW sib cur
                else shakeHWords p f1600 pkSeedW adrsW cur sib
    (next, parentIdx)) (init, leaf)).1

theorem forsClimbWords_length (p : Params) (f1600 : State1600 → State1600)
    (pkSeedW : List UInt64) (idxTree idxLeaf treeIdx forsIdx : Nat)
    (mt : ForsMtSig p) (steps : Nat) :
    (forsClimbWords p f1600 pkSeedW idxTree idxLeaf treeIdx forsIdx mt steps).length = p.wordCount := by
  unfold forsClimbWords
  induction steps with
  | zero => exact evalFirstBlock_length ..
  | succ k _ =>
    dsimp only; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; split <;> exact evalFirstBlock_length ..

theorem storeWords_forsClimbWords (p : Params) (hfam : p.family = .shake)
    (oracle : SlhOracle p) (pkSeed : Bytes) (idxTree idxLeaf treeIdx forsIdx : Nat)
    (mt : ForsMtSig p) :
    storeWords (forsClimbWords p oracle.f1600 (loadWords p.wordCount pkSeed)
      idxTree idxLeaf treeIdx forsIdx mt p.a) =
    forsClimbSingle p oracle pkSeed idxTree idxLeaf treeIdx forsIdx mt := by
  have hgen : ∀ m,
      let rW := (List.range m).foldl (fun (st : List UInt64 × Nat) j =>
        let (cur, nodeIdx) := st
        let parentIdx := nodeIdx >>> 1
        let isRight := (nodeIdx &&& 1) == 1
        let sib := loadWords p.wordCount (mt.auth.getD j [])
        let adrsW := loadWords 4 (Adrs.forsTree idxTree idxLeaf (j + 1) parentIdx).bytes
        let next := if isRight then shakeHWords p oracle.f1600 (loadWords p.wordCount pkSeed) adrsW sib cur
                    else shakeHWords p oracle.f1600 (loadWords p.wordCount pkSeed) adrsW cur sib
        (next, parentIdx))
        (shakeFWords p oracle.f1600 (loadWords p.wordCount pkSeed)
          (loadWords 4 (Adrs.forsTree idxTree idxLeaf 0 ((treeIdx <<< p.a) + forsIdx)).bytes)
          (loadWords p.wordCount mt.sk),
         (treeIdx <<< p.a) + forsIdx)
      let rB := (List.range m).foldl (fun (st : Bytes × Nat) j =>
        let (cur, nodeIdx) := st
        let parentIdx := nodeIdx >>> 1
        let isRight := (nodeIdx &&& 1) == 1
        let sib := mt.auth.getD j []
        let adrs := Adrs.forsTree idxTree idxLeaf (j + 1) parentIdx
        let next := if isRight then evalH p oracle pkSeed adrs sib cur
                    else evalH p oracle pkSeed adrs cur sib
        (next, parentIdx))
        (evalF p oracle pkSeed (Adrs.forsTree idxTree idxLeaf 0 ((treeIdx <<< p.a) + forsIdx)) mt.sk,
         (treeIdx <<< p.a) + forsIdx)
      storeWords rW.1 = rB.1 ∧ rW.2 = rB.2 ∧ rW.1.length = p.wordCount := by
    intro m; induction m with
    | zero => simp [evalF, hfam, shakeFWords, evalFirstBlock_length]
    | succ k ih =>
      rcases ih with ⟨h1, h2, hlen⟩
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only; rw [← h1, ← h2]
      refine ⟨?_, rfl, ?_⟩
      · unfold evalH; rw [hfam]; dsimp only
        rw [loadWords_storeWords p.wordCount _ hlen]
        split <;> rfl
      · split <;> exact evalFirstBlock_length ..
  exact (hgen p.a).1

theorem storeWords_wotsChainWords (p : Params) (hv : p.Valid) (hfam : p.family = .shake)
    (oracle : SlhOracle p) (pkSeed val : Bytes) (hval : val.length = p.n)
    (layer tree leaf chain start steps : Nat) :
    storeWords (wotsChainWords p oracle.f1600 (loadWords p.wordCount pkSeed)
      layer tree leaf chain start steps (loadWords p.wordCount val)) =
    wotsChainSingle p oracle pkSeed layer tree leaf chain start steps val := by
  unfold wotsChainWords wotsChainSingle
  induction steps with
  | zero =>
    simp only [List.range_zero, List.foldl_nil]
    exact storeWords_loadWords p.wordCount val (by rw [hval, hv.wordCount_mul_eight])
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [← ih]; unfold evalF; rw [hfam]; dsimp only
    have hlen : ((List.range k).foldl (fun cur j =>
        shakeFWords p oracle.f1600 (loadWords p.wordCount pkSeed)
          (loadWords 4 (Adrs.wotsHash layer tree leaf chain (start + j)).bytes) cur)
        (loadWords p.wordCount val)).length = p.wordCount :=
      wotsChainWords_length p oracle.f1600 _ layer tree leaf chain start k _ (loadWords_length ..)
    rw [loadWords_storeWords p.wordCount _ hlen]

def xmssClimbWords (p : Params) (f1600 : State1600 → State1600)
    (pkSeedW : List UInt64) (layer tree leaf : Nat) (xs : XmssSig p)
    (initW : List UInt64) (steps : Nat) : List UInt64 :=
  ((List.range steps).foldl (fun (st : List UInt64 × Nat) h =>
    let (cur, nodeIdx) := st
    let parentIdx := nodeIdx >>> 1
    let isRight := (nodeIdx &&& 1) == 1
    let sib := loadWords p.wordCount (xs.auth.getD h [])
    let adrsW := loadWords 4 (Adrs.hashTree layer tree (h + 1) parentIdx).bytes
    let next := if isRight then shakeHWords p f1600 pkSeedW adrsW sib cur
                else shakeHWords p f1600 pkSeedW adrsW cur sib
    (next, parentIdx)) (initW, leaf)).1

theorem xmssClimbWords_length (p : Params) (f1600 : State1600 → State1600)
    (pkSeedW : List UInt64) (layer tree leaf : Nat) (xs : XmssSig p)
    (initW : List UInt64) (hinit : initW.length = p.wordCount) (steps : Nat) :
    (xmssClimbWords p f1600 pkSeedW layer tree leaf xs initW steps).length = p.wordCount := by
  unfold xmssClimbWords
  induction steps with
  | zero => exact hinit
  | succ k _ =>
    dsimp only; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; split <;> exact evalFirstBlock_length ..

theorem storeWords_xmssClimbWords (p : Params) (hfam : p.family = .shake)
    (oracle : SlhOracle p) (pkSeed : Bytes) (layer tree leaf : Nat)
    (xs : XmssSig p) (initW : List UInt64) (hinit : initW.length = p.wordCount) :
    storeWords (xmssClimbWords p oracle.f1600 (loadWords p.wordCount pkSeed) layer tree leaf xs initW p.hp) =
    ((List.range p.hp).foldl (fun (st : Bytes × Nat) h =>
      let (cur, nodeIdx) := st
      let parentIdx := nodeIdx >>> 1
      let isRight := (nodeIdx &&& 1) == 1
      let sib := xs.auth.getD h []
      let adrs := Adrs.hashTree layer tree (h + 1) parentIdx
      let next := if isRight then evalH p oracle pkSeed adrs sib cur
                  else evalH p oracle pkSeed adrs cur sib
      (next, parentIdx)) (storeWords initW, leaf)).1 := by
  have hgen : ∀ m,
      let rW := (List.range m).foldl (fun (st : List UInt64 × Nat) h =>
        let (cur, nodeIdx) := st
        let parentIdx := nodeIdx >>> 1
        let isRight := (nodeIdx &&& 1) == 1
        let sib := loadWords p.wordCount (xs.auth.getD h [])
        let adrsW := loadWords 4 (Adrs.hashTree layer tree (h + 1) parentIdx).bytes
        let next := if isRight then shakeHWords p oracle.f1600 (loadWords p.wordCount pkSeed) adrsW sib cur
                    else shakeHWords p oracle.f1600 (loadWords p.wordCount pkSeed) adrsW cur sib
        (next, parentIdx)) (initW, leaf)
      let rB := (List.range m).foldl (fun (st : Bytes × Nat) h =>
        let (cur, nodeIdx) := st
        let parentIdx := nodeIdx >>> 1
        let isRight := (nodeIdx &&& 1) == 1
        let sib := xs.auth.getD h []
        let adrs := Adrs.hashTree layer tree (h + 1) parentIdx
        let next := if isRight then evalH p oracle pkSeed adrs sib cur
                    else evalH p oracle pkSeed adrs cur sib
        (next, parentIdx)) (storeWords initW, leaf)
      storeWords rW.1 = rB.1 ∧ rW.2 = rB.2 ∧ rW.1.length = p.wordCount := by
    intro m; induction m with
    | zero => exact ⟨rfl, rfl, hinit⟩
    | succ k ih =>
      rcases ih with ⟨h1, h2, hlen⟩
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      dsimp only; rw [← h1, ← h2]
      refine ⟨?_, rfl, ?_⟩
      · unfold evalH; rw [hfam]; dsimp only
        rw [loadWords_storeWords p.wordCount _ hlen]
        split <;> rfl
      · split <;> exact evalFirstBlock_length ..
  exact (hgen p.hp).1

/-! ## Phase 1: Compaction of Valid Items (`batch_verify.rs` lines 173–220) -/

structure CompactSlot (p : Params) where
  origIdx : Nat
  vk : Spec.Fips205.PublicKey
  sig : Spec.Fips205.Signature
  md : Bytes
  idxTree : Nat
  idxLeaf : Nat
  pkSeedW : List UInt64
  pkSeedW_len : pkSeedW.length = p.wordCount
  forsIndices : List Nat

def compactGroup (p : Params) (oracle : SlhOracle p) (group : List RawVerifyItem) :
    List (CompactSlot p) :=
  (List.range group.length).filterMap fun i =>
    match group[i]? with
    | none => none
    | some item =>
      if item.ctx.length > 255 then none
      else
        match Spec.Fips205.decodePk p.toSpec item.pkBytes, Spec.Fips205.decodeSig p.toSpec item.sigBytes with
        | some vk, some sig =>
          let digest := oracle.hMsg sig.randomizer vk.pkSeed vk.pkRoot item.msg item.ctx
          let (md, idxTree, idxLeaf) := splitDigest p digest
          some {
            origIdx := i, vk := vk, sig := sig, md := md, idxTree := idxTree, idxLeaf := idxLeaf,
            pkSeedW := loadWords p.wordCount vk.pkSeed, pkSeedW_len := loadWords_length ..,
            forsIndices := base2b md p.a p.k
          }
        | _, _ => none

theorem compactGroup_origIdx_nodup (p : Params) (oracle : SlhOracle p) (group : List RawVerifyItem) :
    ((compactGroup p oracle group).map (·.origIdx)).Nodup := by
  have hgen : ∀ (idxs : List Nat), idxs.Nodup →
      ((idxs.filterMap fun i =>
        match group[i]? with
        | none => none
        | some item =>
          if item.ctx.length > 255 then none
          else
            match Spec.Fips205.decodePk p.toSpec item.pkBytes, Spec.Fips205.decodeSig p.toSpec item.sigBytes with
            | some vk, some sig =>
              let digest := oracle.hMsg sig.randomizer vk.pkSeed vk.pkRoot item.msg item.ctx
              let (md, idxTree, idxLeaf) := splitDigest p digest
              some ({
                origIdx := i, vk := vk, sig := sig, md := md, idxTree := idxTree, idxLeaf := idxLeaf,
                pkSeedW := loadWords p.wordCount vk.pkSeed, pkSeedW_len := loadWords_length ..,
                forsIndices := base2b md p.a p.k
              } : CompactSlot p)
            | _, _ => none).map (·.origIdx)).Nodup := by
    intro idxs; induction idxs with
    | nil => intro _; exact List.nodup_nil
    | cons i rest ih =>
      intro hnd; have ⟨hnm, hndr⟩ := List.nodup_cons.mp hnd
      simp only [List.filterMap_cons]
      split
      · exact ih hndr
      · rename_i slot hslot
        simp only [List.map_cons, List.nodup_cons]
        have horig : slot.origIdx = i := by
          cases hg : group[i]? with
          | none => simp [hg] at hslot
          | some item =>
            simp only [hg] at hslot
            by_cases hc : item.ctx.length > 255
            · simp [hc] at hslot
            · simp only [hc, ↓reduceIte] at hslot
              cases hpk : Spec.Fips205.decodePk p.toSpec item.pkBytes <;> cases hsig : Spec.Fips205.decodeSig p.toSpec item.sigBytes <;>
                simp [hpk, hsig] at hslot
              subst hslot; rfl
        refine ⟨?_, ih hndr⟩
        intro hmem; rw [List.mem_map] at hmem
        rcases hmem with ⟨slot', hmem', heq'⟩
        rw [List.mem_filterMap] at hmem'
        rcases hmem' with ⟨j, hj, hopt⟩
        have horig' : slot'.origIdx = j := by
          cases hg : group[j]? with
          | none => simp [hg] at hopt
          | some item =>
            simp only [hg] at hopt
            by_cases hc : item.ctx.length > 255
            · simp [hc] at hopt
            · simp only [hc, ↓reduceIte] at hopt
              cases hpk : Spec.Fips205.decodePk p.toSpec item.pkBytes <;> cases hsig : Spec.Fips205.decodeSig p.toSpec item.sigBytes <;>
                simp [hpk, hsig] at hopt
              subst hopt; rfl
        rw [horig, horig'] at heq'; subst heq'; exact hnm hj
  exact hgen (List.range group.length) List.nodup_range

theorem compactGroup_spec (p : Params) (oracle : SlhOracle p) (group : List RawVerifyItem)
    (i : Nat) (hi : i < group.length) :
    (∀ slot ∈ compactGroup p oracle group, slot.origIdx = i →
      ¬ (group[i]'hi).ctx.length > 255 ∧
      Spec.Fips205.decodePk p.toSpec (group[i]'hi).pkBytes = some slot.vk ∧
      Spec.Fips205.decodeSig p.toSpec (group[i]'hi).sigBytes = some slot.sig ∧
      (slot.md, slot.idxTree, slot.idxLeaf) =
        splitDigest p (oracle.hMsg slot.sig.randomizer slot.vk.pkSeed slot.vk.pkRoot (group[i]'hi).msg (group[i]'hi).ctx) ∧
      slot.pkSeedW = loadWords p.wordCount slot.vk.pkSeed ∧
      slot.forsIndices = base2b slot.md p.a p.k) ∧
    ((∀ slot ∈ compactGroup p oracle group, slot.origIdx ≠ i) →
      (group[i]'hi).ctx.length > 255 ∨
      Spec.Fips205.decodePk p.toSpec (group[i]'hi).pkBytes = none ∨
      Spec.Fips205.decodeSig p.toSpec (group[i]'hi).sigBytes = none) := by
  constructor
  · intro slot hmem horig
    unfold compactGroup at hmem; rw [List.mem_filterMap] at hmem
    rcases hmem with ⟨j, hj, hopt⟩; rw [List.mem_range] at hj
    rw [List.getElem?_eq_getElem hj] at hopt
    by_cases hctx : (group[j]'hj).ctx.length > 255
    · simp [hctx] at hopt
    · simp only [hctx, ↓reduceIte] at hopt
      cases hpk : Spec.Fips205.decodePk p.toSpec (group[j]'hj).pkBytes <;> cases hsig : Spec.Fips205.decodeSig p.toSpec (group[j]'hj).sigBytes <;>
        simp [hpk, hsig] at hopt
      subst hopt; dsimp only at horig; subst horig
      exact ⟨hctx, hpk, hsig, rfl, rfl, rfl⟩
  · intro hnone
    let item := group[i]'hi
    by_cases hctx : item.ctx.length > 255
    · exact Or.inl hctx
    · cases hpk : Spec.Fips205.decodePk p.toSpec item.pkBytes with
      | none => exact Or.inr (Or.inl rfl)
      | some vk =>
        cases hsig : Spec.Fips205.decodeSig p.toSpec item.sigBytes with
        | none => exact Or.inr (Or.inr rfl)
        | some sig =>
          let digest := oracle.hMsg sig.randomizer vk.pkSeed vk.pkRoot item.msg item.ctx
          let sd := splitDigest p digest
          let slot : CompactSlot p := {
            origIdx := i, vk := vk, sig := sig, md := sd.1, idxTree := sd.2.1, idxLeaf := sd.2.2,
            pkSeedW := loadWords p.wordCount vk.pkSeed, pkSeedW_len := loadWords_length ..,
            forsIndices := base2b sd.1 p.a p.k
          }
          have hmem : slot ∈ compactGroup p oracle group := by
            unfold compactGroup; rw [List.mem_filterMap]
            refine ⟨i, List.mem_range.mpr hi, ?_⟩
            rw [List.getElem?_eq_getElem hi]
            simp only [item] at hctx hpk hsig
            simp [hctx, hpk, hsig, slot, sd, digest, item]
          exact absurd rfl (hnone slot hmem)

/-! ## Phase 2a: Lane-Sliced FORS Leaf Hashing (`batch_verify.rs` lines 222–252) -/

def forsLeafBlock (p : Params) (slots : List (CompactSlot p)) (id : Nat) :
    Fin KECCAK_RATE → UInt64 :=
  let s := id / p.k
  let t := id % p.k
  match slots[s]? with
  | none => firstBlockState []
  | some slot =>
    let forsIdx := slot.forsIndices.getD t 0
    let leaf := (t <<< p.a) + forsIdx
    let adrsW := loadWords 4 (Adrs.forsTree slot.idxTree slot.idxLeaf 0 leaf).bytes
    let mtSk := match (forsSlots p slot.sig).trees[t]? with
      | some mt => loadWords p.wordCount mt.sk
      | none => List.replicate p.wordCount 0
    firstBlockState (slot.pkSeedW ++ adrsW ++ mtSk)

def batchForsLeavesGo (p : Params) (lanesW : Nat) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) (totalFors stream : Nat)
    (roots : Nat → Nat → List UInt64) : Nat → Nat → Nat → List UInt64
  | 0 => roots
  | fuel + 1 =>
    if stream < totalFors then
      let n := min (totalFors - stream) lanesW
      let blocks : Fin lanesW → Fin KECCAK_RATE → UInt64 := fun l =>
        if l.val < n then forsLeafBlock p slots (stream + l.val) else firstBlockState []
      let digests := parFirstBlock lanesW p.wordCount f1600 blocks
      let roots' : Nat → Nat → List UInt64 := fun s t =>
        let id := s * p.k + t
        if h : t < p.k ∧ stream ≤ id ∧ id < stream + n ∧ id - stream < lanesW then
          digests ⟨id - stream, h.2.2.2⟩
        else roots s t
      batchForsLeavesGo p lanesW f1600 slots totalFors (stream + n) roots' fuel
    else roots

def batchForsLeaves (p : Params) (lanesW : Nat) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) : Nat → Nat → List UInt64 :=
  batchForsLeavesGo p lanesW f1600 slots (slots.length * p.k) 0 (fun _ _ => []) (slots.length * p.k)

theorem batchForsLeaves_eq (p : Params) (_hv : p.Valid) (lanesW : Nat) (hlanes : 0 < lanesW)
    (f1600 : State1600 → State1600) (slots : List (CompactSlot p))
    (s t : Nat) (hs : s < slots.length) (ht : t < p.k) :
    batchForsLeaves p lanesW f1600 slots s t =
      evalFirstBlock f1600 p.wordCount (forsLeafBlock p slots (s * p.k + t)) := by
  let total := slots.length * p.k
  have hgo : ∀ (fuel stream : Nat) (roots : Nat → Nat → List UInt64),
      total - stream ≤ fuel →
      (∀ s' t', s' < slots.length → t' < p.k → s' * p.k + t' < stream →
        roots s' t' = evalFirstBlock f1600 p.wordCount (forsLeafBlock p slots (s' * p.k + t'))) →
      ∀ s' t', s' < slots.length → t' < p.k →
        batchForsLeavesGo p lanesW f1600 slots total stream roots fuel s' t' =
          evalFirstBlock f1600 p.wordCount (forsLeafBlock p slots (s' * p.k + t')) := by
    intro fuel; induction fuel with
    | zero =>
      intro stream roots hfuel hinv s' t' hs' ht'
      have hid : s' * p.k + t' < total := by
        calc s' * p.k + t' < s' * p.k + p.k := Nat.add_lt_add_left ht' _
          _ = (s' + 1) * p.k := by rw [Nat.succ_mul]
          _ ≤ slots.length * p.k := Nat.mul_le_mul_right p.k hs'
      simp [batchForsLeavesGo, hinv s' t' hs' ht' (by omega)]
    | succ f ih =>
      intro stream roots hfuel hinv s' t' hs' ht'
      unfold batchForsLeavesGo
      by_cases hlt : stream < total
      · simp only [hlt, ↓reduceIte]
        let n := min (total - stream) lanesW
        have hn_pos : 0 < n := by omega
        apply ih (stream + n) _ (by omega) _ s' t' hs' ht'
        intro s2 t2 hs2 ht2 hid2
        by_cases hprev : s2 * p.k + t2 < stream
        · have hnot : ¬ (t2 < p.k ∧ stream ≤ s2 * p.k + t2 ∧
              s2 * p.k + t2 < stream + min (total - stream) lanesW ∧
              s2 * p.k + t2 - stream < lanesW) := by omega
          simp only [hnot, ↓reduceDIte]; exact hinv s2 t2 hs2 ht2 hprev
        · have hin : t2 < p.k ∧ stream ≤ s2 * p.k + t2 ∧
              s2 * p.k + t2 < stream + min (total - stream) lanesW ∧
              s2 * p.k + t2 - stream < lanesW := by omega
          simp only [hin, and_self, ↓reduceDIte, parFirstBlock]
          have hln : s2 * p.k + t2 - stream < min (total - stream) lanesW := by omega
          have hadd : stream + (s2 * p.k + t2 - stream) = s2 * p.k + t2 := by omega
          simp [hln, hadd]
      · simp only [hlt, ↓reduceIte]
        have hid : s' * p.k + t' < total := by
          calc s' * p.k + t' < s' * p.k + p.k := Nat.add_lt_add_left ht' _
            _ = (s' + 1) * p.k := by rw [Nat.succ_mul]
            _ ≤ slots.length * p.k := Nat.mul_le_mul_right p.k hs'
        exact hinv s' t' hs' ht' (by omega)
  exact hgo total 0 (fun _ _ => []) (by omega) (fun _ _ _ _ h => by omega) s t hs ht

/-! ## Phase 2b: Dynamic Stream-Refill FORS Merkle Climbs (`batch_verify.rs` lines 253–347) -/

structure ClimbLane where
  streamId : Nat
  s : Nat
  t : Nat
  nodeIdx : Nat
  height : Nat
deriving DecidableEq, Repr

def mkClimbLane (p : Params) (slots : List (CompactSlot p)) (id : Nat) : ClimbLane :=
  let s := id / p.k
  let t := id % p.k
  let leaf := match slots[s]? with
    | some slot => (t <<< p.a) + slot.forsIndices.getD t 0
    | none => 0
  { streamId := id, s := s, t := t, nodeIdx := leaf, height := 0 }

def climbStepBlock (p : Params) (slots : List (CompactSlot p))
    (roots : Nat → Nat → List UInt64) (lane : Option ClimbLane) : Fin KECCAK_RATE → UInt64 :=
  match lane with
  | none => firstBlockState []
  | some st =>
    match slots[st.s]? with
    | none => firstBlockState []
    | some slot =>
      let parentIdx := st.nodeIdx >>> 1
      let isRight := (st.nodeIdx &&& 1) == 1
      let adrsW := loadWords 4 (Adrs.forsTree slot.idxTree slot.idxLeaf (st.height + 1) parentIdx).bytes
      let sib := match (forsSlots p slot.sig).trees[st.t]? with
        | some mt => loadWords p.wordCount (mt.auth.getD st.height [])
        | none => List.replicate p.wordCount 0
      let cur := roots st.s st.t
      let (leftW, rightW) := if isRight then (sib, cur) else (cur, sib)
      firstBlockState (slot.pkSeedW ++ adrsW ++ leftW ++ rightW)

def forsTargetRoot (p : Params) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) (id h : Nat) : List UInt64 :=
  let s := id / p.k
  let t := id % p.k
  match slots[s]? with
  | none => []
  | some slot =>
    match (forsSlots p slot.sig).trees[t]? with
    | none => []
    | some mt => forsClimbWords p f1600 slot.pkSeedW slot.idxTree slot.idxLeaf t (slot.forsIndices.getD t 0) mt h

private theorem forsTargetRoot_succ (p : Params) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) (id h : Nat)
    (slot : CompactSlot p) (hslot : slots[id / p.k]? = some slot)
    (mt : ForsMtSig p) (hmt : (forsSlots p slot.sig).trees[id % p.k]? = some mt) :
    let leaf := ((id % p.k) <<< p.a) + slot.forsIndices.getD (id % p.k) 0
    let nodeIdx := leaf >>> h
    let parentIdx := nodeIdx >>> 1
    let isRight := (nodeIdx &&& 1) == 1
    let adrsW := loadWords 4 (Adrs.forsTree slot.idxTree slot.idxLeaf (h + 1) parentIdx).bytes
    let sib := loadWords p.wordCount (mt.auth.getD h [])
    let cur := forsTargetRoot p f1600 slots id h
    forsTargetRoot p f1600 slots id (h + 1) =
      (if isRight then shakeHWords p f1600 slot.pkSeedW adrsW sib cur
       else shakeHWords p f1600 slot.pkSeedW adrsW cur sib) := by
  have hnode : ∀ m,
      ((List.range m).foldl (fun (st : List UInt64 × Nat) j =>
        let (cur, nodeIdx) := st
        let parentIdx := nodeIdx >>> 1
        let isRight := (nodeIdx &&& 1) == 1
        let sib := loadWords p.wordCount (mt.auth.getD j [])
        let adrsW := loadWords 4 (Adrs.forsTree slot.idxTree slot.idxLeaf (j + 1) parentIdx).bytes
        let next := if isRight then shakeHWords p f1600 slot.pkSeedW adrsW sib cur
                    else shakeHWords p f1600 slot.pkSeedW adrsW cur sib
        (next, parentIdx))
        (shakeFWords p f1600 slot.pkSeedW
          (loadWords 4 (Adrs.forsTree slot.idxTree slot.idxLeaf 0 (((id % p.k) <<< p.a) + slot.forsIndices.getD (id % p.k) 0)).bytes)
          (loadWords p.wordCount mt.sk),
         ((id % p.k) <<< p.a) + slot.forsIndices.getD (id % p.k) 0)).2 =
      (((id % p.k) <<< p.a) + slot.forsIndices.getD (id % p.k) 0) >>> m := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; dsimp only; rw [ih, Nat.shiftRight_add]
  unfold forsTargetRoot; dsimp only; rw [hslot]; dsimp only; rw [hmt]; dsimp only; unfold forsClimbWords; dsimp only
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; dsimp only; rw [hnode h]

def writeBackClimb (lanesW : Nat) (active : List ClimbLane)
    (digests : Fin lanesW → List UInt64) (roots : Nat → Nat → List UInt64) :
    Nat → Nat → List UInt64 :=
  (List.range active.length).foldl (fun r i =>
    match active[i]? with
    | none => r
    | some st =>
      if h : i < lanesW then fun s t => if s = st.s ∧ t = st.t then digests ⟨i, h⟩ else r s t
      else r) roots

def batchForsClimbGo (p : Params) (lanesW : Nat) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) :
    Nat → List ClimbLane → List Nat → (Nat → Nat → List UInt64) → Nat → Nat → List UInt64
  | 0, _, _, roots => roots
  | fuel + 1, active, pending, roots =>
    if active.isEmpty then roots
    else
      let blocks : Fin lanesW → Fin KECCAK_RATE → UInt64 := fun l =>
        climbStepBlock p slots roots (active[l.val]?)
      let digests := parFirstBlock lanesW p.wordCount f1600 blocks
      let roots' := writeBackClimb lanesW active digests roots
      let kept := active.filterMap fun st =>
        if st.height + 1 < p.a then some { st with nodeIdx := st.nodeIdx >>> 1, height := st.height + 1 } else none
      let need := lanesW - kept.length
      let active' := kept ++ (pending.take need).map (mkClimbLane p slots)
      let pending' := pending.drop need
      batchForsClimbGo p lanesW f1600 slots fuel active' pending' roots'

def batchForsClimb (p : Params) (lanesW : Nat) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) (initRoots : Nat → Nat → List UInt64) :
    Nat → Nat → List UInt64 :=
  let total := slots.length * p.k
  let allIds := List.range total
  let initActive := (allIds.take lanesW).map (mkClimbLane p slots)
  let initPending := allIds.drop lanesW
  batchForsClimbGo p lanesW f1600 slots (total * p.a) initActive initPending initRoots

private def climbRem (p : Params) (active : List ClimbLane) (pending : List Nat) : Nat :=
  (active.map (fun st => p.a - st.height)).sum + pending.length * p.a

private structure ClimbPoolInv (p : Params) (lanesW : Nat) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) (total : Nat)
    (active : List ClimbLane) (pending : List Nat) (roots : Nat → Nat → List UInt64) : Prop where
  len_le : active.length ≤ lanesW
  active_nodup : (active.map (·.streamId)).Nodup
  pend_nodup : pending.Nodup
  disj : ∀ st ∈ active, st.streamId ∉ pending
  active_ok : ∀ st ∈ active,
    st.streamId < total ∧ st.s = st.streamId / p.k ∧ st.t = st.streamId % p.k ∧
    st.height < p.a ∧
    (∀ slot, slots[st.s]? = some slot →
      st.nodeIdx = ((st.t <<< p.a) + slot.forsIndices.getD st.t 0) >>> st.height)
  pend_ok : ∀ u ∈ pending, u < total
  empty_done : active = [] → pending = []
  root_ok : ∀ id, id < total →
    (∃ st ∈ active, st.streamId = id ∧ roots (id / p.k) (id % p.k) = forsTargetRoot p f1600 slots id st.height) ∨
    (id ∈ pending ∧ roots (id / p.k) (id % p.k) = forsTargetRoot p f1600 slots id 0) ∨
    ((∀ st ∈ active, st.streamId ≠ id) ∧ id ∉ pending ∧
      roots (id / p.k) (id % p.k) = forsTargetRoot p f1600 slots id p.a)

private theorem writeBackClimb_spec (p : Params) (lanesW : Nat) (active : List ClimbLane)
    (hlen : active.length ≤ lanesW)
    (hvalid : ∀ st ∈ active, st.s = st.streamId / p.k ∧ st.t = st.streamId % p.k)
    (hnodup : (active.map (·.streamId)).Nodup)
    (digests : Fin lanesW → List UInt64) (roots : Nat → Nat → List UInt64) (id : Nat) :
    (∀ i (hi : i < active.length), (active[i]'hi).streamId = id →
      writeBackClimb lanesW active digests roots (id / p.k) (id % p.k) = digests ⟨i, Nat.lt_of_lt_of_le hi hlen⟩) ∧
    ((∀ st ∈ active, st.streamId ≠ id) →
      writeBackClimb lanesW active digests roots (id / p.k) (id % p.k) = roots (id / p.k) (id % p.k)) := by
  have hst_eq : ∀ st ∈ active, (id / p.k = st.s ∧ id % p.k = st.t ↔ st.streamId = id) := by
    intro st hst; have ⟨hs, ht⟩ := hvalid st hst; constructor
    · intro ⟨h1, h2⟩
      have d1 := Nat.div_add_mod st.streamId p.k; have d2 := Nat.div_add_mod id p.k
      rw [← hs, ← ht] at d1; rw [h1, h2] at d2; omega
    · intro h; subst h; exact ⟨hs.symm, ht.symm⟩
  have huniq : ∀ i j (hi : i < active.length) (hj : j < active.length),
      (active[i]'hi).streamId = (active[j]'hj).streamId → i = j :=
    nodup_map_getElem_inj active (·.streamId) hnodup
  have hfold : ∀ k (hk : k ≤ active.length),
      let r := (List.range k).foldl (fun r i =>
        match active[i]? with
        | none => r
        | some st => if h : i < lanesW then fun s t => if s = st.s ∧ t = st.t then digests ⟨i, h⟩ else r s t else r) roots
      (∀ i (hi : i < k), (active[i]'(Nat.lt_of_lt_of_le hi hk)).streamId = id →
        r (id / p.k) (id % p.k) = digests ⟨i, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi hk) hlen⟩) ∧
      ((∀ i (hi : i < k), (active[i]'(Nat.lt_of_lt_of_le hi hk)).streamId ≠ id) →
        r (id / p.k) (id % p.k) = roots (id / p.k) (id % p.k)) := by
    intro k; induction k with
    | zero => intro _; exact ⟨(fun _ h => by omega), fun _ => rfl⟩
    | succ m ih =>
      intro hm
      have ⟨h1, h2⟩ := ih (by omega)
      have hm_lt : m < active.length := by omega
      have hm_lanes : m < lanesW := Nat.lt_of_lt_of_le hm_lt hlen
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [List.getElem?_eq_getElem hm_lt]
      simp only [hm_lanes, ↓reduceDIte]
      have hmem_m : active[m]'hm_lt ∈ active := List.getElem_mem hm_lt
      constructor
      · intro i hi hid
        by_cases him : i = m
        · subst him
          have hm_match := (hst_eq _ hmem_m).mpr hid
          simp [hm_match]
        · have hilt : i < m := by omega
          have hne : (active[m]'hm_lt).streamId ≠ id := by
            intro hm_id; exact him (huniq i m (Nat.lt_of_lt_of_le hilt (by omega)) hm_lt (hid.trans hm_id.symm))
          have hnm : ¬ (id / p.k = (active[m]'hm_lt).s ∧ id % p.k = (active[m]'hm_lt).t) :=
            fun h => hne ((hst_eq _ hmem_m).mp h)
          simp only [hnm, ↓reduceIte]
          exact h1 i hilt hid
      · intro hnone
        have hne : (active[m]'hm_lt).streamId ≠ id := hnone m (Nat.lt_succ_self m)
        have hnm : ¬ (id / p.k = (active[m]'hm_lt).s ∧ id % p.k = (active[m]'hm_lt).t) :=
          fun h => hne ((hst_eq _ hmem_m).mp h)
        simp only [hnm, ↓reduceIte]
        exact h2 (fun i hi => hnone i (Nat.lt_succ_of_lt hi))
  have ⟨hf1, hf2⟩ := hfold active.length (Nat.le_refl _)
  exact ⟨hf1, fun hnone => hf2 (fun i hi => hnone _ (List.getElem_mem hi))⟩

theorem batchForsClimb_eq (p : Params) (hv : p.Valid) (lanesW : Nat) (hlanes : 0 < lanesW)
    (f1600 : State1600 → State1600) (slots : List (CompactSlot p))
    (s t : Nat) (hs : s < slots.length) (ht : t < p.k) :
    batchForsClimb p lanesW f1600 slots (batchForsLeaves p lanesW f1600 slots) s t =
      forsTargetRoot p f1600 slots (s * p.k + t) p.a := by
  have hkpos : 0 < p.k := hv.k_pos
  have hapos : 0 < p.a := hv.a_pos
  let total := slots.length * p.k
  have hgo : ∀ (fuel : Nat) (active : List ClimbLane) (pending : List Nat) (roots : Nat → Nat → List UInt64),
      ClimbPoolInv p lanesW f1600 slots total active pending roots →
      climbRem p active pending ≤ fuel →
      ∀ id, id < total →
        batchForsClimbGo p lanesW f1600 slots fuel active pending roots (id / p.k) (id % p.k) =
          forsTargetRoot p f1600 slots id p.a := by
    intro fuel; induction fuel with
    | zero =>
      intro active pending roots hinv hrem id hid
      cases hact : active with
      | nil =>
        have hp := hinv.empty_done hact
        rcases hinv.root_ok id hid with ⟨st, hm, _, _⟩ | ⟨hm, _⟩ | ⟨_, _, hr⟩
        · rw [hact] at hm; cases hm
        · rw [hp] at hm; cases hm
        · exact hr
      | cons st0 rest =>
        have hlt := (hinv.active_ok st0 (by rw [hact]; exact List.mem_cons_self ..)).2.2.2.1
        unfold climbRem at hrem; rw [hact] at hrem; simp at hrem; omega
    | succ f ih =>
      intro active pending roots hinv hrem id hid
      unfold batchForsClimbGo
      cases hact : active with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte]
        have hp := hinv.empty_done hact
        rcases hinv.root_ok id hid with ⟨st, hm, _, _⟩ | ⟨hm, _⟩ | ⟨_, _, hr⟩
        · rw [hact] at hm; cases hm
        · rw [hp] at hm; cases hm
        · exact hr
      | cons stHead restAct =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        rw [← hact]
        let blocks : Fin lanesW → Fin KECCAK_RATE → UInt64 := fun l => climbStepBlock p slots roots (active[l.val]?)
        let digests := parFirstBlock lanesW p.wordCount f1600 blocks
        let roots' := writeBackClimb lanesW active digests roots
        let kept := active.filterMap fun st =>
          if st.height + 1 < p.a then some { st with nodeIdx := st.nodeIdx >>> 1, height := st.height + 1 } else none
        let need := lanesW - kept.length
        let refill := (pending.take need).map (mkClimbLane p slots)
        let active' := kept ++ refill
        let pending' := pending.drop need
        have hdig_ok : ∀ i (hi : i < active.length),
            let st := active[i]'hi
            digests ⟨i, Nat.lt_of_lt_of_le hi hinv.len_le⟩ = forsTargetRoot p f1600 slots st.streamId (st.height + 1) := by
          intro i hi
          let st := active[i]'hi
          have hmem : st ∈ active := List.getElem_mem hi
          have ⟨hsid, hs_eq, ht_eq, _, hni⟩ := hinv.active_ok st hmem
          have hs_lt : st.s < slots.length := by rw [hs_eq]; exact Nat.div_lt_of_lt_mul (by simpa [total, Nat.mul_comm] using hsid)
          have ht_lt : st.t < p.k := by rw [ht_eq]; exact Nat.mod_lt _ hkpos
          obtain ⟨slot, hslot⟩ : ∃ slot, slots[st.s]? = some slot := ⟨slots[st.s]'hs_lt, List.getElem?_eq_getElem hs_lt⟩
          have ht_len : st.t < (forsSlots p slot.sig).trees.length := by rw [(forsSlots p slot.sig).trees_len]; exact ht_lt
          obtain ⟨mt, hmt⟩ : ∃ mt, (forsSlots p slot.sig).trees[st.t]? = some mt := ⟨(forsSlots p slot.sig).trees[st.t]'ht_len, List.getElem?_eq_getElem ht_len⟩
          have hrcur : roots st.s st.t = forsTargetRoot p f1600 slots st.streamId st.height := by
            rcases hinv.root_ok st.streamId hsid with ⟨st', hm', heq', hr'⟩ | ⟨hmp, _⟩ | ⟨hno, _, _⟩
            · have hsame : st' = st := by
                have ⟨j, hj, hjeq⟩ := List.getElem_of_mem hm'
                have hij : j = i :=
                  nodup_map_getElem_inj active (·.streamId) hinv.active_nodup j i hj hi (by simpa [hjeq, st] using heq')
                subst hij; exact hjeq.symm
              subst hsame; simpa [hs_eq, ht_eq] using hr'
            · exact absurd hmp (hinv.disj st hmem)
            · exact absurd rfl (hno st hmem)
          have hsucc := forsTargetRoot_succ p f1600 slots st.streamId st.height slot (by simpa [← hs_eq] using hslot) mt (by simpa [← ht_eq] using hmt)
          dsimp only; rw [hsucc]
          simp only [digests, parFirstBlock, blocks, climbStepBlock, List.getElem?_eq_getElem hi,
                     hslot, hmt, hrcur, hni slot hslot, ← ht_eq, shakeHWords, st]
          split <;> rfl
        have hkept_len : kept.length ≤ active.length := List.length_filterMap_le ..
        have hkept_le_lanes : kept.length ≤ lanesW := Nat.le_trans hkept_len hinv.len_le
        have hkept_sum : (kept.map (fun st => p.a - st.height)).sum + active.length =
            (active.map (fun st => p.a - st.height)).sum := by
          have hgen : ∀ (xs : List ClimbLane), (∀ st ∈ xs, st.height < p.a) →
              ((xs.filterMap fun st => if st.height + 1 < p.a then some { st with nodeIdx := st.nodeIdx >>> 1, height := st.height + 1 } else none).map
                (fun st => p.a - st.height)).sum + xs.length =
              (xs.map (fun st => p.a - st.height)).sum := by
            intro xs; induction xs with
            | nil => intro _; simp
            | cons x rest ihx =>
              intro hlt
              have hx := hlt x (List.mem_cons_self ..)
              have hrest := ihx (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
              simp only [List.filterMap_cons, List.length_cons, List.map_cons, List.sum_cons]
              by_cases h1 : x.height + 1 < p.a
              · simp only [h1, ↓reduceIte, List.map_cons, List.sum_cons]; omega
              · simp only [h1, ↓reduceIte]; omega
          exact hgen active (fun st hst => (hinv.active_ok st hst).2.2.2.1)
        have hrefill_sum : (refill.map (fun st => p.a - st.height)).sum = (pending.take need).length * p.a := by
          have hgen : ∀ (us : List Nat), ((us.map (mkClimbLane p slots)).map (fun st => p.a - st.height)).sum = us.length * p.a := by
            intro us; induction us with
            | nil => simp
            | cons u rest ihu =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, mkClimbLane, Nat.sub_zero, ihu, Nat.succ_mul]
              omega
          exact hgen (pending.take need)
        have hrem' : climbRem p active' pending' ≤ f := by
          unfold climbRem at hrem ⊢
          have hsplit_p : (pending.take need).length + (pending.drop need).length = pending.length := by
            rw [← List.length_append, List.take_append_drop]
          have hmul : (pending.take need).length * p.a + (pending.drop need).length * p.a = pending.length * p.a := by
            rw [← Nat.add_mul, hsplit_p]
          have hact_pos : 0 < active.length := by rw [hact]; simp
          simp only [active', pending', List.map_append, List.sum_append, hrefill_sum]
          omega
        have hkept_ids_sub : ∀ st ∈ kept, ∃ st0 ∈ active, st0.streamId = st.streamId ∧ st.height = st0.height + 1 ∧ st = { st0 with nodeIdx := st0.nodeIdx >>> 1, height := st0.height + 1 } := by
          intro st hst; simp only [kept, List.mem_filterMap] at hst
          rcases hst with ⟨st0, hm0, hif⟩; split at hif
          · injection hif with heq; exact ⟨st0, hm0, by rw [← heq], by rw [← heq], heq.symm⟩
          · cases hif
        have hkept_nodup : (kept.map (·.streamId)).Nodup := by
          have hgen : ∀ (xs : List ClimbLane), (xs.map (·.streamId)).Nodup →
              ((xs.filterMap fun st => if st.height + 1 < p.a then some { st with nodeIdx := st.nodeIdx >>> 1, height := st.height + 1 } else none).map (·.streamId)).Nodup := by
            intro xs; induction xs with
            | nil => intro _; exact List.nodup_nil
            | cons x rest ihx =>
              intro hnd; simp only [List.map_cons, List.nodup_cons] at hnd
              simp only [List.filterMap_cons]
              by_cases h1 : x.height + 1 < p.a
              · simp only [h1, ↓reduceIte, List.map_cons, List.nodup_cons]
                refine ⟨?_, ihx hnd.2⟩
                intro hm; rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hyid⟩
                rw [List.mem_filterMap] at hy; rcases hy with ⟨y0, hy0, hif⟩
                split at hif
                · injection hif with hye; subst hye; exact hnd.1 (List.mem_map.mpr ⟨y0, hy0, hyid⟩)
                · cases hif
              · simp only [h1, ↓reduceIte]; exact ihx hnd.2
          exact hgen active hinv.active_nodup
        have hrefill_ids : refill.map (·.streamId) = pending.take need := by
          apply List.ext_getElem <;> simp [refill, mkClimbLane]
        have hpend_split_nd : (pending.take need).Nodup ∧ pending'.Nodup ∧ (∀ x ∈ pending.take need, ∀ y ∈ pending', x ≠ y) := by
          have hp := hinv.pend_nodup
          rw [← List.take_append_drop need pending, List.nodup_append] at hp
          exact hp
        have hinv' : ClimbPoolInv p lanesW f1600 slots total active' pending' roots' := by
          refine ⟨?_, ?_, hpend_split_nd.2.1, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [active', refill, List.length_append, List.length_map, List.length_take, need]; omega
          · simp only [active', List.map_append, hrefill_ids, List.nodup_append]
            refine ⟨hkept_nodup, hpend_split_nd.1, ?_⟩
            intro x hx y hy hxy; subst hxy
            rw [List.mem_map] at hx; rcases hx with ⟨st, hst, rfl⟩
            rcases hkept_ids_sub st hst with ⟨st0, hm0, hid0, _, _⟩
            rw [← hid0] at hy; exact hinv.disj st0 hm0 (List.mem_of_mem_take hy)
          · intro st hst hmp
            simp only [active', List.mem_append] at hst
            rcases hst with hk | hr
            · rcases hkept_ids_sub st hk with ⟨st0, hm0, hid0, _, _⟩
              rw [← hid0] at hmp; exact hinv.disj st0 hm0 (List.mem_of_mem_drop hmp)
            · simp only [refill, List.mem_map] at hr; rcases hr with ⟨u, hu, rfl⟩
              exact hpend_split_nd.2.2 u hu u hmp rfl
          · intro st hst; simp only [active', List.mem_append] at hst
            rcases hst with hk | hr
            · rcases hkept_ids_sub st hk with ⟨st0, hm0, _, _, rfl⟩
              have ⟨h1, h2, h3, h4, h5⟩ := hinv.active_ok st0 hm0
              have hlt' : st0.height + 1 < p.a := by
                simp only [kept, List.mem_filterMap] at hk
                rcases hk with ⟨st1, _, hif⟩; split at hif
                · rename_i hlt1; injection hif with hst1; have := congrArg ClimbLane.height hst1; dsimp only at this; omega
                · cases hif
              exact ⟨h1, h2, h3, hlt', fun slot hs => by dsimp only; rw [h5 slot hs, Nat.shiftRight_add]⟩
            · simp only [refill, List.mem_map] at hr; rcases hr with ⟨u, hu, rfl⟩
              exact ⟨hinv.pend_ok u (List.mem_of_mem_take hu), rfl, rfl, hapos,
                     fun slot hs => by simp only [mkClimbLane] at hs ⊢; rw [hs]; simp⟩
          · intro u hu; exact hinv.pend_ok u (List.mem_of_mem_drop hu)
          · intro hemp
            have hk0 : kept = [] := (List.append_eq_nil_iff.mp hemp).1
            have hr0 : refill = [] := (List.append_eq_nil_iff.mp hemp).2
            have hneed_pos : 0 < need := by simp only [need, hk0, List.length_nil]; omega
            simp only [refill, List.map_eq_nil_iff, List.take_eq_nil_iff] at hr0
            rcases hr0 with h0 | hp0
            · omega
            · simp [pending', hp0]
          · intro id2 hid2
            have ⟨hwb1, hwb2⟩ := writeBackClimb_spec p lanesW active hinv.len_le
              (fun st hst => ⟨(hinv.active_ok st hst).2.1, (hinv.active_ok st hst).2.2.1⟩)
              hinv.active_nodup digests roots id2
            rcases hinv.root_ok id2 hid2 with ⟨st, hm, hsid, hr⟩ | ⟨hmp, hr⟩ | ⟨hno, hnp, hr⟩
            · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
              have hr' : roots' (id2 / p.k) (id2 % p.k) = forsTargetRoot p f1600 slots id2 ((active[i]'hi).height + 1) := by
                dsimp only [roots']; rw [hwb1 i hi hsid, hdig_ok i hi, hsid]
              by_cases hlt' : (active[i]'hi).height + 1 < p.a
              · refine Or.inl ⟨{ active[i]'hi with nodeIdx := (active[i]'hi).nodeIdx >>> 1, height := (active[i]'hi).height + 1 }, ?_, hsid, hr'⟩
                simp only [active', List.mem_append, kept, List.mem_filterMap]
                exact Or.inl ⟨active[i]'hi, List.getElem_mem hi, by simp [hlt']⟩
              · have heqa : (active[i]'hi).height + 1 = p.a := by have := (hinv.active_ok _ (List.getElem_mem hi)).2.2.2.1; omega
                refine Or.inr (Or.inr ⟨?_, ?_, by rwa [heqa] at hr'⟩)
                · intro st' hst' hid'
                  simp only [active', List.mem_append] at hst'
                  rcases hst' with hk | hrf
                  · rcases hkept_ids_sub st' hk with ⟨st0, hm0, hid0, _, _⟩
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm0
                    have hij : j = i :=
                      nodup_map_getElem_inj active (·.streamId) hinv.active_nodup j i hj hi (hid0.trans (hid'.trans hsid.symm))
                    subst hij
                    simp only [kept, List.mem_filterMap] at hk
                    rcases hk with ⟨st1, hm1, hif⟩; split at hif
                    · rename_i hlt1; injection hif with hst1
                      have heq_id : st1.streamId = (active[j]'hj).streamId := by
                        have := congrArg ClimbLane.streamId hst1; dsimp only at this; rw [this, hid', ← hsid]
                      obtain ⟨j1, hj1, rfl⟩ := List.getElem_of_mem hm1
                      have hj1j : j1 = j :=
                        nodup_map_getElem_inj active (·.streamId) hinv.active_nodup j1 j hj1 hj heq_id
                      subst hj1j; exact hlt' hlt1
                    · cases hif
                  · simp only [refill, List.mem_map] at hrf; rcases hrf with ⟨u, hu, rfl⟩
                    simp only [mkClimbLane] at hid'; subst hid'
                    exact hinv.disj _ (List.getElem_mem hi) (by rw [hsid]; exact List.mem_of_mem_take hu)
                · intro hm_drop; exact hinv.disj _ (List.getElem_mem hi) (by rw [hsid]; exact List.mem_of_mem_drop hm_drop)
            · have hno : ∀ st ∈ active, st.streamId ≠ id2 := fun st hst heq => hinv.disj st hst (heq ▸ hmp)
              have hr' : roots' (id2 / p.k) (id2 % p.k) = roots (id2 / p.k) (id2 % p.k) := hwb2 hno
              rw [← List.take_append_drop need pending, List.mem_append] at hmp
              rcases hmp with htk | hdr
              · refine Or.inl ⟨mkClimbLane p slots id2, ?_, rfl, hr'.trans hr⟩
                simp only [active', refill, List.mem_append, List.mem_map]
                exact Or.inr ⟨id2, htk, rfl⟩
              · exact Or.inr (Or.inl ⟨hdr, hr'.trans hr⟩)
            · have hr' : roots' (id2 / p.k) (id2 % p.k) = roots (id2 / p.k) (id2 % p.k) := hwb2 hno
              refine Or.inr (Or.inr ⟨?_, fun hm => hnp (List.mem_of_mem_drop hm), hr'.trans hr⟩)
              intro st' hst' hid'; simp only [active', List.mem_append] at hst'
              rcases hst' with hk | hrf
              · rcases hkept_ids_sub st' hk with ⟨st0, hm0, hid0, _, _⟩
                exact hno st0 hm0 (hid0.trans hid')
              · simp only [refill, List.mem_map] at hrf; rcases hrf with ⟨u, hu, rfl⟩
                simp only [mkClimbLane] at hid'; subst hid'
                exact hnp (List.mem_of_mem_take hu)
        exact ih active' pending' roots' hinv' hrem' id hid
  unfold batchForsClimb
  let allIds := List.range total
  let initActive := (allIds.take lanesW).map (mkClimbLane p slots)
  let initPending := allIds.drop lanesW
  let initRoots := batchForsLeaves p lanesW f1600 slots
  have hinit_root : ∀ id, id < total → initRoots (id / p.k) (id % p.k) = forsTargetRoot p f1600 slots id 0 := by
    intro id hid
    have hs' : id / p.k < slots.length := Nat.div_lt_of_lt_mul (by simpa [total, Nat.mul_comm] using hid)
    have ht' : id % p.k < p.k := Nat.mod_lt _ hkpos
    have hdivmod : id / p.k * p.k + id % p.k = id := by rw [Nat.mul_comm]; exact Nat.div_add_mod id p.k
    dsimp only [initRoots]
    rw [batchForsLeaves_eq p hv lanesW hlanes f1600 slots (id / p.k) (id % p.k) hs' ht', hdivmod]
    obtain ⟨slot, hslot⟩ : ∃ slot, slots[id / p.k]? = some slot := ⟨slots[id / p.k]'hs', List.getElem?_eq_getElem hs'⟩
    have htlen : id % p.k < (forsSlots p slot.sig).trees.length := by rw [(forsSlots p slot.sig).trees_len]; exact ht'
    obtain ⟨mt, hmt⟩ : ∃ mt, (forsSlots p slot.sig).trees[id % p.k]? = some mt := ⟨(forsSlots p slot.sig).trees[id % p.k]'htlen, List.getElem?_eq_getElem htlen⟩
    simp [forsTargetRoot, forsClimbWords, forsLeafBlock, hslot, hmt, shakeFWords]
  have hnd_split : (allIds.take lanesW).Nodup ∧ initPending.Nodup ∧ (∀ x ∈ allIds.take lanesW, ∀ y ∈ initPending, x ≠ y) := by
    have hnd : allIds.Nodup := List.nodup_range
    rw [← List.take_append_drop lanesW allIds, List.nodup_append] at hnd
    exact hnd
  have hinit_inv : ClimbPoolInv p lanesW f1600 slots total initActive initPending initRoots := by
    refine ⟨?_, ?_, hnd_split.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · simp [initActive]; exact Nat.min_le_left ..
    · have : initActive.map (·.streamId) = allIds.take lanesW := by
        apply List.ext_getElem <;> simp [initActive, mkClimbLane]
      rw [this]; exact hnd_split.1
    · intro st hst hmp; simp only [initActive, List.mem_map] at hst; rcases hst with ⟨u, hu, rfl⟩
      exact hnd_split.2.2 u hu u hmp rfl
    · intro st hst; simp only [initActive, List.mem_map] at hst; rcases hst with ⟨u, hu, rfl⟩
      have hu' : u < total := List.mem_range.mp (List.mem_of_mem_take hu)
      exact ⟨hu', rfl, rfl, hapos, fun slot hs => by simp only [mkClimbLane] at hs ⊢; rw [hs]; simp⟩
    · intro u hu; exact List.mem_range.mp (List.mem_of_mem_drop hu)
    · intro hemp
      simp only [initActive, List.map_eq_nil_iff, List.take_eq_nil_iff] at hemp
      rcases hemp with h0 | ha0
      · omega
      · simp [initPending, ha0]
    · intro id hid
      have hmem : id ∈ allIds := List.mem_range.mpr hid
      rw [← List.take_append_drop lanesW allIds, List.mem_append] at hmem
      rcases hmem with htk | hdr
      · exact Or.inl ⟨mkClimbLane p slots id, List.mem_map.mpr ⟨id, htk, rfl⟩, rfl, hinit_root id hid⟩
      · exact Or.inr (Or.inl ⟨hdr, hinit_root id hid⟩)
  have hinit_rem : climbRem p initActive initPending ≤ total * p.a := by
    unfold climbRem
    have hsum : (initActive.map (fun st => p.a - st.height)).sum = (allIds.take lanesW).length * p.a := by
      have hgen : ∀ (us : List Nat), ((us.map (mkClimbLane p slots)).map (fun st => p.a - st.height)).sum = us.length * p.a := by
        intro us; induction us with
        | nil => simp
        | cons u rest ihu =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, mkClimbLane, Nat.sub_zero, ihu, Nat.succ_mul]
          omega
      exact hgen (allIds.take lanesW)
    rw [hsum, ← Nat.add_mul, ← List.length_append, List.take_append_drop]
    simp [allIds]
  have hid : s * p.k + t < total := by
    calc s * p.k + t < s * p.k + p.k := Nat.add_lt_add_left ht _
      _ = (s + 1) * p.k := by rw [Nat.succ_mul]
      _ ≤ slots.length * p.k := Nat.mul_le_mul_right p.k hs
  have hres := hgo (total * p.a) initActive initPending initRoots hinit_inv hinit_rem (s * p.k + t) hid
  have hdiv : (s * p.k + t) / p.k = s := by rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt ht, Nat.add_zero]
  have hmod : (s * p.k + t) % p.k = t := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  rw [hdiv, hmod] at hres
  exact hres

/-! ## Phase 3: Lockstep FORS Root Compression `T_k` (`batch_verify.rs` lines 349–395) -/

def batchForsCompress (p : Params) (lanesW : Nat) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) (roots : Nat → Nat → List UInt64) : Nat → List UInt64 :=
  let totalWords := p.wordCount + 4 + p.k * p.wordCount
  let inputs : Nat → List UInt64 := fun s =>
    match slots[s]? with
    | none => List.replicate totalWords 0
    | some slot =>
      let adrsW := loadWords 4 (Adrs.forsRoots slot.idxTree slot.idxLeaf).bytes
      let rootWs := ((List.range p.k).map (fun t => roots s t)).flatten
      slot.pkSeedW ++ adrsW ++ rootWs
  lockstepT lanesW p.wordCount f1600 slots.length totalWords inputs

theorem batchForsCompress_eq (p : Params) (hv : p.Valid) (hfam : p.family = .shake)
    (lanesW : Nat) (hlanes : 0 < lanesW) (oracle : SlhOracle p)
    (slots : List (CompactSlot p)) (hslots_ok : ∀ s (hs : s < slots.length),
      let sl := slots[s]'hs
      sl.pkSeedW = loadWords p.wordCount sl.vk.pkSeed ∧ sl.forsIndices = base2b sl.md p.a p.k)
    (s : Nat) (hs : s < slots.length) :
    let roots := batchForsClimb p lanesW oracle.f1600 slots (batchForsLeaves p lanesW oracle.f1600 slots)
    storeWords (batchForsCompress p lanesW oracle.f1600 slots roots s) =
      forsPkFromSigSingle p oracle (slots[s]'hs).vk.pkSeed (slots[s]'hs).idxTree (slots[s]'hs).idxLeaf
        (slots[s]'hs).md (forsSlots p (slots[s]'hs).sig) := by
  let roots := batchForsClimb p lanesW oracle.f1600 slots (batchForsLeaves p lanesW oracle.f1600 slots)
  have hroot_eq : ∀ u (hu : u < slots.length) t (ht : t < p.k),
      roots u t = forsTargetRoot p oracle.f1600 slots (u * p.k + t) p.a :=
    fun u hu t ht => batchForsClimb_eq p hv lanesW hlanes oracle.f1600 slots u t hu ht
  have hroot_len : ∀ u (hu : u < slots.length) t (ht : t < p.k), (roots u t).length = p.wordCount := by
    intro u hu t ht; rw [hroot_eq u hu t ht]
    unfold forsTargetRoot
    have hkpos := hv.k_pos
    have hdiv : (u * p.k + t) / p.k = u := by rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt ht, Nat.add_zero]
    have hmod : (u * p.k + t) % p.k = t := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    have htlen : t < (forsSlots p (slots[u]'hu).sig).trees.length := by rw [(forsSlots p (slots[u]'hu).sig).trees_len]; exact ht
    simp only [hdiv, hmod, List.getElem?_eq_getElem hu, List.getElem?_eq_getElem htlen]
    exact forsClimbWords_length ..
  unfold batchForsCompress
  have hlen_in : ∀ u, u < slots.length →
      (match slots[u]? with
       | none => List.replicate (p.wordCount + 4 + p.k * p.wordCount) 0
       | some slot =>
         slot.pkSeedW ++ loadWords 4 (Adrs.forsRoots slot.idxTree slot.idxLeaf).bytes ++
           ((List.range p.k).map fun t => roots u t).flatten).length = p.wordCount + 4 + p.k * p.wordCount := by
    intro u hu; rw [List.getElem?_eq_getElem hu]; dsimp only
    rw [List.length_append, List.length_append, (slots[u]'hu).pkSeedW_len, loadWords_length]
    have hfl : (((List.range p.k).map fun t => roots u t).flatten).length = p.k * p.wordCount := by
      have : ∀ xs ∈ (List.range p.k).map (fun t => roots u t), xs.length = p.wordCount := by
        intro xs hxs; rw [List.mem_map] at hxs; rcases hxs with ⟨t, ht, rfl⟩
        exact hroot_len u hu t (List.mem_range.mp ht)
      rw [List.length_flatten]
      have hmap_eq : ((List.range p.k).map fun t => roots u t).map List.length = List.replicate p.k p.wordCount := by
        apply List.ext_getElem <;> simp
        intro i hi; exact hroot_len u hu i hi
      rw [hmap_eq, sum_replicate_nat]
    rw [hfl]
  dsimp only
  rw [lockstepT_eq lanesW p.wordCount hlanes oracle.f1600 slots.length _ _ hlen_in s hs]
  rw [List.getElem?_eq_getElem hs]; dsimp only
  unfold forsPkFromSigSingle evalT; rw [hfam]; dsimp only [shakeTWords]
  have ⟨hpk_eq, hfi_eq⟩ := hslots_ok s hs
  congr 1; congr 1
  rw [hpk_eq]; congr 1; congr 1
  apply List.ext_getElem
  · simp
  · intro t ht1 ht2
    simp only [List.length_map, List.length_range] at ht1
    simp only [List.getElem_map, List.getElem_range]
    have htlen : t < (forsSlots p (slots[s]'hs).sig).trees.length := by rw [(forsSlots p (slots[s]'hs).sig).trees_len]; exact ht1
    rw [List.getElem?_eq_getElem htlen]; dsimp only
    rw [hroot_eq s hs t ht1]
    unfold forsTargetRoot
    have hkpos := hv.k_pos
    have hdiv : (s * p.k + t) / p.k = s := by rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt ht1, Nat.add_zero]
    have hmod : (s * p.k + t) % p.k = t := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht1]
    simp only [hdiv, hmod, List.getElem?_eq_getElem hs, List.getElem?_eq_getElem htlen, hpk_eq, hfi_eq]
    rw [← storeWords_forsClimbWords p hfam oracle, loadWords_storeWords p.wordCount _ (forsClimbWords_length ..)]

/-! ## Phase 4a: Counting-Sorted WOTS+ Chains with `minLeft`-Step `parFirstBlockIter` -/

def countingSortChains (nValid wotsLen : Nat) (starts : Nat → Nat → Nat) : List (Nat × Nat) :=
  (List.range 15).flatMap fun idx =>
    let targetSteps := 15 - idx
    (List.range nValid).flatMap fun s =>
      (List.range wotsLen).filterMap fun c =>
        if 15 - starts s c == targetSteps then some (s, c) else none

theorem mem_countingSortChains_iff (nValid wotsLen : Nat) (starts : Nat → Nat → Nat) (s c : Nat) :
    (s, c) ∈ countingSortChains nValid wotsLen starts ↔
      s < nValid ∧ c < wotsLen ∧ starts s c < 15 := by
  unfold countingSortChains
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨idx, hidx, s', hs', c', hc', hif⟩
    split at hif
    · rename_i heq; injection hif with hp
      have ⟨hs_eq, hc_eq⟩ := Prod.mk.inj hp; subst hs_eq; subst hc_eq
      simp only [beq_iff_eq] at heq; exact ⟨hs', hc', by omega⟩
    · cases hif
  · rintro ⟨hs, hc, hlt⟩
    exact ⟨starts s c, hlt, s, hs, c, hc, by simp⟩

theorem countingSortChains_nodup (nValid wotsLen : Nat) (starts : Nat → Nat → Nat) :
    (countingSortChains nValid wotsLen starts).Nodup := by
  unfold countingSortChains; apply nodup_flatMap_of
  · intro idx _; apply nodup_flatMap_of
    · intro s _
      have hfm : ∀ (cs : List Nat), cs.Nodup →
          (cs.filterMap fun c => if 15 - starts s c == 15 - idx then some (s, c) else none).Nodup := by
        intro cs; induction cs with
        | nil => intro _; exact List.nodup_nil
        | cons c rest ih =>
          intro hnd; have ⟨hnm, hndr⟩ := List.nodup_cons.mp hnd; simp only [List.filterMap_cons]
          split
          · exact ih hndr
          · rename_i b hfb; rw [List.nodup_cons]; refine ⟨?_, ih hndr⟩
            split at hfb
            · injection hfb with hfb; subst hfb
              intro hmem; rw [List.mem_filterMap] at hmem; rcases hmem with ⟨c', hc', hif⟩
              split at hif
              · injection hif with hp; have := (Prod.mk.inj hp).2; subst this; exact hnm hc'
              · cases hif
            · cases hfb
      exact hfm _ List.nodup_range
    · refine List.Pairwise.imp ?_ (pairwise_lt_range nValid)
      intro s1 s2 hlt x hx1 hx2; rw [List.mem_filterMap] at hx1 hx2
      rcases hx1 with ⟨c1, _, h1⟩; rcases hx2 with ⟨c2, _, h2⟩
      split at h1
      · split at h2
        · injection h1 with h1; injection h2 with h2; subst h1; have := (Prod.mk.inj h2).1; omega
        · cases h2
      · cases h1
  · have hpw : (List.range 15).Pairwise (fun i1 i2 => i1 < i2 ∧ i2 < 15) := by
      have h1 := pairwise_lt_range 15; rw [List.pairwise_iff_getElem] at h1 ⊢
      intro a b ha hb hab; exact ⟨h1 a b ha hb hab, by simpa using hb⟩
    refine List.Pairwise.imp ?_ hpw
    intro i1 i2 ⟨hlt, hi2⟩ x hx1 hx2; rw [List.mem_flatMap] at hx1 hx2
    rcases hx1 with ⟨s1, _, hx1⟩; rcases hx2 with ⟨s2, _, hx2⟩; rw [List.mem_filterMap] at hx1 hx2
    rcases hx1 with ⟨c1, _, h1⟩; rcases hx2 with ⟨c2, _, h2⟩
    split at h1
    · rename_i e1
      split at h2
      · rename_i e2
        injection h1 with h1; injection h2 with h2; subst h1
        have ⟨hs, hc⟩ := Prod.mk.inj h2; subst hs; subst hc; simp only [beq_iff_eq] at e1 e2; omega
      · cases h2
    · cases h1

structure ChainSlot where
  s : Nat
  c : Nat
  curHash : Nat
  left : Nat
deriving DecidableEq, Repr

def mkChainSlot (starts : Nat → Nat → Nat) (pair : Nat × Nat) : ChainSlot :=
  { s := pair.1, c := pair.2, curHash := starts pair.1 pair.2, left := 15 - starts pair.1 pair.2 }

def mkChainBlock (p : Params) (slots : List (CompactSlot p))
    (layer : Nat) (layerTrees layerLeaves : Nat → Nat)
    (initWots : Nat → Nat → List UInt64) (st : ChainSlot) : Fin KECCAK_RATE → UInt64 :=
  match slots[st.s]? with
  | none => firstBlockState []
  | some slot =>
    let adrsW := loadWords 4 (Adrs.wotsHash layer (layerTrees st.s) (layerLeaves st.s) st.c st.curHash).bytes
    firstBlockState (slot.pkSeedW ++ adrsW ++ initWots st.s st.c)

def extractBlockDigest (outW atPos : Nat) (blk : Fin KECCAK_RATE → UInt64) : List UInt64 :=
  (List.range outW).map fun j =>
    if h : atPos + j < KECCAK_RATE then blk ⟨atPos + j, h⟩ else 0

theorem extractBlockDigest_firstBlockState (p : Params) (hv : p.Valid)
    (pkSeedW adrsW valW : List UInt64)
    (hpk : pkSeedW.length = p.wordCount) (hadrs : adrsW.length = 4) (hval : valW.length = p.wordCount) :
    extractBlockDigest p.wordCount (p.wordCount + 4)
      (firstBlockState (pkSeedW ++ adrsW ++ valW)) = valW := by
  have hrate : p.wordCount + 4 + p.wordCount < KECCAK_RATE - 1 := by
    have := hv.shake_h_fits_rate; have := hv.wordCount_pos; unfold KECCAK_RATE; omega
  have hlen : (pkSeedW ++ adrsW ++ valW).length = p.wordCount + 4 + p.wordCount := by
    simp [hpk, hadrs, hval, Nat.add_assoc]
  apply List.ext_getElem
  · simp [extractBlockDigest, hval]
  · intro j hj1 hj2
    simp only [extractBlockDigest, List.length_map, List.length_range] at hj1
    simp only [extractBlockDigest, List.getElem_map, List.getElem_range]
    have hlt : p.wordCount + 4 + j < KECCAK_RATE := by omega
    simp only [hlt, ↓reduceDIte, firstBlockState, hlen]
    have hne1 : p.wordCount + 4 + j ≠ p.wordCount + 4 + p.wordCount := by omega
    have hne2 : p.wordCount + 4 + j ≠ KECCAK_RATE - 1 := by omega
    simp only [hne1, hne2, ↓reduceIte, List.getD_eq_getElem?_getD]
    have hge1 : (pkSeedW ++ adrsW).length ≤ p.wordCount + 4 + j := by simp [hpk, hadrs]
    rw [List.getElem?_append_right hge1]
    have hsub : p.wordCount + 4 + j - (pkSeedW ++ adrsW).length = j := by simp [hpk, hadrs]
    rw [hsub, List.getElem?_eq_getElem hj2, Option.getD_some]

def minPoolLeft (active : List (ChainSlot × (Fin KECCAK_RATE → UInt64))) : Nat :=
  active.foldl (fun acc x => min acc x.1.left) 16

theorem minPoolLeft_le (active : List (ChainSlot × (Fin KECCAK_RATE → UInt64)))
    (x : ChainSlot × (Fin KECCAK_RATE → UInt64)) (hx : x ∈ active) :
    minPoolLeft active ≤ x.1.left := by
  unfold minPoolLeft
  have hgen : ∀ (xs : List (ChainSlot × (Fin KECCAK_RATE → UInt64))) (acc : Nat), x ∈ xs →
      xs.foldl (fun a y => min a y.1.left) acc ≤ x.1.left := by
    intro xs; induction xs with
    | nil => intro _ hm; cases hm
    | cons y rest ih =>
      intro acc hm; simp only [List.foldl_cons]
      rcases List.mem_cons.mp hm with rfl | hrest
      · have hmono : ∀ (ys : List (ChainSlot × (Fin KECCAK_RATE → UInt64))) (a0 : Nat),
            ys.foldl (fun a z => min a z.1.left) a0 ≤ a0 := by
          intro ys; induction ys with
          | nil => intro _; exact Nat.le_refl _
          | cons z zs ihz => intro a0; simp only [List.foldl_cons]; exact Nat.le_trans (ihz _) (Nat.min_le_left _ _)
        exact Nat.le_trans (hmono rest _) (Nat.min_le_right _ _)
      · exact ih _ hrest
  exact hgen active 16 hx

theorem minPoolLeft_pos (active : List (ChainSlot × (Fin KECCAK_RATE → UInt64)))
    (hpos : ∀ x ∈ active, 0 < x.1.left) : 0 < minPoolLeft active := by
  unfold minPoolLeft
  have hgen : ∀ (xs : List (ChainSlot × (Fin KECCAK_RATE → UInt64))) (acc : Nat), 0 < acc →
      (∀ x ∈ xs, 0 < x.1.left) → 0 < xs.foldl (fun a y => min a y.1.left) acc := by
    intro xs; induction xs with
    | nil => intro acc ha _; exact ha
    | cons y rest ih =>
      intro acc ha hp; simp only [List.foldl_cons]
      exact ih _ (Nat.lt_min.mpr ⟨ha, hp y (List.mem_cons_self ..)⟩) (fun z hz => hp z (List.mem_cons_of_mem _ hz))
  exact hgen active 16 (by decide) hpos

def wotsTargetEnd (p : Params) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) (layer : Nat) (layerTrees layerLeaves : Nat → Nat)
    (starts : Nat → Nat → Nat) (initWots : Nat → Nat → List UInt64) (s c : Nat) : List UInt64 :=
  match slots[s]? with
  | none => []
  | some slot =>
    wotsChainWords p f1600 slot.pkSeedW layer (layerTrees s) (layerLeaves s) c
      (starts s c) (15 - starts s c) (initWots s c)

def writeBackWots (p : Params) (advanced : List (ChainSlot × (Fin KECCAK_RATE → UInt64)))
    (minLeft : Nat) (out : Nat → Nat → List UInt64) : Nat → Nat → List UInt64 :=
  advanced.foldl (fun cur x =>
    if x.1.left - minLeft == 0 then
      let dig := extractBlockDigest p.wordCount (p.wordCount + 4) x.2
      fun s c => if s = x.1.s ∧ c = x.1.c then dig else cur s c
    else cur) out

def wotsPoolGo (p : Params) (lanesW : Nat) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) (layer : Nat) (layerTrees layerLeaves : Nat → Nat)
    (starts : Nat → Nat → Nat) (initWots : Nat → Nat → List UInt64) :
    Nat → List (ChainSlot × (Fin KECCAK_RATE → UInt64)) → List (Nat × Nat) →
    (Nat → Nat → List UInt64) → Nat → Nat → List UInt64
  | 0, _, _, out => out
  | fuel + 1, active, pending, out =>
    if active.isEmpty then out
    else
      let minLeft := minPoolLeft active
      let blocks : Fin lanesW → Fin KECCAK_RATE → UInt64 := fun l =>
        match active[l.val]? with | some x => x.2 | none => firstBlockState []
      let blocks1 := parFirstBlockIter lanesW p.wordCount (p.wordCount + 4) (p.wordCount + 3)
        f1600 blocks (UInt64.ofNat 1 <<< 56) minLeft
      let advanced : List (ChainSlot × (Fin KECCAK_RATE → UInt64)) :=
        (List.range active.length).filterMap fun i =>
          match active[i]? with
          | none => none
          | some x => if h : i < lanesW then some (x.1, blocks1 ⟨i, h⟩) else none
      let out' := writeBackWots p advanced minLeft out
      let kept := advanced.filterMap fun x =>
        if x.1.left - minLeft == 0 then none
        else some ({ x.1 with curHash := x.1.curHash + minLeft, left := x.1.left - minLeft }, x.2)
      let need := lanesW - kept.length
      let refill := (pending.take need).map fun pr =>
        let st := mkChainSlot starts pr
        (st, mkChainBlock p slots layer layerTrees layerLeaves initWots st)
      let active' := kept ++ refill
      let pending' := pending.drop need
      wotsPoolGo p lanesW f1600 slots layer layerTrees layerLeaves starts initWots fuel active' pending' out'

def batchWotsChains (p : Params) (lanesW : Nat) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) (layer : Nat) (layerTrees layerLeaves : Nat → Nat)
    (starts : Nat → Nat → Nat) (initWots : Nat → Nat → List UInt64) :
    Nat → Nat → List UInt64 :=
  let order := countingSortChains slots.length p.wotsLen starts
  let initActive := (order.take lanesW).map fun pr =>
    let st := mkChainSlot starts pr
    (st, mkChainBlock p slots layer layerTrees layerLeaves initWots st)
  let initPending := order.drop lanesW
  wotsPoolGo p lanesW f1600 slots layer layerTrees layerLeaves starts initWots
    (order.length * 15) initActive initPending initWots

private def wotsPoolRem (starts : Nat → Nat → Nat)
    (active : List (ChainSlot × (Fin KECCAK_RATE → UInt64))) (pending : List (Nat × Nat)) : Nat :=
  (active.map (fun x => x.1.left)).sum + (pending.map (fun pr => 15 - starts pr.1 pr.2)).sum

private structure WotsPoolInv (p : Params) (lanesW : Nat) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) (layer : Nat) (layerTrees layerLeaves : Nat → Nat)
    (starts : Nat → Nat → Nat) (initWots : Nat → Nat → List UInt64)
    (active : List (ChainSlot × (Fin KECCAK_RATE → UInt64))) (pending : List (Nat × Nat))
    (out : Nat → Nat → List UInt64) : Prop where
  len_le : active.length ≤ lanesW
  active_nodup : (active.map (fun x => (x.1.s, x.1.c))).Nodup
  pend_nodup : pending.Nodup
  disj : ∀ x ∈ active, (x.1.s, x.1.c) ∉ pending
  active_ok : ∀ x ∈ active,
    x.1.s < slots.length ∧ x.1.c < p.wotsLen ∧
    0 < x.1.left ∧ x.1.curHash + x.1.left = 15 ∧ starts x.1.s x.1.c ≤ x.1.curHash ∧
    (∀ slot, slots[x.1.s]? = some slot →
      x.2 = firstBlockState
        (slot.pkSeedW ++
         loadWords 4 (Adrs.wotsHash layer (layerTrees x.1.s) (layerLeaves x.1.s) x.1.c x.1.curHash).bytes ++
         wotsChainWords p f1600 slot.pkSeedW layer (layerTrees x.1.s) (layerLeaves x.1.s) x.1.c
           (starts x.1.s x.1.c) (x.1.curHash - starts x.1.s x.1.c) (initWots x.1.s x.1.c)))
  pend_ok : ∀ pr ∈ pending, pr.1 < slots.length ∧ pr.2 < p.wotsLen ∧ starts pr.1 pr.2 < 15
  empty_done : active = [] → pending = []
  done_ok : ∀ s c, s < slots.length → c < p.wotsLen →
    (s, c) ∉ pending → (∀ x ∈ active, (x.1.s, x.1.c) ≠ (s, c)) →
    out s c = wotsTargetEnd p f1600 slots layer layerTrees layerLeaves starts initWots s c

private theorem writeBackWots_spec (p : Params) (advanced : List (ChainSlot × (Fin KECCAK_RATE → UInt64)))
    (minLeft : Nat) (out : Nat → Nat → List UInt64)
    (hnodup : (advanced.map (fun x => (x.1.s, x.1.c))).Nodup) (s c : Nat) :
    (∀ x ∈ advanced, x.1.s = s → x.1.c = c → x.1.left - minLeft = 0 →
      writeBackWots p advanced minLeft out s c = extractBlockDigest p.wordCount (p.wordCount + 4) x.2) ∧
    ((∀ x ∈ advanced, x.1.s = s → x.1.c = c → x.1.left - minLeft ≠ 0) →
      writeBackWots p advanced minLeft out s c = out s c) := by
  unfold writeBackWots
  induction advanced generalizing out with
  | nil => exact ⟨(fun _ hm => by cases hm), fun _ => rfl⟩
  | cons y rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    simp only [List.foldl_cons]
    by_cases hy0 : y.1.left - minLeft = 0
    · simp only [hy0, beq_self_eq_true, ↓reduceIte]
      let dig := extractBlockDigest p.wordCount (p.wordCount + 4) y.2
      let out1 : Nat → Nat → List UInt64 := fun s' c' => if s' = y.1.s ∧ c' = y.1.c then dig else out s' c'
      have ⟨h1, h2⟩ := ih out1 hnodup.2
      constructor
      · intro x hx hxs hxc hx0
        rcases List.mem_cons.mp hx with rfl | hrest
        · have hno_rest : ∀ z ∈ rest, z.1.s = s → z.1.c = c → z.1.left - minLeft ≠ 0 := by
            intro z hz hzs hzc _
            exact hnodup.1 (List.mem_map.mpr ⟨z, hz, Prod.ext (hzs.trans hxs.symm) (hzc.trans hxc.symm)⟩)
          rw [h2 hno_rest]; simp [out1, hxs, hxc, dig]
        · exact h1 x hrest hxs hxc hx0
      · intro hnone
        have hne : ¬ (s = y.1.s ∧ c = y.1.c) := fun ⟨hs, hc⟩ => hnone y (List.mem_cons_self ..) hs.symm hc.symm hy0
        rw [h2 (fun z hz => hnone z (List.mem_cons_of_mem _ hz))]; simp [out1, hne]
    · have hbf : (y.1.left - minLeft == 0) = false := by simp only [beq_eq_false_iff_ne]; exact hy0
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have ⟨h1, h2⟩ := ih out hnodup.2
      constructor
      · intro x hx hxs hxc hx0
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact absurd hx0 hy0
        · exact h1 x hrest hxs hxc hx0
      · intro hnone; exact h2 (fun z hz => hnone z (List.mem_cons_of_mem _ hz))

theorem batchWotsChains_eq (p : Params) (hv : p.Valid) (lanesW : Nat) (hlanes : 0 < lanesW)
    (f1600 : State1600 → State1600) (slots : List (CompactSlot p))
    (layer : Nat) (layerTrees layerLeaves : Nat → Nat)
    (starts : Nat → Nat → Nat) (initWots : Nat → Nat → List UInt64)
    (hstarts : ∀ s c, s < slots.length → c < p.wotsLen → starts s c < 16)
    (hinit : ∀ s c, s < slots.length → c < p.wotsLen → (initWots s c).length = p.wordCount)
    (s c : Nat) (hs : s < slots.length) (hc : c < p.wotsLen) :
    batchWotsChains p lanesW f1600 slots layer layerTrees layerLeaves starts initWots s c =
      wotsTargetEnd p f1600 slots layer layerTrees layerLeaves starts initWots s c := by
  have hgo : ∀ (fuel : Nat) (active : List (ChainSlot × (Fin KECCAK_RATE → UInt64)))
      (pending : List (Nat × Nat)) (out : Nat → Nat → List UInt64),
      WotsPoolInv p lanesW f1600 slots layer layerTrees layerLeaves starts initWots active pending out →
      wotsPoolRem starts active pending ≤ fuel →
      ∀ s' c', s' < slots.length → c' < p.wotsLen →
        wotsPoolGo p lanesW f1600 slots layer layerTrees layerLeaves starts initWots fuel active pending out s' c' =
          wotsTargetEnd p f1600 slots layer layerTrees layerLeaves starts initWots s' c' := by
    intro fuel; induction fuel with
    | zero =>
      intro active pending out hinv hrem s' c' hs' hc'
      cases hact : active with
      | nil =>
        have hp := hinv.empty_done hact
        exact hinv.done_ok s' c' hs' hc' (by simp [hp]) (fun _ hm => by rw [hact] at hm; cases hm)
      | cons x0 rest =>
        have hpos := (hinv.active_ok x0 (by rw [hact]; exact List.mem_cons_self ..)).2.2.1
        unfold wotsPoolRem at hrem; rw [hact] at hrem; simp at hrem; omega
    | succ f ih =>
      intro active pending out hinv hrem s' c' hs' hc'
      unfold wotsPoolGo
      cases hact : active with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte]
        have hp := hinv.empty_done hact
        exact hinv.done_ok s' c' hs' hc' (by simp [hp]) (fun _ hm => by rw [hact] at hm; cases hm)
      | cons xHead restAct =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        rw [← hact]
        let minLeft := minPoolLeft active
        have hmin_pos : 0 < minLeft := minPoolLeft_pos active (fun x hx => (hinv.active_ok x hx).2.2.1)
        let blocks : Fin lanesW → Fin KECCAK_RATE → UInt64 := fun l =>
          match active[l.val]? with | some x => x.2 | none => firstBlockState []
        let blocks1 := parFirstBlockIter lanesW p.wordCount (p.wordCount + 4) (p.wordCount + 3)
          f1600 blocks (UInt64.ofNat 1 <<< 56) minLeft
        let advanced : List (ChainSlot × (Fin KECCAK_RATE → UInt64)) :=
          (List.range active.length).filterMap fun i =>
            match active[i]? with
            | none => none
            | some x => if h : i < lanesW then some (x.1, blocks1 ⟨i, h⟩) else none
        have hadv_eq : advanced = (List.range active.length).map fun i =>
            if h : i < active.length then ((active[i]'h).1, blocks1 ⟨i, Nat.lt_of_lt_of_le h hinv.len_le⟩)
            else ({ s := 0, c := 0, curHash := 0, left := 0 }, firstBlockState []) := by
          have hgen : ∀ k, k ≤ active.length →
              ((List.range k).filterMap fun i =>
                match active[i]? with
                | none => none
                | some x => if h : i < lanesW then some (x.1, blocks1 ⟨i, h⟩) else none) =
              (List.range k).map fun i =>
                if h : i < active.length then ((active[i]'h).1, blocks1 ⟨i, Nat.lt_of_lt_of_le h hinv.len_le⟩)
                else ({ s := 0, c := 0, curHash := 0, left := 0 }, firstBlockState []) := by
            intro k; induction k with
            | zero => intro _; rfl
            | succ m ihm =>
              intro hm
              have hml : m < active.length := by omega
              have hmlw : m < lanesW := Nat.lt_of_lt_of_le hml hinv.len_le
              rw [List.range_succ, List.filterMap_append, List.map_append, ihm (by omega)]
              simp [hml, hmlw]
          exact hgen active.length (Nat.le_refl _)
        have hadv_map_fst : advanced.map Prod.fst = active.map Prod.fst := by
          rw [hadv_eq, List.map_map]
          apply List.ext_getElem <;> simp
          intro i hi; simp [hi]
        have hadv_len : advanced.length = active.length := by
          have := congrArg List.length hadv_map_fst; simpa using this
        have hadv_nodup : (advanced.map (fun x => (x.1.s, x.1.c))).Nodup := by
          have : advanced.map (fun x => (x.1.s, x.1.c)) = active.map (fun x => (x.1.s, x.1.c)) := by
            have h := congrArg (List.map (fun (st : ChainSlot) => (st.s, st.c))) hadv_map_fst
            rw [List.map_map, List.map_map] at h; exact h
          rw [this]; exact hinv.active_nodup
        have hadv_ok : ∀ x ∈ advanced,
            x.1.s < slots.length ∧ x.1.c < p.wotsLen ∧
            minLeft ≤ x.1.left ∧ x.1.curHash + x.1.left = 15 ∧ starts x.1.s x.1.c ≤ x.1.curHash ∧
            (x.1.s, x.1.c) ∉ pending ∧
            (∀ slot, slots[x.1.s]? = some slot →
              x.2 = firstBlockState
                (slot.pkSeedW ++
                 loadWords 4 (Adrs.wotsHash layer (layerTrees x.1.s) (layerLeaves x.1.s) x.1.c (x.1.curHash + minLeft)).bytes ++
                 wotsChainWords p f1600 slot.pkSeedW layer (layerTrees x.1.s) (layerLeaves x.1.s) x.1.c
                   (starts x.1.s x.1.c) (x.1.curHash + minLeft - starts x.1.s x.1.c) (initWots x.1.s x.1.c))) := by
          intro x hx; rw [hadv_eq, List.mem_map] at hx
          rcases hx with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
          simp only [hi, ↓reduceDIte]
          let y := active[i]'hi
          have hy_mem : y ∈ active := List.getElem_mem hi
          have ⟨hys, hyc, _, hysum, hyge, hyblk⟩ := hinv.active_ok y hy_mem
          have hmin_le : minLeft ≤ y.1.left := minPoolLeft_le active y hy_mem
          refine ⟨hys, hyc, hmin_le, hysum, hyge, hinv.disj y hy_mem, ?_⟩
          intro slot hslot
          let curValW := wotsChainWords p f1600 slot.pkSeedW layer (layerTrees y.1.s) (layerLeaves y.1.s) y.1.c
            (starts y.1.s y.1.c) (y.1.curHash - starts y.1.s y.1.c) (initWots y.1.s y.1.c)
          have hcur_len : curValW.length = p.wordCount :=
            wotsChainWords_length p f1600 _ _ _ _ _ _ _ _ (hinit y.1.s y.1.c hys hyc)
          have hblk_i : blocks ⟨i, Nat.lt_of_lt_of_le hi hinv.len_le⟩ =
              firstBlockState (slot.pkSeedW ++
                loadWords 4 (Adrs.wotsHash layer (layerTrees y.1.s) (layerLeaves y.1.s) y.1.c y.1.curHash).bytes ++ curValW) := by
            simp only [blocks, List.getElem?_eq_getElem hi]; exact hyblk slot hslot
          have hiter := parFirstBlockIter_wots_lane p hv lanesW f1600 blocks ⟨i, Nat.lt_of_lt_of_le hi hinv.len_le⟩
            slot.pkSeedW curValW slot.pkSeedW_len hcur_len layer (layerTrees y.1.s) (layerLeaves y.1.s) y.1.c
            y.1.curHash minLeft (by omega) hblk_i
          dsimp only [blocks1]; rw [hiter]
          have hadd : starts y.1.s y.1.c + (y.1.curHash - starts y.1.s y.1.c) = y.1.curHash := by omega
          have hadd2 : y.1.curHash - starts y.1.s y.1.c + minLeft = y.1.curHash + minLeft - starts y.1.s y.1.c := by omega
          have hw := wotsChainWords_add p f1600 slot.pkSeedW layer (layerTrees y.1.s) (layerLeaves y.1.s) y.1.c
            (starts y.1.s y.1.c) (y.1.curHash - starts y.1.s y.1.c) minLeft (initWots y.1.s y.1.c)
          rw [hadd, hadd2] at hw
          dsimp only [curValW]; rw [hw]
        let out' := writeBackWots p advanced minLeft out
        let kept := advanced.filterMap fun x =>
          if x.1.left - minLeft == 0 then none
          else some ({ x.1 with curHash := x.1.curHash + minLeft, left := x.1.left - minLeft }, x.2)
        let need := lanesW - kept.length
        let refill := (pending.take need).map fun pr =>
          let st := mkChainSlot starts pr
          (st, mkChainBlock p slots layer layerTrees layerLeaves initWots st)
        let active' := kept ++ refill
        let pending' := pending.drop need
        have hkept_len : kept.length ≤ lanesW := Nat.le_trans (List.length_filterMap_le ..) (by rw [hadv_len]; exact hinv.len_le)
        have hkept_sum : (kept.map (fun x => x.1.left)).sum + advanced.length * minLeft =
            (advanced.map (fun x => x.1.left)).sum := by
          have hgen : ∀ (xs : List (ChainSlot × (Fin KECCAK_RATE → UInt64))), (∀ x ∈ xs, minLeft ≤ x.1.left) →
              ((xs.filterMap fun x => if x.1.left - minLeft == 0 then none
                else some ({ x.1 with curHash := x.1.curHash + minLeft, left := x.1.left - minLeft }, x.2)).map
                (fun x => x.1.left)).sum + xs.length * minLeft =
              (xs.map (fun x => x.1.left)).sum := by
            intro xs; induction xs with
            | nil => intro _; simp
            | cons x rest ihx =>
              intro hml
              have hx := hml x (List.mem_cons_self ..)
              have hrest := ihx (fun y hy => hml y (List.mem_cons_of_mem _ hy))
              simp only [List.filterMap_cons, List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
              by_cases h0 : x.1.left - minLeft = 0
              · simp only [h0, beq_self_eq_true, ↓reduceIte]; dsimp only at hrest ⊢; omega
              · have hbf : (x.1.left - minLeft == 0) = false := by simp only [beq_eq_false_iff_ne]; exact h0
                simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]; dsimp only at hrest ⊢; omega
          exact hgen advanced (fun x hx => (hadv_ok x hx).2.2.1)
        have hadv_sum_eq : (advanced.map (fun x => x.1.left)).sum = (active.map (fun x => x.1.left)).sum := by
          have h := congrArg (fun xs => (xs.map ChainSlot.left).sum) hadv_map_fst
          rw [List.map_map, List.map_map] at h; exact h
        have hrefill_sum : (refill.map (fun x => x.1.left)).sum = ((pending.take need).map (fun pr => 15 - starts pr.1 pr.2)).sum := by
          simp only [refill, List.map_map]; rfl
        have hrem' : wotsPoolRem starts active' pending' ≤ f := by
          unfold wotsPoolRem at hrem ⊢
          have hps : ((pending.take need).map (fun pr => 15 - starts pr.1 pr.2)).sum +
              ((pending.drop need).map (fun pr => 15 - starts pr.1 pr.2)).sum =
              (pending.map (fun pr => 15 - starts pr.1 pr.2)).sum := by
            rw [← List.sum_append, ← List.map_append, List.take_append_drop]
          have hact_pos : 0 < active.length := by rw [hact]; simp
          have hdrop_pos : 0 < active.length * minLeft := Nat.mul_pos hact_pos hmin_pos
          simp only [active', pending', List.map_append, List.sum_append, hrefill_sum]
          rw [hadv_sum_eq, hadv_len] at hkept_sum; omega
        have hkept_sub : ∀ x ∈ kept, ∃ x0 ∈ advanced, x0.1.left - minLeft ≠ 0 ∧
            x = ({ x0.1 with curHash := x0.1.curHash + minLeft, left := x0.1.left - minLeft }, x0.2) := by
          intro x hx; simp only [kept, List.mem_filterMap] at hx
          rcases hx with ⟨x0, hm0, hif⟩; split at hif
          · cases hif
          · rename_i hne; injection hif with heq
            exact ⟨x0, hm0, by simp only [beq_iff_eq] at hne; exact hne, heq.symm⟩
        have hkept_nodup : (kept.map (fun x => (x.1.s, x.1.c))).Nodup := by
          have hgen : ∀ (xs : List (ChainSlot × (Fin KECCAK_RATE → UInt64))), (xs.map (fun x => (x.1.s, x.1.c))).Nodup →
              ((xs.filterMap fun x => if x.1.left - minLeft == 0 then none
                else some ({ x.1 with curHash := x.1.curHash + minLeft, left := x.1.left - minLeft }, x.2)).map
                (fun x => (x.1.s, x.1.c))).Nodup := by
            intro xs; induction xs with
            | nil => intro _; exact List.nodup_nil
            | cons x rest ihx =>
              intro hnd; simp only [List.map_cons, List.nodup_cons] at hnd
              simp only [List.filterMap_cons]
              by_cases h0 : x.1.left - minLeft = 0
              · simp only [h0, beq_self_eq_true, ↓reduceIte]; exact ihx hnd.2
              · have hbf : (x.1.left - minLeft == 0) = false := by simp only [beq_eq_false_iff_ne]; exact h0
                simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.nodup_cons]
                refine ⟨?_, ihx hnd.2⟩
                intro hm; rw [List.mem_map] at hm; rcases hm with ⟨y, hy, hyid⟩
                rw [List.mem_filterMap] at hy; rcases hy with ⟨y0, hy0, hif⟩
                split at hif
                · cases hif
                · injection hif with hye; subst hye; exact hnd.1 (List.mem_map.mpr ⟨y0, hy0, hyid⟩)
          exact hgen advanced hadv_nodup
        have hrefill_ids : refill.map (fun x => (x.1.s, x.1.c)) = pending.take need := by
          simp only [refill, List.map_map]
          have : (fun (pr : Nat × Nat) => ((mkChainSlot starts pr).s, (mkChainSlot starts pr).c)) = id := by
            funext ⟨a, b⟩; rfl
          change (pending.take need).map (fun pr => ((mkChainSlot starts pr).s, (mkChainSlot starts pr).c)) = pending.take need
          rw [this, List.map_id]
        have hpend_split_nd : (pending.take need).Nodup ∧ pending'.Nodup ∧ (∀ x ∈ pending.take need, ∀ y ∈ pending', x ≠ y) := by
          have hp := hinv.pend_nodup
          rw [← List.take_append_drop need pending, List.nodup_append] at hp
          exact hp
        have hinv' : WotsPoolInv p lanesW f1600 slots layer layerTrees layerLeaves starts initWots active' pending' out' := by
          refine ⟨?_, ?_, hpend_split_nd.2.1, ?_, ?_, ?_, ?_, ?_⟩
          · simp only [active', refill, List.length_append, List.length_map, List.length_take, need]; omega
          · simp only [active', List.map_append, hrefill_ids, List.nodup_append]
            refine ⟨hkept_nodup, hpend_split_nd.1, ?_⟩
            intro p1 hp1 p2 hp2 hpeq; subst hpeq
            rw [List.mem_map] at hp1; rcases hp1 with ⟨x, hx, rfl⟩
            rcases hkept_sub x hx with ⟨x0, hm0, _, rfl⟩
            exact (hadv_ok x0 hm0).2.2.2.2.2.1 (List.mem_of_mem_take hp2)
          · intro x hx hmp; simp only [active', List.mem_append] at hx
            rcases hx with hk | hr
            · rcases hkept_sub x hk with ⟨x0, hm0, _, rfl⟩
              exact (hadv_ok x0 hm0).2.2.2.2.2.1 (List.mem_of_mem_drop hmp)
            · simp only [refill, List.mem_map] at hr; rcases hr with ⟨pr, hpr, rfl⟩
              exact hpend_split_nd.2.2 pr hpr pr hmp rfl
          · intro x hx; simp only [active', List.mem_append] at hx
            rcases hx with hk | hr
            · rcases hkept_sub x hk with ⟨x0, hm0, hne0, rfl⟩
              have ⟨h1, h2, h3, h4, h5, _, h7⟩ := hadv_ok x0 hm0
              exact ⟨h1, h2, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, h7⟩
            · simp only [refill, List.mem_map] at hr; rcases hr with ⟨pr, hpr, rfl⟩
              have ⟨h1, h2, h3⟩ := hinv.pend_ok pr (List.mem_of_mem_take hpr)
              refine ⟨h1, h2, by simp [mkChainSlot]; omega, by simp [mkChainSlot]; omega, by simp [mkChainSlot], ?_⟩
              intro slot hslot; simp only [mkChainSlot] at hslot
              simp [mkChainBlock, hslot, mkChainSlot, wotsChainWords]
          · intro pr hpr; exact hinv.pend_ok pr (List.mem_of_mem_drop hpr)
          · intro hemp
            have hk0 : kept = [] := (List.append_eq_nil_iff.mp hemp).1
            have hr0 : refill = [] := (List.append_eq_nil_iff.mp hemp).2
            have hneed_pos : 0 < need := by simp only [need, hk0, List.length_nil]; omega
            simp only [refill, List.map_eq_nil_iff, List.take_eq_nil_iff] at hr0
            rcases hr0 with h0 | hp0
            · omega
            · simp [pending', hp0]
          · intro s0 c0 hs0 hc0 hnp' hno'
            have ⟨hwb1, hwb2⟩ := writeBackWots_spec p advanced minLeft out hadv_nodup s0 c0
            by_cases hin_adv : ∃ x ∈ advanced, x.1.s = s0 ∧ x.1.c = c0
            · rcases hin_adv with ⟨x, hxm, hxs, hxc⟩
              have hx0 : x.1.left - minLeft = 0 := by
                by_cases h0 : x.1.left - minLeft = 0
                · exact h0
                · exfalso
                  have hmem_k : ({ x.1 with curHash := x.1.curHash + minLeft, left := x.1.left - minLeft }, x.2) ∈ kept := by
                    simp only [kept, List.mem_filterMap]
                    have hbf : (x.1.left - minLeft == 0) = false := by simp only [beq_eq_false_iff_ne]; exact h0
                    exact ⟨x, hxm, by simp [hbf]⟩
                  exact hno' _ (List.mem_append_left _ hmem_k) (Prod.ext hxs hxc)
              dsimp only [out']; rw [hwb1 x hxm hxs hxc hx0]
              have ⟨_, _, hminx, hsumx, hgex, _, hblkx⟩ := hadv_ok x hxm
              obtain ⟨slot, hslot⟩ : ∃ slot, slots[s0]? = some slot := ⟨slots[s0]'hs0, List.getElem?_eq_getElem hs0⟩
              unfold wotsTargetEnd; rw [hslot, ← hxs, ← hxc, hblkx slot (by rwa [hxs])]
              have hcl : (wotsChainWords p f1600 slot.pkSeedW layer (layerTrees x.1.s) (layerLeaves x.1.s) x.1.c
                  (starts x.1.s x.1.c) (x.1.curHash + minLeft - starts x.1.s x.1.c) (initWots x.1.s x.1.c)).length = p.wordCount :=
                wotsChainWords_length p f1600 _ _ _ _ _ _ _ _ (hinit x.1.s x.1.c (by omega) (by omega))
              rw [extractBlockDigest_firstBlockState p hv _ _ _ slot.pkSeedW_len (loadWords_length ..) hcl]
              have hstep_eq : x.1.curHash + minLeft - starts x.1.s x.1.c = 15 - starts x.1.s x.1.c := by omega
              rw [hstep_eq]
            · have hno_adv : ∀ x ∈ advanced, x.1.s = s0 → x.1.c = c0 → x.1.left - minLeft ≠ 0 :=
                fun x hxm hxs hxc _ => hin_adv ⟨x, hxm, hxs, hxc⟩
              dsimp only [out']; rw [hwb2 hno_adv]
              have hnp : (s0, c0) ∉ pending := by
                intro hmp; rw [← List.take_append_drop need pending, List.mem_append] at hmp
                rcases hmp with htk | hdr
                · have hm_rf : (mkChainSlot starts (s0, c0),
                      mkChainBlock p slots layer layerTrees layerLeaves initWots (mkChainSlot starts (s0, c0))) ∈ refill :=
                    List.mem_map.mpr ⟨(s0, c0), htk, rfl⟩
                  exact hno' _ (List.mem_append_right _ hm_rf) rfl
                · exact hnp' hdr
              have hno_act : ∀ x ∈ active, (x.1.s, x.1.c) ≠ (s0, c0) := by
                intro x hxm heq
                have hst_in : x.1 ∈ advanced.map Prod.fst := by rw [hadv_map_fst]; exact List.mem_map.mpr ⟨x, hxm, rfl⟩
                rw [List.mem_map] at hst_in; rcases hst_in with ⟨y, hym, hy1⟩
                have ⟨hs_e, hc_e⟩ := Prod.mk.inj heq
                exact hin_adv ⟨y, hym, by rw [hy1, hs_e], by rw [hy1, hc_e]⟩
              exact hinv.done_ok s0 c0 hs0 hc0 hnp hno_act
        exact ih active' pending' out' hinv' hrem' s' c' hs' hc'
  unfold batchWotsChains
  let order := countingSortChains slots.length p.wotsLen starts
  let initActive := (order.take lanesW).map fun pr =>
    let st := mkChainSlot starts pr
    (st, mkChainBlock p slots layer layerTrees layerLeaves initWots st)
  let initPending := order.drop lanesW
  have hnd_split : (order.take lanesW).Nodup ∧ initPending.Nodup ∧ (∀ x ∈ order.take lanesW, ∀ y ∈ initPending, x ≠ y) := by
    have hnd : order.Nodup := countingSortChains_nodup slots.length p.wotsLen starts
    rw [← List.take_append_drop lanesW order, List.nodup_append] at hnd
    exact hnd
  have hinit_ids : initActive.map (fun x => (x.1.s, x.1.c)) = order.take lanesW := by
    simp only [initActive, List.map_map]
    have : (fun (pr : Nat × Nat) => ((mkChainSlot starts pr).s, (mkChainSlot starts pr).c)) = id := by
      funext ⟨a, b⟩; rfl
    change (order.take lanesW).map (fun pr => ((mkChainSlot starts pr).s, (mkChainSlot starts pr).c)) = order.take lanesW
    rw [this, List.map_id]
  have hinit_inv : WotsPoolInv p lanesW f1600 slots layer layerTrees layerLeaves starts initWots
      initActive initPending initWots := by
    refine ⟨?_, ?_, hnd_split.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · simp [initActive]; exact Nat.min_le_left ..
    · rw [hinit_ids]; exact hnd_split.1
    · intro x hx hmp; simp only [initActive, List.mem_map] at hx; rcases hx with ⟨pr, hpr, rfl⟩
      exact hnd_split.2.2 pr hpr pr hmp rfl
    · intro x hx; simp only [initActive, List.mem_map] at hx; rcases hx with ⟨pr, hpr, rfl⟩
      have ⟨h1, h2, h3⟩ := (mem_countingSortChains_iff slots.length p.wotsLen starts pr.1 pr.2).mp (List.mem_of_mem_take hpr)
      refine ⟨h1, h2, by simp [mkChainSlot]; omega, by simp [mkChainSlot]; omega, by simp [mkChainSlot], ?_⟩
      intro slot hslot; simp only [mkChainSlot] at hslot
      simp [mkChainBlock, hslot, mkChainSlot, wotsChainWords]
    · intro pr hpr; exact (mem_countingSortChains_iff slots.length p.wotsLen starts pr.1 pr.2).mp (List.mem_of_mem_drop hpr)
    · intro hemp
      simp only [initActive, List.map_eq_nil_iff, List.take_eq_nil_iff] at hemp
      rcases hemp with h0 | ho0
      · omega
      · simp [initPending, ho0]
    · intro s0 c0 hs0 hc0 hnp hno
      have hlt16 := hstarts s0 c0 hs0 hc0
      have hge15 : ¬ starts s0 c0 < 15 := by
        intro h15
        have hm : (s0, c0) ∈ order := (mem_countingSortChains_iff slots.length p.wotsLen starts s0 c0).mpr ⟨hs0, hc0, h15⟩
        rw [← List.take_append_drop lanesW order, List.mem_append] at hm
        rcases hm with htk | hdr
        · exact hno _ (List.mem_map.mpr ⟨(s0, c0), htk, rfl⟩) rfl
        · exact hnp hdr
      have heq15 : starts s0 c0 = 15 := by omega
      obtain ⟨slot, hslot⟩ : ∃ slot, slots[s0]? = some slot := ⟨slots[s0]'hs0, List.getElem?_eq_getElem hs0⟩
      unfold wotsTargetEnd; rw [hslot, heq15]; simp [wotsChainWords]
  have hinit_rem : wotsPoolRem starts initActive initPending ≤ order.length * 15 := by
    unfold wotsPoolRem
    have hsum1 : (initActive.map (fun x => x.1.left)).sum = ((order.take lanesW).map (fun pr => 15 - starts pr.1 pr.2)).sum := by
      simp only [initActive, List.map_map]; rfl
    rw [hsum1, ← List.sum_append, ← List.map_append, List.take_append_drop]
    have hle : ∀ (xs : List (Nat × Nat)), (xs.map (fun pr => 15 - starts pr.1 pr.2)).sum ≤ xs.length * 15 := by
      intro xs; induction xs with
      | nil => simp
      | cons pr rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
    exact hle order
  exact hgo (order.length * 15) initActive initPending initWots hinit_inv hinit_rem s c hs hc

/-! ## Phase 4c: Lane-Sliced XMSS Auth-Path Climbs (`batch_verify.rs` lines 567–626) -/

def batchXmssSlice (p : Params) (lanesW : Nat) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) (layer : Nat) (layerTrees layerLeaves : Nat → Nat)
    (curNode : Nat → List UInt64) (base n : Nat) : Nat → List UInt64 :=
  let initCur : Fin lanesW → List UInt64 := fun l => if l.val < n then curNode (base + l.val) else []
  let initIdx : Fin lanesW → Nat := fun l => if l.val < n then layerLeaves (base + l.val) else 0
  let (finalCur, _) :=
    (List.range p.hp).foldl (fun (st : (Fin lanesW → List UInt64) × (Fin lanesW → Nat)) h =>
      let (cur, nidx) := st
      let blocks : Fin lanesW → Fin KECCAK_RATE → UInt64 := fun l =>
        if l.val < n then
          match slots[base + l.val]? with
          | none => firstBlockState []
          | some slot0 =>
            let parentIdx := nidx l >>> 1
            let isRight := (nidx l &&& 1) == 1
            let adrsW := loadWords 4 (Adrs.hashTree layer (layerTrees (base + l.val)) (h + 1) parentIdx).bytes
            let sib := match (htSlots p slot0.sig).layers[layer]? with
              | some xs0 => loadWords p.wordCount (xs0.auth.getD h [])
              | none => List.replicate p.wordCount 0
            let (leftW, rightW) := if isRight then (sib, cur l) else (cur l, sib)
            firstBlockState (slot0.pkSeedW ++ adrsW ++ leftW ++ rightW)
        else firstBlockState []
      let digests := parFirstBlock lanesW p.wordCount f1600 blocks
      (fun l => if l.val < n then digests l else cur l,
       fun l => if l.val < n then nidx l >>> 1 else nidx l)) (initCur, initIdx)
  fun s => if h : base ≤ s ∧ s < base + n ∧ s - base < lanesW then finalCur ⟨s - base, h.2.2⟩ else curNode s

def batchXmssClimbGo (p : Params) (lanesW : Nat) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) (layer : Nat) (layerTrees layerLeaves : Nat → Nat)
    (base : Nat) (acc : Nat → List UInt64) : Nat → Nat → List UInt64
  | 0 => acc
  | fuel + 1 =>
    if base < slots.length then
      let n := min (slots.length - base) lanesW
      let acc' := batchXmssSlice p lanesW f1600 slots layer layerTrees layerLeaves acc base n
      batchXmssClimbGo p lanesW f1600 slots layer layerTrees layerLeaves (base + n) acc' fuel
    else acc

def batchXmssClimb (p : Params) (lanesW : Nat) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) (layer : Nat) (layerTrees layerLeaves : Nat → Nat)
    (curNode : Nat → List UInt64) : Nat → List UInt64 :=
  batchXmssClimbGo p lanesW f1600 slots layer layerTrees layerLeaves 0 curNode slots.length

private theorem batchXmssSlice_eq (p : Params) (lanesW : Nat) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) (layer : Nat) (layerTrees layerLeaves : Nat → Nat)
    (curNode : Nat → List UInt64) (base n : Nat) (hn : n ≤ lanesW)
    (s : Nat) (hs1 : base ≤ s) (hs2 : s < base + n)
    (slot : CompactSlot p) (hslot : slots[s]? = some slot)
    (xs : XmssSig p) (hxs : (htSlots p slot.sig).layers[layer]? = some xs) :
    batchXmssSlice p lanesW f1600 slots layer layerTrees layerLeaves curNode base n s =
      xmssClimbWords p f1600 slot.pkSeedW layer (layerTrees s) (layerLeaves s) xs (curNode s) p.hp := by
  have hlt : s - base < lanesW := by omega
  have hln : s - base < n := by omega
  have hadd : base + (s - base) = s := by omega
  have hfold : ∀ m,
      let res := (List.range m).foldl (fun (st : (Fin lanesW → List UInt64) × (Fin lanesW → Nat)) h =>
        let (cur, nidx) := st
        let blocks : Fin lanesW → Fin KECCAK_RATE → UInt64 := fun l =>
          if l.val < n then
            match slots[base + l.val]? with
            | none => firstBlockState []
            | some slot0 =>
              let parentIdx := nidx l >>> 1
              let isRight := (nidx l &&& 1) == 1
              let adrsW := loadWords 4 (Adrs.hashTree layer (layerTrees (base + l.val)) (h + 1) parentIdx).bytes
              let sib := match (htSlots p slot0.sig).layers[layer]? with
                | some xs0 => loadWords p.wordCount (xs0.auth.getD h [])
                | none => List.replicate p.wordCount 0
              let (leftW, rightW) := if isRight then (sib, cur l) else (cur l, sib)
              firstBlockState (slot0.pkSeedW ++ adrsW ++ leftW ++ rightW)
          else firstBlockState []
        let digests := parFirstBlock lanesW p.wordCount f1600 blocks
        (fun l => if l.val < n then digests l else cur l,
         fun l => if l.val < n then nidx l >>> 1 else nidx l))
        ((fun l => if l.val < n then curNode (base + l.val) else []),
         (fun l => if l.val < n then layerLeaves (base + l.val) else 0))
      (res.1 ⟨s - base, hlt⟩, res.2 ⟨s - base, hlt⟩) =
      (List.range m).foldl (fun (st : List UInt64 × Nat) h =>
        let (cur, nodeIdx) := st
        let parentIdx := nodeIdx >>> 1
        let isRight := (nodeIdx &&& 1) == 1
        let sib := loadWords p.wordCount (xs.auth.getD h [])
        let adrsW := loadWords 4 (Adrs.hashTree layer (layerTrees s) (h + 1) parentIdx).bytes
        let next := if isRight then shakeHWords p f1600 slot.pkSeedW adrsW sib cur
                    else shakeHWords p f1600 slot.pkSeedW adrsW cur sib
        (next, parentIdx)) (curNode s, layerLeaves s) := by
    intro m; induction m with
    | zero => simp [hln, hadd]
    | succ k ih =>
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h1 := congrArg Prod.fst ih
      have h2 := congrArg Prod.snd ih
      dsimp only at h1 h2 ⊢
      simp only [parFirstBlock] at h1 h2 ⊢
      simp only [hln, ↓reduceIte, hadd, hslot, hxs, h1, h2, shakeHWords]
      split <;> simp_all
  unfold batchXmssSlice xmssClimbWords
  simp only [hs1, hs2, hlt, and_self, ↓reduceDIte]
  exact congrArg Prod.fst (hfold p.hp)

theorem batchXmssClimb_eq (p : Params) (lanesW : Nat) (hlanes : 0 < lanesW)
    (f1600 : State1600 → State1600) (slots : List (CompactSlot p))
    (layer : Nat) (hlayer : layer < p.d) (layerTrees layerLeaves : Nat → Nat)
    (curNode : Nat → List UInt64) (s : Nat) (hs : s < slots.length) :
    let slot := slots[s]'hs
    let xs := (htSlots p slot.sig).layers[layer]'(by rw [(htSlots p slot.sig).layers_len]; exact hlayer)
    batchXmssClimb p lanesW f1600 slots layer layerTrees layerLeaves curNode s =
      xmssClimbWords p f1600 slot.pkSeedW layer (layerTrees s) (layerLeaves s) xs (curNode s) p.hp := by
  have hgo : ∀ (fuel base : Nat) (acc : Nat → List UInt64),
      slots.length - base ≤ fuel →
      (∀ t, (ht : t < slots.length) → t < base →
        let sl := slots[t]'ht
        let x := (htSlots p sl.sig).layers[layer]'(by rw [(htSlots p sl.sig).layers_len]; exact hlayer)
        acc t = xmssClimbWords p f1600 sl.pkSeedW layer (layerTrees t) (layerLeaves t) x (curNode t) p.hp) →
      (∀ t, base ≤ t → acc t = curNode t) →
      ∀ t, (ht : t < slots.length) →
        let sl := slots[t]'ht
        let x := (htSlots p sl.sig).layers[layer]'(by rw [(htSlots p sl.sig).layers_len]; exact hlayer)
        batchXmssClimbGo p lanesW f1600 slots layer layerTrees layerLeaves base acc fuel t =
          xmssClimbWords p f1600 sl.pkSeedW layer (layerTrees t) (layerLeaves t) x (curNode t) p.hp := by
    intro fuel; induction fuel with
    | zero => intro base acc hfuel hdone _ t ht; simp [batchXmssClimbGo, hdone t ht (by omega)]
    | succ f ih =>
      intro base acc hfuel hdone hkeep t ht
      unfold batchXmssClimbGo
      by_cases hlt : base < slots.length
      · simp only [hlt, ↓reduceIte]
        let n := min (slots.length - base) lanesW
        have hn_pos : 0 < n := by omega
        have hn_le : n ≤ lanesW := Nat.min_le_right ..
        apply ih (base + n) _ (by omega)
        · intro u hu hult
          by_cases hlow : u < base
          · unfold batchXmssSlice; dsimp only
            have hnot : ¬ (base ≤ u ∧ u < base + min (slots.length - base) lanesW ∧ u - base < lanesW) := by omega
            simp only [hnot, ↓reduceDIte]; exact hdone u hu hlow
          · have hin1 : base ≤ u := by omega
            have hin2 : u < base + n := by omega
            have hslot : slots[u]? = some (slots[u]'hu) := List.getElem?_eq_getElem hu
            have hxlen : layer < (htSlots p (slots[u]'hu).sig).layers.length := by rw [(htSlots p (slots[u]'hu).sig).layers_len]; exact hlayer
            have hxs : (htSlots p (slots[u]'hu).sig).layers[layer]? = some ((htSlots p (slots[u]'hu).sig).layers[layer]'hxlen) :=
              List.getElem?_eq_getElem hxlen
            rw [batchXmssSlice_eq p lanesW f1600 slots layer layerTrees layerLeaves acc base n hn_le u hin1 hin2 _ hslot _ hxs,
                hkeep u hin1]
        · intro u hu
          unfold batchXmssSlice; dsimp only
          have hnot : ¬ (base ≤ u ∧ u < base + min (slots.length - base) lanesW ∧ u - base < lanesW) := by omega
          simp only [hnot, ↓reduceDIte]; exact hkeep u (by omega)
      · simp only [hlt, ↓reduceIte]; exact hdone t ht (by omega)
  exact hgo slots.length 0 curNode (by omega) (fun _ _ h => by omega) (fun _ _ => rfl) s hs

/-! ## Phase 4 Combined Hypertree & Phase 5 Group Scatter (`batch_verify.rs` lines 397–650) -/

def batchHypertreeLayer (p : Params) (lanesW : Nat) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) (layer : Nat)
    (curNode : Nat → List UInt64) (curTree curLeaf : Nat → Nat) :
    (Nat → List UInt64) × (Nat → Nat) × (Nat → Nat) :=
  let starts : Nat → Nat → Nat := fun s c => (wotsDigitsBatch p (curNode s)).getD c 0
  let initWots : Nat → Nat → List UInt64 := fun s c =>
    match slots[s]? with
    | none => List.replicate p.wordCount 0
    | some slot =>
      match (htSlots p slot.sig).layers[layer]? with
      | none => List.replicate p.wordCount 0
      | some xs => loadWords p.wordCount (xs.wots.chains.getD c [])
  let wotsEnds := batchWotsChains p lanesW f1600 slots layer curTree curLeaf starts initWots
  let totalTWords := p.wordCount + 4 + p.wotsLen * p.wordCount
  let tInputs : Nat → List UInt64 := fun s =>
    match slots[s]? with
    | none => List.replicate totalTWords 0
    | some slot =>
      let adrsW := loadWords 4 (Adrs.wotsPk layer (curTree s) (curLeaf s)).bytes
      let endWs := ((List.range p.wotsLen).map (fun c => wotsEnds s c)).flatten
      slot.pkSeedW ++ adrsW ++ endWs
  let wotsPks := lockstepT lanesW p.wordCount f1600 slots.length totalTWords tInputs
  let nextNodes := batchXmssClimb p lanesW f1600 slots layer curTree curLeaf wotsPks
  (nextNodes, fun s => curTree s >>> p.hp, fun s => curTree s % (1 <<< p.hp))

def batchHypertree (p : Params) (lanesW : Nat) (f1600 : State1600 → State1600)
    (slots : List (CompactSlot p)) (forsPks : Nat → List UInt64) : Nat → List UInt64 :=
  ((List.range p.d).foldl (fun (st : (Nat → List UInt64) × (Nat → Nat) × (Nat → Nat)) layer =>
    batchHypertreeLayer p lanesW f1600 slots layer st.1 st.2.1 st.2.2)
    (forsPks,
     fun s => match slots[s]? with | some sl => sl.idxTree | none => 0,
     fun s => match slots[s]? with | some sl => sl.idxLeaf | none => 0)).1

theorem batchHypertree_eq (p : Params) (hv : p.Valid) (hfam : p.family = .shake)
    (lanesW : Nat) (hlanes : 0 < lanesW) (oracle : SlhOracle p)
    (slots : List (CompactSlot p))
    (hpk : ∀ s (hs : s < slots.length), (slots[s]'hs).pkSeedW = loadWords p.wordCount (slots[s]'hs).vk.pkSeed)
    (forsPks : Nat → List UInt64)
    (hfors_len : ∀ s, s < slots.length → (forsPks s).length = p.wordCount)
    (s : Nat) (hs : s < slots.length) :
    storeWords (batchHypertree p lanesW oracle.f1600 slots forsPks s) =
      htRootSingle p oracle (slots[s]'hs).vk.pkSeed (slots[s]'hs).idxTree (slots[s]'hs).idxLeaf
        (storeWords (forsPks s)) (htSlots p (slots[s]'hs).sig) := by
  have hgen : ∀ m, m ≤ p.d →
      let stB := (List.range m).foldl (fun (st : (Nat → List UInt64) × (Nat → Nat) × (Nat → Nat)) layer =>
        batchHypertreeLayer p lanesW oracle.f1600 slots layer st.1 st.2.1 st.2.2)
        (forsPks,
         fun u => match slots[u]? with | some sl => sl.idxTree | none => 0,
         fun u => match slots[u]? with | some sl => sl.idxLeaf | none => 0)
      ∀ u (hu : u < slots.length),
        let stS := (List.range m).foldl (fun (st : Bytes × Nat × Nat) layer =>
          let (cur, tree, leaf) := st
          let nextRoot := match (htSlots p (slots[u]'hu).sig).layers[layer]? with
            | none => cur
            | some xs => xmssPkFromSigSingle p oracle (slots[u]'hu).vk.pkSeed layer tree leaf cur xs
          (nextRoot, tree >>> p.hp, tree % (1 <<< p.hp)))
          (storeWords (forsPks u), (slots[u]'hu).idxTree, (slots[u]'hu).idxLeaf)
        storeWords (stB.1 u) = stS.1 ∧ stB.2.1 u = stS.2.1 ∧ stB.2.2 u = stS.2.2 ∧
        (stB.1 u).length = p.wordCount := by
    intro m; induction m with
    | zero =>
      intro _; dsimp only; intro u hu
      simp [List.getElem?_eq_getElem hu, hfors_len u hu]
    | succ k ih =>
      intro hkd; dsimp only; intro u hu
      have hih := ih (by omega)
      dsimp only at hih ⊢
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      let stPrev := (List.range k).foldl (fun (st : (Nat → List UInt64) × (Nat → Nat) × (Nat → Nat)) layer =>
        batchHypertreeLayer p lanesW oracle.f1600 slots layer st.1 st.2.1 st.2.2)
        (forsPks,
         fun v => match slots[v]? with | some sl => sl.idxTree | none => 0,
         fun v => match slots[v]? with | some sl => sl.idxLeaf | none => 0)
      change storeWords ((batchHypertreeLayer p lanesW oracle.f1600 slots k stPrev.1 stPrev.2.1 stPrev.2.2).1 u) = _ ∧
             (batchHypertreeLayer p lanesW oracle.f1600 slots k stPrev.1 stPrev.2.1 stPrev.2.2).2.1 u = _ ∧
             (batchHypertreeLayer p lanesW oracle.f1600 slots k stPrev.1 stPrev.2.1 stPrev.2.2).2.2 u = _ ∧
             ((batchHypertreeLayer p lanesW oracle.f1600 slots k stPrev.1 stPrev.2.1 stPrev.2.2).1 u).length = p.wordCount
      have ⟨hu1, hu2, hu3, hu4⟩ := hih u hu
      have hk_lt : k < p.d := by omega
      have hstarts_lt : ∀ v c, v < slots.length → c < p.wotsLen →
          (wotsDigitsBatch p (stPrev.1 v)).getD c 0 < 16 := by
        intro v c _ hc
        rw [List.getD_eq_getElem?_getD]
        have hlen_d : (wotsDigitsBatch p (stPrev.1 v)).length = p.wotsLen := wotsDigitsSingle_length p hv _
        have hlt_d : c < (wotsDigitsBatch p (stPrev.1 v)).length := by omega
        rw [List.getElem?_eq_getElem hlt_d, Option.getD_some]
        exact wotsDigitsSingle_lt16 p _ _ (List.getElem_mem hlt_d)
      let starts : Nat → Nat → Nat := fun v c => (wotsDigitsBatch p (stPrev.1 v)).getD c 0
      let initWots : Nat → Nat → List UInt64 := fun v c =>
        match slots[v]? with
        | none => List.replicate p.wordCount 0
        | some slot =>
          match (htSlots p slot.sig).layers[k]? with
          | none => List.replicate p.wordCount 0
          | some xs => loadWords p.wordCount (xs.wots.chains.getD c [])
      have hinit_len : ∀ v c, v < slots.length → c < p.wotsLen → (initWots v c).length = p.wordCount := by
        intro v c hv_lt _
        dsimp only [initWots]; rw [List.getElem?_eq_getElem hv_lt]; dsimp only
        have hkl : k < (htSlots p (slots[v]'hv_lt).sig).layers.length := by rw [(htSlots p (slots[v]'hv_lt).sig).layers_len]; exact hk_lt
        rw [List.getElem?_eq_getElem hkl]; exact loadWords_length ..
      let wotsEnds := batchWotsChains p lanesW oracle.f1600 slots k stPrev.2.1 stPrev.2.2 starts initWots
      have hwots_eq : ∀ v (hv_lt : v < slots.length) c (hc_lt : c < p.wotsLen),
          wotsEnds v c = wotsTargetEnd p oracle.f1600 slots k stPrev.2.1 stPrev.2.2 starts initWots v c :=
        fun v hv_lt c hc_lt => batchWotsChains_eq p hv lanesW hlanes oracle.f1600 slots k stPrev.2.1 stPrev.2.2
          starts initWots hstarts_lt hinit_len v c hv_lt hc_lt
      have hwots_len : ∀ v (hv_lt : v < slots.length) c (hc_lt : c < p.wotsLen), (wotsEnds v c).length = p.wordCount := by
        intro v hv_lt c hc_lt; rw [hwots_eq v hv_lt c hc_lt]
        unfold wotsTargetEnd; rw [List.getElem?_eq_getElem hv_lt]
        exact wotsChainWords_length p oracle.f1600 _ _ _ _ _ _ _ _ (hinit_len v c hv_lt hc_lt)
      let totalTWords := p.wordCount + 4 + p.wotsLen * p.wordCount
      let tInputs : Nat → List UInt64 := fun v =>
        match slots[v]? with
        | none => List.replicate totalTWords 0
        | some slot =>
          slot.pkSeedW ++ loadWords 4 (Adrs.wotsPk k (stPrev.2.1 v) (stPrev.2.2 v)).bytes ++
            ((List.range p.wotsLen).map fun c => wotsEnds v c).flatten
      have ht_len : ∀ v, v < slots.length → (tInputs v).length = totalTWords := by
        intro v hv_lt; dsimp only [tInputs]; rw [List.getElem?_eq_getElem hv_lt]
        rw [List.length_append, List.length_append, (slots[v]'hv_lt).pkSeedW_len, loadWords_length]
        have hfl : (((List.range p.wotsLen).map fun c => wotsEnds v c).flatten).length = p.wotsLen * p.wordCount := by
          rw [List.length_flatten]
          have hmeq : ((List.range p.wotsLen).map fun c => wotsEnds v c).map List.length =
              List.replicate p.wotsLen p.wordCount := by
            apply List.ext_getElem <;> simp
            intro i hi; exact hwots_len v hv_lt i hi
          rw [hmeq, sum_replicate_nat]
        rw [hfl]
      let wotsPks := lockstepT lanesW p.wordCount oracle.f1600 slots.length totalTWords tInputs
      have hwpk_eq : wotsPks u = shakeSpongeWords oracle.f1600 p.wordCount (tInputs u) :=
        lockstepT_eq lanesW p.wordCount hlanes oracle.f1600 slots.length totalTWords tInputs ht_len u hu
      have hwpk_len : (wotsPks u).length = p.wordCount := by rw [hwpk_eq]; exact shakeSpongeWords_length ..
      have hkl_u : k < (htSlots p (slots[u]'hu).sig).layers.length := by rw [(htSlots p (slots[u]'hu).sig).layers_len]; exact hk_lt
      let xs := (htSlots p (slots[u]'hu).sig).layers[k]'hkl_u
      have hwpk_single : storeWords (wotsPks u) =
          wotsPkFromSigSingle p oracle (slots[u]'hu).vk.pkSeed k (stPrev.2.1 u) (stPrev.2.2 u)
            (storeWords (stPrev.1 u)) xs.wots := by
        rw [hwpk_eq]; dsimp only [tInputs]; rw [List.getElem?_eq_getElem hu]
        unfold wotsPkFromSigSingle evalT; rw [hfam]; dsimp only [shakeTWords]
        congr 1; congr 1; rw [hpk u hu]; congr 1; congr 1
        apply List.ext_getElem
        · simp
        · intro c hc1 hc2
          simp only [List.length_map, List.length_range] at hc1
          simp only [List.getElem_map, List.getElem_range]
          rw [hwots_eq u hu c hc1]; unfold wotsTargetEnd; rw [List.getElem?_eq_getElem hu]
          dsimp only [initWots]; rw [List.getElem?_eq_getElem hu]; dsimp only; rw [List.getElem?_eq_getElem hkl_u]
          have hcl_c : (xs.wots.chains.getD c []).length = p.n := by
            rw [List.getD_eq_getElem?_getD]
            have hlt_c : c < xs.wots.chains.length := by rw [xs.wots.chains_len]; exact hc1
            rw [List.getElem?_eq_getElem hlt_c, Option.getD_some]
            exact xs.wots.chains_elem_len _ (List.getElem_mem hlt_c)
          rw [hpk u hu]
          have hsw := storeWords_wotsChainWords p hv hfam oracle (slots[u]'hu).vk.pkSeed
            (xs.wots.chains.getD c []) hcl_c k (stPrev.2.1 u) (stPrev.2.2 u) c (starts u c) (15 - starts u c)
          have hlen_w := wotsChainWords_length p oracle.f1600 (loadWords p.wordCount (slots[u]'hu).vk.pkSeed)
            k (stPrev.2.1 u) (stPrev.2.2 u) c (starts u c) (15 - starts u c)
            (loadWords p.wordCount (xs.wots.chains.getD c [])) (loadWords_length ..)
          have hdigit_eq : starts u c = (wotsDigitsSingle p (storeWords (stPrev.1 u))).getD c 0 := rfl
          rw [hdigit_eq] at hsw hlen_w ⊢
          rw [← hsw, loadWords_storeWords p.wordCount _ hlen_w]
      have hxmss := batchXmssClimb_eq p lanesW hlanes oracle.f1600 slots k hk_lt stPrev.2.1 stPrev.2.2 wotsPks u hu
      dsimp only [batchHypertreeLayer]
      refine ⟨?_, by rw [hu2], by rw [hu2], ?_⟩
      · rw [List.getElem?_eq_getElem hkl_u]; dsimp only
        change storeWords (batchXmssClimb p lanesW oracle.f1600 slots k stPrev.2.1 stPrev.2.2 wotsPks u) = _
        rw [hxmss, hpk u hu, storeWords_xmssClimbWords p hfam oracle _ _ _ _ _ _ hwpk_len, hwpk_single, hu1, hu2, hu3]
        rfl
      · change (batchXmssClimb p lanesW oracle.f1600 slots k stPrev.2.1 stPrev.2.2 wotsPks u).length = p.wordCount
        rw [hxmss]; exact xmssClimbWords_length p oracle.f1600 _ _ _ _ _ _ hwpk_len p.hp
  exact (hgen p.d (Nat.le_refl _) s hs).1

def BATCH_GROUP : Nat := 16

def scatterGroupResults (p : Params) (groupLen : Nat) (slots : List (CompactSlot p))
    (roots : Nat → List UInt64) : List Bool :=
  (List.range groupLen).map fun i =>
    match (List.range slots.length).find? (fun s =>
      match slots[s]? with | some sl => sl.origIdx == i | none => false) with
    | none => false
    | some s =>
      match slots[s]? with
      | none => false
      | some sl => decide (storeWords (roots s) = sl.vk.pkRoot)

def runShakeGroup (p : Params) (lanesW : Nat) (oracle : SlhOracle p)
    (group : List RawVerifyItem) : List Bool :=
  if group.length ≤ 1 || lanesW ≤ 1 then
    group.map (verifySingleBytes p oracle)
  else
    let slots := compactGroup p oracle group
    if slots.isEmpty then List.replicate group.length false
    else if slots.length == 1 then
      match slots[0]? with
      | none => List.replicate group.length false
      | some sl =>
        let ok := match group[sl.origIdx]? with
          | none => false
          | some item => verifySingleBytes p oracle item
        (List.range group.length).map fun i => if i == sl.origIdx then ok else false
    else
      let forsLeaves := batchForsLeaves p lanesW oracle.f1600 slots
      let forsRoots := batchForsClimb p lanesW oracle.f1600 slots forsLeaves
      let forsPks := batchForsCompress p lanesW oracle.f1600 slots forsRoots
      let finalRoots := batchHypertree p lanesW oracle.f1600 slots forsPks
      scatterGroupResults p group.length slots finalRoots

theorem runShakeGroup_eq_map (p : Params) (hv : p.Valid) (hfam : p.family = .shake)
    (lanesW : Nat) (oracle : SlhOracle p) (group : List RawVerifyItem) :
    runShakeGroup p lanesW oracle group = group.map (verifySingleBytes p oracle) := by
  unfold runShakeGroup
  by_cases hfb : group.length ≤ 1 ∨ lanesW ≤ 1
  · have hb : (decide (group.length ≤ 1) || decide (lanesW ≤ 1)) = true := by
      rcases hfb with h | h <;> simp [h]
    simp only [hb, ↓reduceIte]
  · have hb : (decide (group.length ≤ 1) || decide (lanesW ≤ 1)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; exact ⟨fun h => hfb (Or.inl h), fun h => hfb (Or.inr h)⟩
    have hlanes : 0 < lanesW := by omega
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    let slots := compactGroup p oracle group
    have hnot_in_false : ∀ i (hi : i < group.length),
        (∀ sl ∈ slots, sl.origIdx ≠ i) → verifySingleBytes p oracle (group[i]'hi) = false := by
      intro i hi hno
      rcases (compactGroup_spec p oracle group i hi).2 hno with hctx | hpk | hsig
      · unfold verifySingleBytes; simp [hctx]
      · unfold verifySingleBytes; by_cases h : (group[i]'hi).ctx.length > 255
        · simp [h]
        · simp only [h, ↓reduceIte, hpk]
      · unfold verifySingleBytes; by_cases h : (group[i]'hi).ctx.length > 255
        · simp [h]
        · simp only [h, ↓reduceIte, hsig]; cases Spec.Fips205.decodePk p.toSpec (group[i]'hi).pkBytes <;> rfl
    by_cases hemp : slots.isEmpty = true
    · change (if slots.isEmpty then _ else _) = _
      rw [hemp]; simp only [↓reduceIte]
      have hnil : slots = [] := List.isEmpty_iff.mp hemp
      apply List.ext_getElem <;> simp
      intro i hi _; exact hnot_in_false i hi (fun _ hm => by rw [hnil] at hm; cases hm)
    · have hemp_f : slots.isEmpty = false := by cases h : slots.isEmpty <;> simp_all
      change (if slots.isEmpty = true then _ else _) = _
      rw [hemp_f]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hlen1 : slots.length = 1
      · change (if (slots.length == 1) then _ else _) = _
        rw [hlen1]; simp only [beq_self_eq_true, ↓reduceIte]
        have h0 : 0 < slots.length := by omega
        change (match slots[0]? with | none => _ | some sl => _) = _
        rw [List.getElem?_eq_getElem h0]; dsimp only
        have h0_lt : (slots[0]'h0).origIdx < group.length := by
          have hm : slots[0]'h0 ∈ compactGroup p oracle group := List.getElem_mem h0
          unfold compactGroup at hm; rw [List.mem_filterMap] at hm
          rcases hm with ⟨j, hj, hopt⟩; rw [List.mem_range] at hj
          rw [List.getElem?_eq_getElem hj] at hopt
          by_cases hc : (group[j]'hj).ctx.length > 255
          · simp [hc] at hopt
          · simp only [hc, ↓reduceIte] at hopt
            cases hpk : Spec.Fips205.decodePk p.toSpec (group[j]'hj).pkBytes <;> cases hsig : Spec.Fips205.decodeSig p.toSpec (group[j]'hj).sigBytes <;>
              simp [hpk, hsig] at hopt
            rw [← hopt]; exact hj
        apply List.ext_getElem <;> simp
        intro i hi _
        by_cases heq : i = (slots[0]'h0).origIdx
        · simp [heq, List.getElem?_eq_getElem h0_lt]
        · have hno : ∀ sl ∈ slots, sl.origIdx ≠ i := by
            intro sl hsl
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsl
            have hj0 : j = 0 := by omega
            subst hj0; exact fun h => heq h.symm
          simp [heq, hnot_in_false i hi hno]
      · have hbf1 : (slots.length == 1) = false := by simp only [beq_eq_false_iff_ne]; exact hlen1
        change (if (slots.length == 1) then _ else _) = _
        rw [hbf1]; simp only [Bool.false_eq_true, ↓reduceIte]
        let forsLeaves := batchForsLeaves p lanesW oracle.f1600 slots
        let forsRoots := batchForsClimb p lanesW oracle.f1600 slots forsLeaves
        let forsPks := batchForsCompress p lanesW oracle.f1600 slots forsRoots
        let finalRoots := batchHypertree p lanesW oracle.f1600 slots forsPks
        have hslots_ok : ∀ s (hs : s < slots.length),
            (slots[s]'hs).pkSeedW = loadWords p.wordCount (slots[s]'hs).vk.pkSeed ∧
            (slots[s]'hs).forsIndices = base2b (slots[s]'hs).md p.a p.k := by
          intro s hs
          have hmem : slots[s]'hs ∈ compactGroup p oracle group := List.getElem_mem hs
          unfold compactGroup at hmem; rw [List.mem_filterMap] at hmem
          rcases hmem with ⟨j, hj, hopt⟩; rw [List.mem_range] at hj
          have hsp := (compactGroup_spec p oracle group j hj).1 (slots[s]'hs) (List.getElem_mem hs)
          rw [List.getElem?_eq_getElem hj] at hopt
          by_cases hctx : (group[j]'hj).ctx.length > 255
          · simp [hctx] at hopt
          · simp only [hctx, ↓reduceIte] at hopt
            cases hpk : Spec.Fips205.decodePk p.toSpec (group[j]'hj).pkBytes <;> cases hsig : Spec.Fips205.decodeSig p.toSpec (group[j]'hj).sigBytes <;>
              simp [hpk, hsig] at hopt
            have horig : (slots[s]'hs).origIdx = j := by rw [← hopt]
            have ⟨_, _, _, _, h1, h2⟩ := hsp horig
            exact ⟨h1, h2⟩
        have hfors_len : ∀ s, s < slots.length → (forsPks s).length = p.wordCount := by
          intro s hs
          have hfp := batchForsCompress_eq p hv hfam lanesW hlanes oracle slots hslots_ok s hs
          have hsw := congrArg List.length hfp
          unfold forsPkFromSigSingle evalT at hsw; rw [hfam] at hsw; dsimp only [shakeTWords] at hsw
          rw [storeWords_length, storeWords_length, shakeSpongeWords_length] at hsw
          dsimp only [forsPks, forsRoots, forsLeaves]; omega
        apply List.ext_getElem
        · simp [scatterGroupResults]
        · intro i hi1 hi2
          have hi2' : i < group.length := by simpa using hi2
          simp only [scatterGroupResults, List.getElem_map, List.getElem_range]
          cases hfind : (List.range slots.length).find? (fun s =>
              match slots[s]? with | some sl => sl.origIdx == i | none => false) with
          | none =>
            have hno : ∀ sl ∈ slots, sl.origIdx ≠ i := by
              intro sl hsl heq
              obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hsl
              have hf := List.find?_eq_none.mp hfind s (List.mem_range.mpr hs)
              simp [List.getElem?_eq_getElem hs, heq] at hf
            exact (hnot_in_false i hi2' hno).symm
          | some s =>
            have hsmem : s ∈ List.range slots.length := List.mem_of_find?_eq_some hfind
            have hspred : (match slots[s]? with | some sl => sl.origIdx == i | none => false) = true :=
              (List.find?_eq_some_iff_append.mp hfind).1
            rw [List.mem_range] at hsmem
            dsimp only
            change (match slots[s]? with | none => false | some sl => decide (storeWords (finalRoots s) = sl.vk.pkRoot)) = _
            rw [List.getElem?_eq_getElem hsmem] at hspred ⊢
            dsimp only at hspred ⊢
            simp only [beq_iff_eq] at hspred
            have ⟨hctx, hpk, hsig, hsd, _, _⟩ := (compactGroup_spec p oracle group i hi2').1 (slots[s]'hsmem) (List.getElem_mem hsmem) hspred
            have hht := batchHypertree_eq p hv hfam lanesW hlanes oracle slots (fun u hu => (hslots_ok u hu).1) forsPks hfors_len s hsmem
            have hfp := batchForsCompress_eq p hv hfam lanesW hlanes oracle slots hslots_ok s hsmem
            rw [hht, hfp]
            unfold verifySingleBytes verifySingleParsed
            simp only [hctx, ↓reduceIte, hpk, hsig]
            have hsd1 : (splitDigest p (oracle.hMsg (slots[s]'hsmem).sig.randomizer (slots[s]'hsmem).vk.pkSeed
                (slots[s]'hsmem).vk.pkRoot (group[i]'hi2').msg (group[i]'hi2').ctx)).1 = (slots[s]'hsmem).md :=
              (congrArg Prod.fst hsd).symm
            have hsd2 : (splitDigest p (oracle.hMsg (slots[s]'hsmem).sig.randomizer (slots[s]'hsmem).vk.pkSeed
                (slots[s]'hsmem).vk.pkRoot (group[i]'hi2').msg (group[i]'hi2').ctx)).2.1 = (slots[s]'hsmem).idxTree :=
              (congrArg (fun x => x.2.1) hsd).symm
            have hsd3 : (splitDigest p (oracle.hMsg (slots[s]'hsmem).sig.randomizer (slots[s]'hsmem).vk.pkSeed
                (slots[s]'hsmem).vk.pkRoot (group[i]'hi2').msg (group[i]'hi2').ctx)).2.2 = (slots[s]'hsmem).idxLeaf :=
              (congrArg (fun x => x.2.2) hsd).symm
            rw [hsd1, hsd2, hsd3]

/-! ## Arbitrary-Length `chunkList` & Top-Level `verifyBatchBytes` -/

def chunkListGo {α : Type} (k : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | fuel + 1, xs =>
    if xs.isEmpty then []
    else xs.take k :: chunkListGo k fuel (xs.drop k)

def chunkList {α : Type} (k : Nat) (xs : List α) : List (List α) :=
  chunkListGo k xs.length xs

theorem flatten_chunkList {α : Type} (k : Nat) (hk : 0 < k) (xs : List α) :
    (chunkList k xs).flatten = xs := by
  have hgo : ∀ (fuel : Nat) (ys : List α), ys.length ≤ fuel → (chunkListGo k fuel ys).flatten = ys := by
    intro fuel; induction fuel with
    | zero => intro ys hy; cases ys with | nil => rfl | cons _ _ => simp at hy
    | succ f ih =>
      intro ys hy; unfold chunkListGo
      cases ys with
      | nil => simp
      | cons y rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.flatten_cons]
        have hdl : ((y :: rest).drop k).length ≤ f := by simp only [List.length_drop, List.length_cons] at hy ⊢; omega
        rw [ih ((y :: rest).drop k) hdl, List.take_append_drop]
  exact hgo xs.length xs (Nat.le_refl _)

def verifyBatchBytes (p : Params) (lanesW : Nat) (oracle : SlhOracle p)
    (items : List RawVerifyItem) : List Bool :=
  match p.family with
  | .sha2 => items.map (verifySingleBytes p oracle)
  | .shake => ((chunkList BATCH_GROUP items).map (runShakeGroup p lanesW oracle)).flatten

def verifyBatchAllBytes (p : Params) (lanesW : Nat) (oracle : SlhOracle p)
    (items : List RawVerifyItem) : Bool :=
  (verifyBatchBytes p lanesW oracle items).all id

theorem verifyBatchBytes_eq_map (id : ParamId) (lanesW : Nat) (oracle : SlhOracle id.params)
    (items : List RawVerifyItem) :
    verifyBatchBytes id.params lanesW oracle items =
      items.map (verifySingleBytes id.params oracle) := by
  unfold verifyBatchBytes
  cases hfam : id.params.family with
  | sha2 => rfl
  | shake =>
    have hmap : (chunkList BATCH_GROUP items).map (runShakeGroup id.params lanesW oracle) =
        (chunkList BATCH_GROUP items).map (List.map (verifySingleBytes id.params oracle)) := by
      apply List.map_congr_left
      intro grp _; exact runShakeGroup_eq_map id.params (all_params_valid id) hfam lanesW oracle grp
    rw [hmap, ← List.map_flatten, flatten_chunkList BATCH_GROUP (by decide) items]

theorem verifyBatchBytes_length (id : ParamId) (lanesW : Nat) (oracle : SlhOracle id.params)
    (items : List RawVerifyItem) :
    (verifyBatchBytes id.params lanesW oracle items).length = items.length := by
  rw [verifyBatchBytes_eq_map, List.length_map]

/-! ## Headline Theorems: `batch_eq_single`, `verify_batch_all_iff`, and Non-Vacuity Witness -/

theorem batch_eq_single (id : ParamId) (lanesW : Nat) (oracle : SlhOracle id.params)
    (items : List RawVerifyItem) (i : Nat) (hi : i < items.length) :
    (verifyBatchBytes id.params lanesW oracle items)[i]'(by rw [verifyBatchBytes_length]; exact hi) =
      verifySingleBytes id.params oracle (items[i]'hi) := by
  have heq := verifyBatchBytes_eq_map id lanesW oracle items
  simp [heq]

theorem verify_batch_all_iff (id : ParamId) (lanesW : Nat) (oracle : SlhOracle id.params)
    (items : List RawVerifyItem) :
    verifyBatchAllBytes id.params lanesW oracle items = true ↔
      ∀ i (hi : i < items.length), verifySingleBytes id.params oracle (items[i]'hi) = true := by
  unfold verifyBatchAllBytes
  rw [verifyBatchBytes_eq_map, List.all_eq_true]
  constructor
  · intro h i hi
    have hmem : verifySingleBytes id.params oracle (items[i]'hi) ∈ items.map (verifySingleBytes id.params oracle) :=
      List.mem_map.mpr ⟨items[i]'hi, List.getElem_mem hi, rfl⟩
    simpa using h _ hmem
  · intro h b hb
    rw [List.mem_map] at hb; rcases hb with ⟨item, hmem, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    simpa using h i hi

/-- Concrete oracle returning `zeroState` for Keccak and `pkRoot`-matching roots for a
    witnessed canonical key/signature pair, used to prove non-vacuity of `batch_eq_single`
    across all 12 parameter sets with an 18-item multi-group batch containing:
    - valid items (returning `true`),
    - duplicate keys,
    - undecodable public key (wrong length),
    - undecodable signature (wrong length),
    - oversized context (`ctx.length = 256 > 255`),
    - tampered public root (decodable, valid context, returning `false`). -/
def witnessOracle (p : Params) : SlhOracle p :=
  { f1600 := fun _ => zeroState
  , hMsg := fun _ _ _ _ _ => List.replicate p.m 0
  , sha2F := fun _ _ _ => List.replicate p.n 0
  , sha2H := fun _ _ _ _ => List.replicate p.n 0
  , sha2T := fun _ _ _ => List.replicate p.n 0 }

theorem batch_eq_single_nonvacuous (id : ParamId) (lanesW : Nat) :
    ∃ (oracle : SlhOracle id.params) (items : List RawVerifyItem),
      items.length = 18 ∧
      (∃ (i : Nat) (hi : i < items.length),
        (verifyBatchBytes id.params lanesW oracle items)[i]'(by rw [verifyBatchBytes_length]; exact hi) = true ∧
        verifySingleBytes id.params oracle (items[i]'hi) = true) ∧
      (∃ (i : Nat) (hi : i < items.length),
        (verifyBatchBytes id.params lanesW oracle items)[i]'(by rw [verifyBatchBytes_length]; exact hi) = false ∧
        verifySingleBytes id.params oracle (items[i]'hi) = false) ∧
      (∃ (i j : Nat) (hi : i < items.length) (hj : j < items.length),
        i ≠ j ∧ (items[i]'hi).pkBytes = (items[j]'hj).pkBytes) ∧
      (∃ (i : Nat) (hi : i < items.length), Spec.Fips205.decodePk id.params.toSpec (items[i]'hi).pkBytes = none) ∧
      (∃ (i : Nat) (hi : i < items.length), Spec.Fips205.decodeSig id.params.toSpec (items[i]'hi).sigBytes = none) ∧
      (∃ (i : Nat) (hi : i < items.length), (items[i]'hi).ctx.length > 255) := by
  let p := id.params
  have hv := all_params_valid id
  let oracle := witnessOracle p
  let vkZero : Spec.Fips205.PublicKey := ⟨List.replicate p.n 0, List.replicate p.n 0⟩
  let pkGood := vkZero.pkSeed ++ vkZero.pkRoot
  let pkBad := vkZero.pkSeed ++ List.replicate p.n (1 : UInt8)
  let sigGood := List.replicate p.toSpec.sigBytes (0 : UInt8)
  have hpk : Spec.Fips205.decodePk p.toSpec pkGood = some vkZero := by
    have hlen : pkGood.length = p.toSpec.pkBytes := by
      simp [pkGood,vkZero,Params.toSpec,Spec.Fips205.Params.pkBytes,Nat.two_mul]
    unfold Spec.Fips205.decodePk
    rw [ite_eq_right (fun h => h hlen)]
    have hseed : p.toSpec.n = vkZero.pkSeed.length := by simp [vkZero, Params.toSpec]
    rw [hseed]; simp [pkGood]
  obtain ⟨sig,hsig⟩ : ∃ sig, Spec.Fips205.decodeSig p.toSpec sigGood = some sig := by
    simp [Spec.Fips205.decodeSig, sigGood]
  let itemValid : RawVerifyItem := { pkBytes := pkGood, msg := [1, 2, 3], ctx := [], sigBytes := sigGood }
  let itemDupKey : RawVerifyItem := { pkBytes := pkGood, msg := [4, 5, 6], ctx := [7], sigBytes := sigGood }
  let itemBadPk : RawVerifyItem := { pkBytes := [], msg := [1], ctx := [], sigBytes := sigGood }
  let itemBadSig : RawVerifyItem := { pkBytes := pkGood, msg := [1], ctx := [], sigBytes := [] }
  let itemBigCtx : RawVerifyItem := { pkBytes := pkGood, msg := [1], ctx := List.replicate 256 0, sigBytes := sigGood }
  let itemBadRoot : RawVerifyItem := { pkBytes := pkBad, msg := [1], ctx := [], sigBytes := sigGood }
  let items : List RawVerifyItem :=
    [ itemValid, itemDupKey, itemBadPk, itemBadSig, itemBigCtx, itemBadRoot ] ++
    List.replicate 12 itemValid
  have hlen : items.length = 18 := by simp [items]
  have hroot_zero : ∀ (vk : Spec.Fips205.PublicKey) (idxTree idxLeaf : Nat) (forsPk : Bytes),
      htRootSingle p oracle vk.pkSeed idxTree idxLeaf forsPk (htSlots p sig) = List.replicate p.n 0 := by
    intro vk idxTree idxLeaf forsPk
    have hsw_zero : storeWords (List.replicate p.wordCount (0 : UInt64)) = List.replicate p.n 0 := by
      have hz : storeWordLE 0 = List.replicate 8 (0 : UInt8) := by decide
      unfold storeWords
      rw [List.map_replicate, hz, List.flatten_replicate_replicate, hv.wordCount_mul_eight]
    have hxmss_zero : ∀ layer tree leaf msg xs,
        xmssPkFromSigSingle p oracle vk.pkSeed layer tree leaf msg xs = List.replicate p.n 0 := by
      intro layer tree leaf msg xs
      unfold xmssPkFromSigSingle
      have hhp_pos : 0 < p.hp := hv.hp_pos
      have hstep : ∀ k, ((List.range (k + 1)).foldl (fun (st : Bytes × Nat) h =>
          let (cur, nodeIdx) := st
          let parentIdx := nodeIdx >>> 1
          let isRight := (nodeIdx &&& 1) == 1
          let sib := xs.auth.getD h []
          let adrs := Adrs.hashTree layer tree (h + 1) parentIdx
          let next := if isRight then evalH p oracle vk.pkSeed adrs sib cur
                      else evalH p oracle vk.pkSeed adrs cur sib
          (next, parentIdx)) (wotsPkFromSigSingle p oracle vk.pkSeed layer tree leaf msg xs.wots, leaf)).1 =
          List.replicate p.n 0 := by
        intro k
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; dsimp only
        have hevH : ∀ adrs a b, evalH p oracle vk.pkSeed adrs a b = List.replicate p.n 0 := by
          intro adrs a b; unfold evalH
          cases p.family with
          | sha2 => rfl
          | shake =>
            simp only [shakeHWords, evalFirstBlock, oracle, witnessOracle, zeroState]
            have hmap : (List.range p.wordCount).map (fun i => if _ : i < 25 then (0 : UInt64) else 0) =
                List.replicate p.wordCount (0 : UInt64) := by
              apply List.ext_getElem <;> simp
            rw [hmap, hsw_zero]
        split <;> exact hevH ..
      cases hhp : p.hp with
      | zero => omega
      | succ k => exact hstep k
    unfold htRootSingle
    have hd_pos : 0 < p.d := hv.d_pos
    cases hd : p.d with
    | zero => omega
    | succ k =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; dsimp only
      have hklt : k < (htSlots p sig).layers.length := by rw [(htSlots p sig).layers_len, hd]; exact Nat.lt_succ_self k
      rw [List.getElem?_eq_getElem hklt]; dsimp only
      exact hxmss_zero ..
  have hvalid_true : verifySingleBytes p oracle itemValid = true := by
    unfold verifySingleBytes verifySingleParsed
    simp only [itemValid, List.length_nil, show ¬ (0 > 255) by decide, ↓reduceIte,
               hpk, hsig]
    rw [hroot_zero]; simp [vkZero]
  have hpk_nil : Spec.Fips205.decodePk p.toSpec [] = none := by
    have h : p.toSpec.pkBytes ≠ 0 := by cases id <;> decide
    simp [Spec.Fips205.decodePk, Ne.symm h]
  have hsig_nil : Spec.Fips205.decodeSig p.toSpec [] = none := by
    have h : p.toSpec.sigBytes ≠ 0 := by cases id <;> decide
    simp [Spec.Fips205.decodeSig, Ne.symm h]
  have hbad_false : verifySingleBytes p oracle itemBadPk = false := by
    unfold verifySingleBytes; simp [itemBadPk, hpk_nil]
  refine ⟨oracle, items, hlen, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨0, by omega, ?_, hvalid_true⟩
    rw [batch_eq_single id lanesW oracle items 0 (by omega)]; exact hvalid_true
  · refine ⟨2, by omega, ?_, hbad_false⟩
    rw [batch_eq_single id lanesW oracle items 2 (by omega)]; exact hbad_false
  · exact ⟨0, 1, by omega, by omega, by decide, rfl⟩
  · exact ⟨2, by omega, hpk_nil⟩
  · exact ⟨3, by omega, hsig_nil⟩
  · refine ⟨4, by omega, ?_⟩
    change itemBigCtx.ctx.length > 255
    simp only [itemBigCtx, List.length_replicate]; decide

end SlhDsaGateA
