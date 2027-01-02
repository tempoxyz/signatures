import SlhDsaGateA.Lanes.Digest
import SlhDsaGateA.Shake

namespace SlhDsaGateA.Lanes
open Aeneas Aeneas.Std Result slh_dsa_lanes.hashes.shake
open Spec.Keccak Spec.Fips205
set_option maxHeartbeats 1500000
set_option maxRecDepth 2400

/-- Present the 32 specification address bytes to the production loader. -/
def addressSlice (a : Adrs) : Slice U8 :=
  Slice.from (a.bytes.map fun b => (⟨b.toBitVec⟩ : U8)) (by
    simp [Adrs.bytes, toByte]; scalar_tac)

private theorem address_bytes (a : Adrs) : Wire.bytes (addressSlice a) = a.bytes := by
  simp [Wire.bytes, addressSlice, Slice.from_val, Wire.byte, Function.comp_def]

private theorem index_ok (i : Usize) (hi : i.val < 35) :
    ∃ n, slh_dsa_lanes.wots.chain i = ok n ∧ slh_dsa_lanes.fors.index i = ok n ∧
      n.val = i.val := by
  have h : i.val ≤ UScalar.max .U32 := by scalar_tac
  have e := UScalar.cast_inBounds_spec .U32 i h
  simp only [lift, WP.spec_ok] at e
  refine ⟨UScalar.cast .U32 i, ?_, ?_, e⟩ <;>
    simp only [slh_dsa_lanes.wots.chain, slh_dsa_lanes.fors.index,
      slh_dsa_lanes.Usize.Insts.CoreConvertTryIntoU32.try_into,
      slh_dsa_lanes.U32.Insts.CoreConvertTryFromUsize.try_from,
      core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,
      core.num.tryFromUScalar, ite_eq_left h, bind_ok, Mono.result_expect]

private theorem f_length (seed msg : Bytes) (a : Adrs) :
    (Spec.Fips205.F shake_128s seed a msg).length = 16 := by
  have len (s : State) (pos n : Nat) : (squeeze 136 s pos n).length = n := by
    induction n generalizing s pos with
    | zero => rfl
    | succ n ih => simp only [squeeze, List.length_cons, ih]
  exact len (finalize 136 31 (absorb 136 (seed ++ a.bytes ++ msg))) 0 16

/-- One in-place F step. Only the permutation and the word fold are mathematical. -/
def fStep (t : Array U64 25#usize) (a : Adrs) (node : Slice U8) : Result (Slice U8) := do
  let wa ← load (addressSlice a) zeroSeed
  let wm ← load node zeroNode
  store (firstTwo (keccakF1600 (rateWords (rateWords (lanes t, 2) wa 4) wm 2).1)) node

private theorem f_step (seed node : Slice U8) (a : Adrs)
    (hs : seed.val.length = 16) (hn : node.val.length = 16)
    {t} (ht : template (seedWords (Wire.bytes seed)) 2#usize 2#usize = ok t) :
    ∃ out, fStep t a node = ok out ∧ out.val.length = 16 ∧
      Wire.bytes out = Spec.Fips205.F shake_128s (Wire.bytes seed) a (Wire.bytes node) := by
  obtain ⟨_, wa, wm, u, out, _, _, ha, hm, hu, ho, he⟩ :=
    keccak_lanes_refines_fips205 seed (addressSlice a) node node a hs (address_bytes a) (.inl hn) hn
  simp only [hn, ↓reduceIte, ht] at hm hu ho he
  have eq := Result.ok_injective hu
  subst u
  refine ⟨out, ?_, ?_, he⟩
  · simp only [fStep, ha, hm, bind_ok]; exact ho
  · simpa [Wire.bytes] using (congrArg List.length he).trans (f_length _ _ _)

/-- An Algorithm 5 fold with a single template, the checked Rust chain
index, and both production loads and the in-place store at each step.
This is a single lane, not the parallel refill loop. -/
theorem wots_chain_lane_refines_fips205 (seed x : Slice U8) (a : Adrs)
    (i : Usize) (start steps : Nat) (hs : seed.val.length = 16)
    (hx : x.val.length = 16) (hi : i.val < 35) :
    ∃ n t out, slh_dsa_lanes.wots.chain i = ok n ∧ n.val = i.val ∧
      template (seedWords (Wire.bytes seed)) 2#usize 2#usize = ok t ∧
      (List.range steps).foldlM (fun v j => fStep t { a with word2 := n.val, word3 := start + j } v) x =
        ok out ∧ out.val.length = 16 ∧
      Wire.bytes out = Spec.Fips205.chain shake_128s (Wire.bytes x) start steps
        (Wire.bytes seed) { a with word2 := i.val } := by
  obtain ⟨n, hn, _, en⟩ := index_ok i hi
  obtain ⟨t, ht, _⟩ := template_refines_fips205 (Wire.bytes seed) a (Wire.bytes x)
    (by simp [Wire.bytes, hs]) (.inl (by simp [Wire.bytes, hx]))
  rw [ite_eq_left (show (Wire.bytes x).length = 16 by simp [Wire.bytes, hx])] at ht
  refine ⟨n, t, ?_⟩
  rw [en]
  have go (js : List Nat) (v : Slice U8) (hv : v.val.length = 16) :
      ∃ out, js.foldlM (fun z j => fStep t {a with word2 := i.val, word3 := start + j} z) v = ok out ∧
        out.val.length = 16 ∧ Wire.bytes out =
          js.foldl (fun z j => Spec.Fips205.F shake_128s (Wire.bytes seed)
            {a with word2 := i.val, word3 := start + j} z) (Wire.bytes v) := by
    induction js generalizing v with
    | nil => exact ⟨v, rfl, hv, rfl⟩
    | cons j js ih =>
      obtain ⟨u, hu, hl, he⟩ := f_step seed v {a with word2 := i.val, word3 := start + j} hs hv ht
      obtain ⟨out, ho, hlen, e⟩ := ih u hl
      refine ⟨out, ?_, hlen, ?_⟩
      · rw [List.foldlM_cons, hu, show ok u = (pure u : Result _) from rfl, pure_bind]; exact ho
      · rw [List.foldl_cons, ← he]; exact e
  obtain ⟨out, h⟩ := go (List.range steps) x hx
  exact ⟨out, hn, rfl, ht, h⟩

open slh_dsa_gate_a

/-- The load and store equations for the T compression of ordered lane outputs. -/
def compresses (seed : Slice U8) (a : Adrs) (nodes : List (Slice U8)) (dst out : Slice U8) : Prop :=
  ∃ ws wa words, load seed zeroSeed = ok ws ∧ load (addressSlice a) zeroSeed = ok wa ∧
    List.Forall₂ (fun b w => load b zeroNode = ok w) nodes words ∧
    store (firstTwo (finalize 136 31 (bytePos (words.foldl (fun st w => rateWords st w 2)
      (rateWords (rateWords (State.zero, 0) ws 2) wa 4))))) dst = ok out

private theorem compress_lanes (seed dst : Slice U8) (a : Adrs) (count : Nat)
    (run : Nat → Slice U8 → Prop) (value : Nat → Bytes)
    (hs : seed.val.length = 16) (hd : dst.val.length = 16)
    (each : ∀ i < count, ∃ z, run i z ∧ z.val.length = 16 ∧ Wire.bytes z = value i) :
    ∃ nodes out, List.Forall₂ run (List.range count) nodes ∧
      compresses seed a nodes dst out ∧
      Wire.bytes out = Spec.Fips205.T shake_128s (Wire.bytes seed) a
        ((List.range count).flatMap value) := by
  have collect (is : List Nat) (h : ∀ i ∈ is, i < count) :
      ∃ nodes, List.Forall₂ run is nodes ∧ (∀ b ∈ nodes, b.val.length = 16) ∧
        nodes.flatMap Wire.bytes = is.flatMap value := by
    induction is with
    | nil => exact ⟨[], .nil, by simp, rfl⟩
    | cons i is ih =>
      obtain ⟨z, hz, hl, he⟩ := each i (h i (by simp))
      obtain ⟨zs, hzs, hls, hes⟩ := ih (fun j hj => h j (by simp [hj]))
      exact ⟨z :: zs, .cons hz hzs, List.forall_mem_cons.mpr ⟨hl, hls⟩,
        by rw [List.flatMap_cons, List.flatMap_cons, he, hes]⟩
  obtain ⟨zs, hz, hl, he⟩ := collect (List.range count) (fun _ h => List.mem_range.mp h)
  obtain ⟨ws, wa, words, out, hw, ha, hm, ho, e⟩ :=
    t_lane_refines_fips205 seed (addressSlice a) dst a zs hs (address_bytes a) hl hd
  rw [he] at e
  exact ⟨zs, out, hz, ⟨ws, wa, words, hw, ha, hm, ho⟩, e⟩

/-- One of the 35 chains in a decoded XMSS layer. -/
def wotsLane (seed : Slice U8) (w : slh_dsa.wots.WotsSig) (msg : Bytes) (a : Adrs)
    (i : Nat) (out : Slice U8) : Prop :=
  let start := (wotsDigits shake_128s msg)[i]!
  ∃ v, ∃ k : Usize, ∃ n t, w.val[i]? = some v ∧ k.val = i ∧ slh_dsa_lanes.wots.chain k = ok n ∧
    template (seedWords (Wire.bytes seed)) 2#usize 2#usize = ok t ∧
    (List.range (15 - start)).foldlM
      (fun z j => fStep t {a with word2 := n.val, word3 := start + j} z) v.to_slice = ok out

/-- Algorithm 8 at each of the seven layers. All 35 initial values come
from the release decoder. The ordering and digit calculation are FIPS 205,
not a claim about the Rust parallel scheduler. -/
theorem wots_layer_refines_fips205 (seed sig dst : Slice U8) (msg : Bytes) (a : Adrs)
    (layer : Nat) (hs : seed.val.length = 16) (hsig : sig.val.length = 7856)
    (hd : dst.val.length = 16) (hl : layer < 7) :
    ∃ s row nodes out,
      slh_dsa.signature_encoding.Signature.Insts.CoreConvertTryFromSharedSliceU8.try_from sig =
        ok (.Ok s) ∧ s.ht_sig.val[layer]? = some row ∧
      List.Forall₂ (wotsLane seed row.sig msg a) (List.range 35) nodes ∧
      compresses seed (wotsPkAdrs a) nodes dst out ∧
      Wire.bytes out = Spec.Fips205.wotsPkFromSig shake_128s
        (((Wire.bytes sig).drop (2928 + layer * 704)).take 560) msg (Wire.bytes seed) a := by
  obtain ⟨s, he, _, rows⟩ := Wire.Shake.sig_lanes_refine_fips205 sig hsig
  obtain ⟨row, hr, hw, _⟩ := rows layer hl
  refine ⟨s, row, ?_⟩
  let bs := ((Wire.bytes sig).drop (2928 + layer * 704)).take 560
  let digit (i : Nat) := (wotsDigits shake_128s msg)[i]!
  let value (i : Nat) := Spec.Fips205.chain shake_128s (block shake_128s bs i)
    (digit i) (15 - digit i) (Wire.bytes seed) {a with word2 := i}
  have each (i : Nat) (hi : i < 35) :
      ∃ z, wotsLane seed row.sig msg a i z ∧ z.val.length = 16 ∧ Wire.bytes z = value i := by
    obtain ⟨v, hv, ev⟩ := hw i hi
    have hblock : Wire.bytes v.to_slice = block shake_128s bs i := by
      simp only [Wire.bytes, Array.to_slice, Slice.from_val]
      change v.val.map Wire.byte = (bs.drop (i * 16)).take 16
      rw [ev]
      change (((Wire.bytes sig).drop 2928).drop ((layer * 44 + i) * 16)).take 16 = _
      unfold bs
      rw [List.drop_take, List.drop_drop, List.drop_drop, List.take_take,
        show min 16 (560 - i * 16) = 16 by omega,
        show 2928 + (layer * 44 + i) * 16 = 2928 + layer * 704 + i * 16 by omega]
    let k := Usize.ofNat i (by scalar_tac)
    have ek : k.val = i := by simp [k]
    obtain ⟨n, t, out, hn, _, ht, ho, len, eq⟩ := wots_chain_lane_refines_fips205
      seed v.to_slice a k (digit i) (15 - digit i) hs (by simp [Array.to_slice, Slice.from_val, v.property]) (by omega)
    rw [ek, hblock] at eq
    exact ⟨out, ⟨v, k, n, t, hv, ek, hn, ht, ho⟩, len, eq⟩
  obtain ⟨nodes, out, hnodes, hcomp, eq⟩ :=
    compress_lanes seed dst (wotsPkAdrs a) 35 _ value hs hd each
  exact ⟨nodes, out, he, hr, hnodes, hcomp, eq⟩

/-- The two H inputs are loaded separately, as in the `h_many` callback. -/
def hStep (t : Array U64 25#usize) (a : Adrs) (left right dst : Slice U8) :
    Result (Slice U8) := do
  let wa ← load (addressSlice a) zeroSeed
  let wl ← load left zeroNode
  let wr ← load right zeroNode
  let st := rateWords (rateWords (rateWords (lanes t, 2) wa 4) wl 2) wr 2
  store (firstTwo (keccakF1600 st.1)) dst

theorem h_pair_lane_refines_fips205 (seed left right dst : Slice U8) (a : Adrs)
    (hs : seed.val.length = 16) (hl : left.val.length = 16)
    (hr : right.val.length = 16) (hd : dst.val.length = 16) :
    ∃ t out, template (seedWords (Wire.bytes seed)) 2#usize 4#usize = ok t ∧
      hStep t a left right dst = ok out ∧ out.val.length = 16 ∧
      Wire.bytes out = Spec.Fips205.H shake_128s (Wire.bytes seed) a
        (Wire.bytes left ++ Wire.bytes right) := by
  have hm : (Wire.bytes left ++ Wire.bytes right).length = 32 := by simp [Wire.bytes, hl, hr]
  obtain ⟨t, out, ht, ho, he⟩ := template_store_refines_fips205 (Wire.bytes seed) a
    (Wire.bytes left ++ Wire.bytes right) dst (by simp [Wire.bytes, hs]) (.inr hm) hd
  simp only [hm, show (32 : Nat) ≠ 16 by decide, ↓reduceIte] at ht he
  have al : (addressSlice a).val.length = 32 := by simp [addressSlice, Slice.from_val, Adrs.bytes, toByte]
  obtain ⟨wa, ha, ea, _⟩ := load_absorb_refines_fips205 (addressSlice a) zeroSeed
    (lanes t) 2 (.inr al) (by decide) (.inr (by simp [zeroSeed, Slice.from_val]))
  obtain ⟨wl, hwl, el, _⟩ := load_absorb_refines_fips205 left zeroNode
    (rateWords (lanes t, 2) wa 4).1 6 (.inl hl) (by decide)
    (.inl (by simp [zeroNode, Slice.from_val, hl]))
  obtain ⟨wr, hwr, er, _⟩ := load_absorb_refines_fips205 right zeroNode
    (rateWords (rateWords (lanes t, 2) wa 4) wl 2).1 8 (.inl hr) (by decide)
    (.inl (by simp [zeroNode, Slice.from_val, hr]))
  rw [address_bytes, al] at ea
  rw [hl] at el
  rw [hr] at er
  rw [List.foldl_append, List.foldl_append, ea] at ho
  change store (firstTwo (keccakF1600 ((Wire.bytes right).foldl (absorbByte 136)
    ((Wire.bytes left).foldl (absorbByte 136) ((rateWords (lanes t, 2) wa 4).1, 8 * 6))).1))
    dst = ok out at ho
  rw [el] at ho
  change store (firstTwo (keccakF1600 ((Wire.bytes right).foldl (absorbByte 136)
    ((rateWords (rateWords (lanes t, 2) wa 4) wl 2).1, 8 * 8)).1)) dst = ok out at ho
  rw [er] at ho
  refine ⟨t, out, ht, ?_, ?_, he⟩
  · simp only [hStep, ha, hwl, hwr, bind_ok]; exact ho
  · have h := (congrArg List.length he).trans
      (f_length (Wire.bytes seed) (Wire.bytes left ++ Wire.bytes right) a)
    simpa [Wire.bytes] using h

/-- A path records successful uses of the extracted H template, loaders
and writer, sourcing siblings from the decoded array in order. -/
def path (seed : Slice U8) (a : Adrs) (auth : List (Array U8 16#usize)) (idx : Nat) :
    List Nat → Slice U8 → Nat → Slice U8 → Prop
  | [], v, _, out => out = v
  | j :: js, v, ti, out =>
    let left := (idx / 2 ^ j) % 2 = 0
    let parent := if left then ti / 2 else (ti - 1) / 2
    ∃ sib t u, auth[j]? = some sib ∧
      template (seedWords (Wire.bytes seed)) 2#usize 4#usize = ok t ∧
      hStep t {a with word2 := j + 1, word3 := parent}
        (if left then v else sib.to_slice) (if left then sib.to_slice else v) v = ok u ∧
      path seed a auth idx js u parent out

private theorem path_ok (seed x : Slice U8) (a : Adrs) (auth : List (Array U8 16#usize))
    (idx tree height : Nat) (bs : Bytes) (hs : seed.val.length = 16) (hx : x.val.length = 16)
    (siblings : ∀ j < height, ∃ v, auth[j]? = some v ∧ v.val.map Wire.byte = block shake_128s bs j) :
    ∃ out, path seed a auth idx (List.range height) x tree out ∧ out.val.length = 16 ∧
      Wire.bytes out = Spec.Fips205.climb shake_128s (Wire.bytes x) idx tree bs height
        (Wire.bytes seed) a := by
  unfold Spec.Fips205.climb
  have hj : ∀ j ∈ List.range height, j < height := fun _ h => List.mem_range.mp h
  generalize List.range height = js at hj ⊢
  induction js generalizing x tree with
  | nil => exact ⟨x, rfl, hx, rfl⟩
  | cons j js ih =>
    obtain ⟨sib, hv, ev⟩ := siblings j (hj j (by simp))
    have hlen : sib.to_slice.val.length = 16 := by simp [Array.to_slice, Slice.from_val, sib.property]
    have he : Wire.bytes sib.to_slice = block shake_128s bs j := by
      simpa only [Wire.bytes, Array.to_slice, Slice.from_val] using ev
    have hjs : ∀ k ∈ js, k < height := fun k h => hj k (by simp [h])
    by_cases h : (idx / 2 ^ j) % 2 = 0
    · obtain ⟨t, u, ht, hu, hl, eu⟩ := h_pair_lane_refines_fips205 seed x sib.to_slice x
        {a with word2 := j + 1, word3 := tree / 2} hs hx hlen hx
      obtain ⟨z, hz, len, eq⟩ := ih u (tree / 2) hl hjs
      refine ⟨z, ?_, len, ?_⟩
      · simp only [path, h, ↓reduceIte]; exact ⟨sib, t, u, hv, ht, hu, hz⟩
      · rw [eu, he] at eq
        simp only [List.foldl_cons, h, ↓reduceIte]; exact eq
    · obtain ⟨t, u, ht, hu, hl, eu⟩ := h_pair_lane_refines_fips205 seed sib.to_slice x x
        {a with word2 := j + 1, word3 := (tree - 1) / 2} hs hlen hx hx
      obtain ⟨z, hz, len, eq⟩ := ih u ((tree - 1) / 2) hl hjs
      refine ⟨z, ?_, len, ?_⟩
      · simp only [path, h, ↓reduceIte]; exact ⟨sib, t, u, hv, ht, hu, hz⟩
      · rw [eu, he] at eq
        simp only [List.foldl_cons, h, ↓reduceIte]; exact eq

/-- A FORS leaf and twelve H steps, including the Rust tree number
conversion used by the address callback. -/
def forsLane (seed : Slice U8) (sig : slh_dsa.fors.ForsSignature) (md : Bytes)
    (a : Adrs) (i : Nat) (out : Slice U8) : Prop :=
  let idx := (base2b md 12 14)[i]!
  ∃ row, ∃ k : Usize, ∃ n t x, sig.val[i]? = some row ∧ k.val = i ∧
    slh_dsa_lanes.fors.index k = ok n ∧
    template (seedWords (Wire.bytes seed)) 2#usize 2#usize = ok t ∧
    fStep t {a with word2 := 0, word3 := n.val * 2 ^ 12 + idx} row.sk.to_slice = ok x ∧
    path seed a row.auth.val idx (List.range 12) x (n.val * 2 ^ 12 + idx) out

/-- Algorithm 17, starting at the release decoder. Every secret and every
sibling is taken from its decoded field. The tree order, address arithmetic,
and SHAKE permutation remain mathematical. -/
theorem fors_lanes_refine_fips205 (seed sig dst : Slice U8) (md : Bytes) (a : Adrs)
    (hs : seed.val.length = 16) (hsig : sig.val.length = 7856) (hd : dst.val.length = 16) :
    ∃ s nodes out,
      slh_dsa.signature_encoding.Signature.Insts.CoreConvertTryFromSharedSliceU8.try_from sig =
        ok (.Ok s) ∧ List.Forall₂ (forsLane seed s.fors_sig md a) (List.range 14) nodes ∧
      compresses seed {a.setTypeAndClear FORS_ROOTS with keypair := a.keypair} nodes dst out ∧
      Wire.bytes out = Spec.Fips205.forsPkFromSig shake_128s
        (((Wire.bytes sig).drop 16).take 2912) md (Wire.bytes seed) a := by
  obtain ⟨s, he, rows, _⟩ := Wire.Shake.sig_lanes_refine_fips205 sig hsig
  let bs := ((Wire.bytes sig).drop 16).take 2912
  let idx (i : Nat) := (base2b md 12 14)[i]!
  let leaf (i : Nat) := i * 2 ^ 12 + idx i
  let auth (i : Nat) := (bs.drop ((i * 13 + 1) * 16)).take 192
  let value (i : Nat) := Spec.Fips205.climb shake_128s (Spec.Fips205.F shake_128s
    (Wire.bytes seed) {a with word2 := 0, word3 := leaf i} (block shake_128s bs (i * 13)))
    (idx i) (leaf i) (auth i) 12 (Wire.bytes seed) a
  have each (i : Nat) (hi : i < 14) :
      ∃ z, forsLane seed s.fors_sig md a i z ∧ z.val.length = 16 ∧ Wire.bytes z = value i := by
    obtain ⟨row, hrow, hsk, ha⟩ := rows i hi
    let k := Usize.ofNat i (by scalar_tac)
    have ek : k.val = i := by simp [k]
    obtain ⟨n, _, hn, en⟩ := index_ok k (by omega)
    rw [ek] at en
    have siblings (j : Nat) (hj : j < 12) :
        ∃ v, row.auth.val[j]? = some v ∧ v.val.map Wire.byte = block shake_128s (auth i) j := by
      obtain ⟨v, hv, ev⟩ := ha j hj
      refine ⟨v, hv, ?_⟩
      rw [ev]
      change (bs.drop ((i * 13 + (j + 1)) * 16)).take 16 = ((auth i).drop (j * 16)).take 16
      unfold auth
      conv_rhs =>
        rw [List.drop_take, List.drop_drop, List.take_take, show min 16 (192 - j * 16) = 16 by omega]
      rw [show (i * 13 + (j + 1)) * 16 = (i * 13 + 1) * 16 + j * 16 by omega]
    have hl : row.sk.to_slice.val.length = 16 := by simp [Array.to_slice, Slice.from_val, row.sk.property]
    have es : Wire.bytes row.sk.to_slice = block shake_128s bs (i * 13) := by
      simpa only [Wire.bytes, Array.to_slice, Slice.from_val, bs] using hsk
    obtain ⟨t, ht, _⟩ := template_refines_fips205 (Wire.bytes seed) a (Wire.bytes row.sk.to_slice)
      (by simp [Wire.bytes, hs]) (.inl (by simp [Wire.bytes]))
    rw [ite_eq_left (show (Wire.bytes row.sk.to_slice).length = 16 by simp [Wire.bytes])] at ht
    obtain ⟨x, hx, lx, ex⟩ := f_step seed row.sk.to_slice {a with word2 := 0, word3 := leaf i} hs hl ht
    obtain ⟨z, hz, lz, ez⟩ := path_ok seed x a row.auth.val (idx i) (leaf i) 12 (auth i) hs lx siblings
    rw [ex, es] at ez
    refine ⟨z, ⟨row, k, n, t, x, hrow, ek, hn, ht, ?_, ?_⟩, lz, ez⟩
    · rw [en]; exact hx
    · rw [en]; exact hz
  obtain ⟨nodes, out, hz, hc, eq⟩ := compress_lanes seed dst
    {a.setTypeAndClear FORS_ROOTS with keypair := a.keypair} 14 _ value hs hd each
  exact ⟨s, nodes, out, he, hz, hc, eq⟩

/-- Traverse the seven decoded layers in specification order. Each step
uses all WOTS+ chain outputs as T inputs, then climbs the XMSS path. -/
def layers (seed : Slice U8) (s : slh_dsa.signature_encoding.Signature) :
    List Nat → Bytes → Nat → Nat → Bytes → Prop
  | [], msg, _, _, root => root = msg
  | j :: js, msg, tree, leaf, root =>
    let a := {Adrs.zero with layer := j, tree := tree}
    let w := {a.setTypeAndClear WOTS_HASH with keypair := leaf}
    ∃ row nodes node next, s.ht_sig.val[j]? = some row ∧
      List.Forall₂ (wotsLane seed row.sig msg w) (List.range 35) nodes ∧
      compresses seed (wotsPkAdrs w) nodes seed node ∧
      path seed (a.setTypeAndClear TREE) row.auth.val leaf (List.range 9) node leaf next ∧
      layers seed s js (Wire.bytes next) (tree >>> 9) (tree % 2 ^ 9) root

private theorem layers_ok (seed sig : Slice U8) (s : slh_dsa.signature_encoding.Signature)
    (msg pkRoot : Bytes) (tree leaf : Nat) (hs : seed.val.length = 16)
    (hsig : sig.val.length = 7856)
    (dec : slh_dsa.signature_encoding.Signature.Insts.CoreConvertTryFromSharedSliceU8.try_from sig =
      ok (.Ok s)) :
    ∃ root, layers seed s (List.range 7) msg tree leaf root ∧
      (root == pkRoot) = Spec.Fips205.htVerify shake_128s msg ((Wire.bytes sig).drop 2928)
        (Wire.bytes seed) tree leaf pkRoot := by
  obtain ⟨s', dec', _, rows⟩ := Wire.Shake.sig_lanes_refine_fips205 sig hsig
  rw [dec] at dec'
  cases Result.ok_injective dec'
  unfold Spec.Fips205.htVerify
  rw [show shake_128s.d = 7 from rfl]
  have hj : ∀ j ∈ List.range 7, j < 7 := fun _ h => List.mem_range.mp h
  generalize List.range 7 = js at hj ⊢
  induction js generalizing msg tree leaf with
  | nil => exact ⟨msg, rfl, rfl⟩
  | cons j js ih =>
    have hj' := hj j (by simp)
    let a := {Adrs.zero with layer := j, tree := tree}
    let w := {a.setTypeAndClear WOTS_HASH with keypair := leaf}
    let bs := (((Wire.bytes sig).drop 2928).drop (j * 704)).take 704
    obtain ⟨s', row, nodes, node, ed, hr, hn, hc, en⟩ :=
      wots_layer_refines_fips205 seed sig seed msg w j hs hsig hs hj'
    rw [dec] at ed
    cases Result.ok_injective ed
    obtain ⟨row', hr', _, ha⟩ := rows j hj'
    rw [hr] at hr'
    cases Option.some.inj hr'
    have hlen : node.val.length = 16 := by
      have tlen (seed : Bytes) (a : Adrs) (m : Bytes) :
          (Spec.Fips205.T shake_128s seed a m).length = 16 := f_length seed m a
      have h := congrArg List.length en
      unfold Spec.Fips205.wotsPkFromSig at h
      simp only [tlen] at h
      simpa only [Wire.bytes, List.length_map] using h
    have siblings (k : Nat) (hk : k < 9) : ∃ v, row.auth.val[k]? = some v ∧
        v.val.map Wire.byte = block shake_128s ((bs.drop 560).take 144) k := by
      obtain ⟨v, hv, ev⟩ := ha k hk
      refine ⟨v, hv, ?_⟩
      rw [ev]
      change (((Wire.bytes sig).drop 2928).drop ((j * 44 + (35 + k)) * 16)).take 16 =
        (((bs.drop 560).take 144).drop (k * 16)).take 16
      unfold bs
      simp only [List.drop_take, List.drop_drop, List.take_take]
      rw [show min 16 (min 144 (704 - 560) - k * 16) = 16 by omega]
      congr 1; congr 1; omega
    obtain ⟨next, hpath, _, eq⟩ := path_ok seed node (a.setTypeAndClear TREE) row.auth.val
      leaf leaf 9 ((bs.drop 560).take 144) hs hlen siblings
    have ew : ((Wire.bytes sig).drop (2928 + j * 704)).take 560 = bs.take 560 := by
      unfold bs; rw [List.take_take, List.drop_drop]; rfl
    rw [en, ew] at eq
    obtain ⟨root, hruns, er⟩ := ih (Wire.bytes next) (tree >>> 9) (tree % 2 ^ 9)
      (fun k h => hj k (by simp [h]))
    refine ⟨root, ⟨row, nodes, node, next, hr, hn, hc, hpath, hruns⟩, ?_⟩
    rw [eq] at er
    rw [List.foldl_cons]
    exact er

/-- Verification with the decoded fields, FIPS message digest and address
arithmetic, and the lane equations above. The Rust verifier's control flow,
dispatch and permutation implementation are outside this relation. -/
def verifyLanes (k : core.result.Result slh_dsa.verifying_key.VerifyingKey signature.error.Error)
    (s : core.result.Result slh_dsa.signature_encoding.Signature signature.error.Error)
    (msg ctx : Bytes) (answer : Bool) : Prop :=
  if ctx.length > 255 then answer = false else
  match k, s with
  | .Ok vk, .Ok sig =>
    let seed := vk.pk_seed.to_slice
    let pk := Wire.Shake.keyView vk
    let digest := Hmsg shake_128s (Wire.Shake.sigView sig).randomizer pk.pkSeed pk.pkRoot
      ([0x00, UInt8.ofNat ctx.length] ++ ctx ++ msg)
    let tree := digestTree shake_128s digest
    let leaf := digestLeaf shake_128s digest
    let a := {{Adrs.zero with tree := tree}.setTypeAndClear FORS_TREE with keypair := leaf}
    ∃ nodes node root,
      List.Forall₂ (forsLane seed sig.fors_sig (digest.take 21) a) (List.range 14) nodes ∧
      compresses seed {a.setTypeAndClear FORS_ROOTS with keypair := leaf} nodes seed node ∧
      layers seed sig (List.range 7) (Wire.bytes node) tree leaf root ∧
      answer = (root == pk.pkRoot)
  | _, _ => answer = false

/-- The extracted decoders return normally on arbitrary wire inputs. With
the specification schedule, the extracted lane operations witness the FIPS
205 verification result, including rejection and oversized contexts. -/
private theorem verify_exists (pk sig : Slice U8) (msg ctx : Bytes) :
    ∃ k s answer,
      slh_dsa.verifying_key.VerifyingKey.Insts.CoreConvertTryFromSharedSliceU8.try_from pk = ok k ∧
      slh_dsa.signature_encoding.Signature.Insts.CoreConvertTryFromSharedSliceU8.try_from sig = ok s ∧
      verifyLanes k s msg ctx answer ∧
      answer = Spec.Fips205.verify shake_128s (Wire.bytes pk) msg ctx (Wire.bytes sig) := by
  obtain ⟨k, hk, ek⟩ := Wire.Shake.key_refines pk
  obtain ⟨s, hs, es⟩ := Wire.Shake.sig_refines sig
  refine ⟨k, s, _, hk, hs, ?_, rfl⟩
  unfold verifyLanes Spec.Fips205.verify
  by_cases hc : ctx.length > 255
  · simp only [hc, ↓reduceIte]
  simp only [hc, ↓reduceIte, Spec.Fips205.verifyInternal, ← ek, ← es]
  cases k with
  | Err _ => cases s <;> rfl
  | Ok vk =>
    cases s with
    | Err _ => rfl
    | Ok sg =>
      change some (Wire.Shake.sigView sg) = Spec.Fips205.decodeSig shake_128s (Wire.bytes sig) at es
      unfold Spec.Fips205.decodeSig at es
      split at es
      · cases es
      rename_i hlen
      have hsig : sig.val.length = 7856 := by
        have h : (Wire.bytes sig).length = shake_128s.sigBytes := by simpa using hlen
        simpa only [Wire.bytes, List.length_map, show shake_128s.sigBytes = 7856 by decide] using h
      have ev := Option.some.inj es
      have ef : (Wire.Shake.sigView sg).forsSig = ((Wire.bytes sig).drop 16).take 2912 :=
        congrArg Signature.forsSig ev
      have eh : (Wire.Shake.sigView sg).htSig = (Wire.bytes sig).drop 2928 :=
        congrArg Signature.htSig ev
      let seed := vk.pk_seed.to_slice
      let key := Wire.Shake.keyView vk
      have hseed : seed.val.length = 16 := by
        simp [seed, Array.to_slice, Slice.from_val, vk.pk_seed.property]
      have eseed : Wire.bytes seed = key.pkSeed := by
        simp [seed, Array.to_slice, Slice.from_val, Wire.bytes, key, Wire.Shake.keyView]
      let digest := Hmsg shake_128s (Wire.Shake.sigView sg).randomizer key.pkSeed key.pkRoot
        ([0x00, UInt8.ofNat ctx.length] ++ ctx ++ msg)
      let tree := digestTree shake_128s digest
      let leaf := digestLeaf shake_128s digest
      let a := {{Adrs.zero with tree := tree}.setTypeAndClear FORS_TREE with keypair := leaf}
      obtain ⟨sg', nodes, node, ed, hn, hcomp, en⟩ := fors_lanes_refine_fips205
        seed sig seed (digest.take 21) a hseed hsig hseed
      rw [hs] at ed
      cases Result.ok_injective ed
      obtain ⟨root, runs, er⟩ := layers_ok seed sig sg (Wire.bytes node) key.pkRoot
        tree leaf hseed hsig hs
      rw [en, ← ef, ← eh, eseed] at er
      exact ⟨nodes, node, root, hn, hcomp, runs, er.symm⟩

/-! Each specification schedule has at most one result. This rules out
acceptance and rejection both having a lane witness on the same input. -/

private theorem same_ok {α : Type} {r : Result α} {x y : α} (h : r = ok x) (g : r = ok y) : x = y :=
  Result.ok_injective (h.symm.trans g)

private theorem same_list {α β : Type} {r : α → β → Prop}
    (unique : ∀ i x y, r i x → r i y → x = y)
    {is : List α} {xs ys : List β} (h : List.Forall₂ r is xs) (g : List.Forall₂ r is ys) :
    xs = ys := by
  induction h generalizing ys with
  | nil => cases g; rfl
  | cons h _ ih =>
    cases g with
    | cons g gs => exact congrArg₂ List.cons (unique _ _ _ h g) (ih gs)

private theorem same_compression {seed a nodes dst x y}
    (h : compresses seed a nodes dst x) (g : compresses seed a nodes dst y) : x = y := by
  obtain ⟨_, _, _, hs, ha, hw, ho⟩ := h
  obtain ⟨_, _, _, gs, ga, gw, go⟩ := g
  cases same_ok hs gs
  cases same_ok ha ga
  cases same_list (r := fun b w => load b zeroNode = ok w) (fun _ _ _ => same_ok) hw gw
  exact same_ok ho go

private theorem same_path {seed a auth idx js v ti x y}
    (h : path seed a auth idx js v ti x) (g : path seed a auth idx js v ti y) : x = y := by
  induction js generalizing v ti with
  | nil => exact Eq.trans (show x = v from h) (Eq.symm g)
  | cons j js ih =>
    obtain ⟨_, _, _, hs, ht, hu, hp⟩ := h
    obtain ⟨_, _, _, gs, gt, gu, gp⟩ := g
    cases Option.some.inj (hs.symm.trans gs)
    cases same_ok ht gt
    cases same_ok hu gu
    exact ih hp gp

private theorem same_layers {seed s js msg tree leaf x y}
    (h : layers seed s js msg tree leaf x) (g : layers seed s js msg tree leaf y) : x = y := by
  induction js generalizing msg tree leaf with
  | nil => exact Eq.trans (show x = msg from h) (Eq.symm g)
  | cons j js ih =>
    obtain ⟨_, _, _, _, hr, hn, hc, hp, hl⟩ := h
    obtain ⟨_, _, _, _, gr, gn, gc, gp, gl⟩ := g
    cases Option.some.inj (hr.symm.trans gr)
    have eq := same_list (r := wotsLane _ _ _ _) (fun i u v hu hv => by
      obtain ⟨_, _, _, _, hu, ku, nu, tu, eu⟩ := hu
      obtain ⟨_, _, _, _, hv, kv, nv, tv, ev⟩ := hv
      cases Option.some.inj (hu.symm.trans hv)
      cases UScalar.eq_of_val_eq (ku.trans kv.symm)
      cases same_ok nu nv
      cases same_ok tu tv
      exact same_ok eu ev) hn gn
    cases eq
    cases same_compression hc gc
    cases same_path hp gp
    exact ih hl gl

private theorem same_answer {k s msg ctx x y}
    (h : verifyLanes k s msg ctx x) (g : verifyLanes k s msg ctx y) : x = y := by
  unfold verifyLanes at h g
  split at h <;> rename_i hc
  · rw [ite_eq_left hc] at g; exact h.trans g.symm
  rw [ite_eq_right hc] at g
  cases k <;> cases s <;> try exact Eq.trans (show x = false from h) (Eq.symm g)
  obtain ⟨_, _, _, hn, hc, hl, he⟩ := h
  obtain ⟨_, _, _, gn, gc, gl, ge⟩ := g
  have eq := same_list (r := forsLane _ _ _ _) (fun i u v hu hv => by
    obtain ⟨_, _, _, _, _, hu, ku, nu, tu, eu, pu⟩ := hu
    obtain ⟨_, _, _, _, _, hv, kv, nv, tv, ev, pv⟩ := hv
    cases Option.some.inj (hu.symm.trans hv)
    cases UScalar.eq_of_val_eq (ku.trans kv.symm)
    cases same_ok nu nv
    cases same_ok tu tv
    cases same_ok eu ev
    exact same_path pu pv) hn gn
  cases eq
  cases same_compression hc gc
  cases same_layers hl gl
  exact he.trans ge.symm

/-- For arbitrary wire inputs, the release decoders return normally and
the unique result of the lane equations is Algorithm 24. This does not
identify the specification schedule with the Rust verifier. -/
theorem verify_wire_lanes_refines_fips205 (pk sig : Slice U8) (msg ctx : Bytes) :
    ∃ k s,
      slh_dsa.verifying_key.VerifyingKey.Insts.CoreConvertTryFromSharedSliceU8.try_from pk = ok k ∧
      slh_dsa.signature_encoding.Signature.Insts.CoreConvertTryFromSharedSliceU8.try_from sig = ok s ∧
      ∀ answer, verifyLanes k s msg ctx answer ↔
        answer = Spec.Fips205.verify shake_128s (Wire.bytes pk) msg ctx (Wire.bytes sig) := by
  obtain ⟨k, s, answer, hk, hs, h, e⟩ := verify_exists pk sig msg ctx
  refine ⟨k, s, hk, hs, fun b => ⟨fun g => (same_answer g h).trans e, fun hb => ?_⟩⟩
  rw [hb, ← e]; exact h

end SlhDsaGateA.Lanes
