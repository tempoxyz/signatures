import SlhDsaExtracted.ChainsSpec
import HashSig.SLHDSA.Fors

/-!
# SLH-DSA-SHAKE-128s FORS and WOTS+ Verification Refinement Proofs

Proves panic freedom and exact VCVio refinement for the extracted
`fors_pk_from_sig.default` and `wots_pk_from_sig.default` functions against
`SLHDSA.forsPkFromSig` and `SLHDSA.wotsPkFromSig` at
`approvedPrimitives .SLHDSA_SHAKE_128s`.
-/

namespace SlhDsaExtracted.ForsWotsSpec

open Aeneas Aeneas.Std Result ControlFlow
open slh_dsa_extract_harness
open SLHDSA SLHDSA.Concrete
open SlhDsaExtracted.ShakeSpec
open SlhDsaExtracted.DecodeSpec
open SlhDsaExtracted.HashSuiteSpec
open SlhDsaExtracted.UtilSpec
open SlhDsaExtracted.ChainsSpec

set_option maxHeartbeats 1600000

/-- Map an extracted `WotsSig` to VCVio's `WotsSig`. -/
def toVcvioWots (w : slh_dsa.wots.WotsSig) :
    SLHDSA.WotsSig FipsParameterSet.SLHDSA_SHAKE_128s.params
      (approvedPrimitives .SLHDSA_SHAKE_128s).core :=
  Vector.ofFn fun i : Fin 35 => arrayToBytes (w.val[i.val]'(by rw [w.property]; exact i.isLt))

private abbrev p128s : Params := FipsParameterSet.SLHDSA_SHAKE_128s.params
private abbrev prims128s : SLHDSA.Primitives p128s := approvedPrimitives .SLHDSA_SHAKE_128s

/-! ### Generic helpers -/

private theorem loop_step_cont {α β : Type _} {body : α → Result (ControlFlow α β)}
    {a a' : α} {r : Result β}
    (hstep : body a = ok (cont a')) (hrest : loop body a' = r) :
    loop body a = r := by
  rw [loop.eq_1, hstep, bind_ok]; dsimp only; exact hrest

private theorem loop_step_done {α β : Type _} {body : α → Result (ControlFlow α β)}
    {a : α} {b : β}
    (hstep : body a = ok (done b)) :
    loop body a = ok b := by
  rw [loop.eq_1, hstep, bind_ok]

private theorem bind_ok_pair {α β γ : Type _} (x : α) (y : β) (f : α → β → Result γ) :
    (do let (a, b) ← (ok (x, y) : Result (α × β)); f a b) = f x y := by
  rw [bind_ok]; rfl

private theorem bind_ok_triple {α β γ δ : Type _}
    {x : Result (α × β × γ)} {a : α} {b : β} {c : γ}
    (hx : x = ok (a, b, c))
    {f : α × β × γ → Result δ} {d : δ}
    (hf : f (a, b, c) = ok d) :
    (x >>= f) = ok d := by
  subst hx; simp only [bind_tc_ok]; exact hf

private theorem of_wp {α : Type _} {e : Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec e P) : ∃ x, e = ok x ∧ P x := by
  cases e with
  | ret x => exact ⟨x, rfl, (Aeneas.Std.WP.spec_ok x).mp h⟩
  | vis ev k => exact False.elim ((Aeneas.Std.WP.spec_vis ev k).mp h)
  | div => exact False.elim (Aeneas.Std.WP.spec_div.mp h)

private theorem cloneListLen_eq_of_id {T : Type _} [Aeneas.Std.Mono.MonoClone T]
    (hcl : ∀ x : T, Aeneas.Std.Mono.MonoClone.clone x = ok x) :
    ∀ (l : List T), Aeneas.Std.Mono.cloneListLen Aeneas.Std.Mono.MonoClone.clone l = ok ⟨l, rfl⟩
  | [] => rfl
  | x :: xs => by
    unfold Aeneas.Std.Mono.cloneListLen
    rw [hcl x, bind_ok, cloneListLen_eq_of_id hcl xs, bind_ok]

private theorem ha_clone_u8_array (a : Array Std.U8 16#usize) :
    Aeneas.Std.Mono.ha_clone a = ok a := by
  unfold Aeneas.Std.Mono.ha_clone Aeneas.Std.Mono.MonoClone.clone
  dsimp only [Aeneas.Std.Mono.instMonoCloneArray]
  rw [cloneListLen_eq_of_id (fun _ : Std.U8 => rfl) a.val, bind_ok]
  congr 1
  exact (Array.eq_iff _ _).mpr (by simp)

private theorem ha_clone_wots_sig (a : Array (Array Std.U8 16#usize) 35#usize) :
    Aeneas.Std.Mono.ha_clone a = ok a := by
  unfold Aeneas.Std.Mono.ha_clone Aeneas.Std.Mono.MonoClone.clone
  dsimp only [Aeneas.Std.Mono.instMonoCloneArray]
  rw [cloneListLen_eq_of_id ha_clone_u8_array a.val, bind_ok]
  congr 1
  exact (Array.eq_iff _ _).mpr (by simp)

private theorem ha_index_usize_eq {T : Type _} {N : Usize}
    (a : Array T N) (i : Usize) (hi : i.val < N.val) :
    Aeneas.Std.Mono.ha_index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  unfold Aeneas.Std.Mono.ha_index_usize Array.index_usize
  simp [List.getElem?_eq_getElem (by rw [a.property]; exact hi : i.val < a.val.length)]

private theorem array_val_from {T : Type _} {N : Usize}
    (xs : List T) (h : xs.length = N.val) :
    (Array.from xs h).val = xs := Array.from_val xs h

private theorem array_index_mut_usize_eq {T : Type _} {N : Usize}
    (a : Array T N) (i : Usize) (hi : i.val < N.val) :
    Array.index_mut_usize a i =
      ok (a.val[i.val]'(by rw [a.property]; exact hi),
          fun x => Array.from (a.val.set i.val x) (by simp [a.property])) := by
  obtain ⟨⟨v, back⟩, hres, hv, hback⟩ :=
    of_wp (e := Array.index_mut_usize a i)
      (P := fun q => q.1 = a.val[i.val]'(by rw [a.property]; exact hi) ∧
        ∀ x, q.2 x = Array.from (a.val.set i.val x) (by simp [a.property]))
      (by
        step as ⟨v, hv1, hv2⟩
        refine ⟨hv1, fun x => (Array.eq_iff _ _).mpr ?_⟩
        simp [hv2, Array.from_val])
  rw [hres]; congr 1; exact Prod.ext hv (funext hback)

private theorem ha_index_mut_usize_eq {T : Type _} {N : Usize}
    (a : Array T N) (i : Usize) (hi : i.val < N.val) :
    Aeneas.Std.Mono.ha_index_mut_usize a i =
      ok (a.val[i.val]'(by rw [a.property]; exact hi),
          fun x => Array.from (a.val.set i.val x) (by simp [a.property])) :=
  array_index_mut_usize_eq a i hi

private theorem fors_tree_clone_eq (a : slh_dsa.address.ForsTree) :
    slh_dsa.address.ForsTree.Insts.CoreCloneClone.clone a = ok a := by
  unfold slh_dsa.address.ForsTree.Insts.CoreCloneClone.clone
    zerocopy.byteorder.U32.Insts.CoreCloneClone.clone
    zerocopy.byteorder.U64.Insts.CoreCloneClone.clone
  simp [bind_ok]

private theorem range_next_usize_some {s e : Usize} (h : s.val < e.val) :
    ∃ s1 : Usize, s1.val = s.val + 1 ∧
      Aeneas.Std.Mono.range_next_usize { start := s, «end» := e } =
        ok (some s, { start := s1, «end» := e }) := by
  have he : e.val < 2 ^ System.Platform.numBits := e.hBounds
  obtain ⟨s1, hs1_eq, hs1_val⟩ :=
    of_wp (e := s + 1#usize) (P := fun u => u.val = s.val + 1) (by step; omega)
  refine ⟨s1, hs1_val, ?_⟩
  unfold Aeneas.Std.Mono.range_next_usize
  have hlt : s < e := h
  simp [hlt, hs1_eq, bind_ok]

private theorem range_next_usize_none {s e : Usize} (h : ¬ s.val < e.val) :
    Aeneas.Std.Mono.range_next_usize { start := s, «end» := e } =
      ok (none, { start := s, «end» := e }) := by
  unfold Aeneas.Std.Mono.range_next_usize
  have hlt : ¬ (s < e) := h
  simp [hlt]

private theorem range_next_u32_some {s e : U32} (h : s.val < e.val) :
    ∃ s1 : U32, s1.val = s.val + 1 ∧
      Aeneas.Std.Mono.range_next_u32 { start := s, «end» := e } =
        ok (some s, { start := s1, «end» := e }) := by
  have he : e.val < 2 ^ 32 := e.hBounds
  obtain ⟨s1, hs1_eq, hs1_val⟩ :=
    of_wp (e := s + 1#u32) (P := fun u => u.val = s.val + 1) (by step; omega)
  refine ⟨s1, hs1_val, ?_⟩
  unfold Aeneas.Std.Mono.range_next_u32
  have hlt : s < e := h
  simp [hlt, hs1_eq, bind_ok]

private theorem range_next_u32_none {s e : U32} (h : ¬ s.val < e.val) :
    Aeneas.Std.Mono.range_next_u32 { start := s, «end» := e } =
      ok (none, { start := s, «end» := e }) := by
  unfold Aeneas.Std.Mono.range_next_u32
  have hlt : ¬ (s < e) := h
  simp [hlt]

private theorem big_endian_set_val (u : zerocopy.byteorder.U32) (v : U32) :
    ∃ r : zerocopy.byteorder.U32, zerocopy.byteorder.U32BigEndian.set u v = ok r ∧ r.val.val = v.val := by
  obtain ⟨r, hr, hrv⟩ := of_wp (e := zerocopy.byteorder.U32BigEndian.set u v)
    (P := fun r => r.val.val = v.val) (by unfold zerocopy.byteorder.U32BigEndian.set; step*)
  exact ⟨r, hr, hrv⟩

private theorem fors_index_spec (i : Usize) (hi : i.val < 2 ^ 32) :
    slh_dsa.fors.index i = ok ⟨BitVec.ofNat 32 i.val⟩ := by
  unfold slh_dsa.fors.index Usize.Insts.CoreConvertTryIntoU32.try_into
    Aeneas.Std.Mono.result_expect
  have hle : i.val ≤ UScalar.max .U32 := by scalar_tac
  simp only [hle, ↓reduceIte, bind_ok]

private theorem u32_mk_val (n : Nat) (h : n < 2 ^ 32) :
    (⟨BitVec.ofNat 32 n⟩ : U32).val = n := by
  simp [UScalar.val, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 4294967296)]

/-! ### PerfectMerkleTree.climb step lemma -/

theorem climb_nil {Y : Type _} (nodeHash : ℕ → ℕ → Y → Y → Y) (idx : ℕ) (node : Y) :
    PerfectMerkleTree.climb nodeHash idx node [] = node := rfl

private theorem getPutativeRoot_congr_idx {Y : Type _} {s : BinaryTree.Skeleton}
    (h : BinaryTree.SkeletonInternalIndex s → Y → Y → Y)
    {i₁ i₂ : BinaryTree.SkeletonLeafIndex s} (hi : i₁ = i₂) (leaf : Y)
    (p₁ : List.Vector Y i₁.depth) (p₂ : List.Vector Y i₂.depth)
    (hp : p₁.toList = p₂.toList) :
    AddressedMerkleTree.getPutativeRootAddressedWithHash h i₁ leaf p₁ =
    AddressedMerkleTree.getPutativeRootAddressedWithHash h i₂ leaf p₂ := by
  subst hi; congr 1; exact Subtype.ext hp

theorem climb_snoc {Y : Type _} (nodeHash : ℕ → ℕ → Y → Y → Y)
    (idx : ℕ) (node : Y) (auth : List Y) (sib : Y) :
    PerfectMerkleTree.climb nodeHash idx node (auth ++ [sib]) =
      if (idx / 2 ^ auth.length) % 2 = 0 then
        nodeHash (auth.length + 1) (idx / 2 ^ (auth.length + 1))
          (PerfectMerkleTree.climb nodeHash idx node auth) sib
      else
        nodeHash (auth.length + 1) (idx / 2 ^ (auth.length + 1))
          sib (PerfectMerkleTree.climb nodeHash idx node auth) := by
  set z := auth.length with hz
  rw [PerfectMerkleTree.climb_eq nodeHash idx node (auth ++ [sib]) (z := z + 1) (by simp [hz])]
  rw [PerfectMerkleTree.climb_eq nodeHash idx node auth (z := z) hz]
  have hdiv : idx / 2 ^ (z + 1) = idx / 2 ^ z / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have hdm := Nat.div_add_mod (idx / 2 ^ z) 2
  by_cases h : (idx / 2 ^ z) % 2 = 0
  · simp only [h, ↓reduceIte]
    have heven : 2 * (idx / 2 ^ (z + 1)) = idx / 2 ^ z := by omega
    have hidx : BinaryTree.SkeletonLeafIndex.ofNat (z + 1) idx =
        .ofLeft (BinaryTree.SkeletonLeafIndex.ofNat z idx) := by
      simp [BinaryTree.SkeletonLeafIndex.ofNat, h]
    have hlen : (sib :: auth.reverse).length =
        (BinaryTree.SkeletonLeafIndex.ofLeft (right := BinaryTree.Skeleton.perfect z)
          (BinaryTree.SkeletonLeafIndex.ofNat z idx)).depth := by
      rw [← hidx]; simp [hz]
    have hcongr := getPutativeRoot_congr_idx
      (PerfectMerkleTree.nodeHashAt nodeHash (z + 1) (idx / 2 ^ (z + 1))) hidx node
      ⟨(auth ++ [sib]).reverse, by simp [hz]⟩ ⟨sib :: auth.reverse, hlen⟩ (by simp)
    rw [hcongr]
    simp only [AddressedMerkleTree.getPutativeRootAddressedWithHash,
      List.Vector.head, List.Vector.tail]
    have htop : PerfectMerkleTree.nodeHashAt nodeHash (z + 1) (idx / 2 ^ (z + 1))
        .ofInternal = nodeHash (z + 1) (idx / 2 ^ (z + 1)) := rfl
    have hsub : (fun a => PerfectMerkleTree.nodeHashAt nodeHash (z + 1) (idx / 2 ^ (z + 1))
        (.ofLeft a)) = PerfectMerkleTree.nodeHashAt nodeHash z (idx / 2 ^ z) := by
      funext a
      simp only [PerfectMerkleTree.nodeHashAt, BinaryTree.SkeletonInternalIndex.natAddr, heven]
    rw [htop, hsub]
  · simp only [h, ↓reduceIte]
    have hodd : 2 * (idx / 2 ^ (z + 1)) + 1 = idx / 2 ^ z := by omega
    have hidx : BinaryTree.SkeletonLeafIndex.ofNat (z + 1) idx =
        .ofRight (BinaryTree.SkeletonLeafIndex.ofNat z idx) := by
      simp [BinaryTree.SkeletonLeafIndex.ofNat, h]
    have hlen : (sib :: auth.reverse).length =
        (BinaryTree.SkeletonLeafIndex.ofRight (left := BinaryTree.Skeleton.perfect z)
          (BinaryTree.SkeletonLeafIndex.ofNat z idx)).depth := by
      rw [← hidx]; simp [hz]
    have hcongr := getPutativeRoot_congr_idx
      (PerfectMerkleTree.nodeHashAt nodeHash (z + 1) (idx / 2 ^ (z + 1))) hidx node
      ⟨(auth ++ [sib]).reverse, by simp [hz]⟩ ⟨sib :: auth.reverse, hlen⟩ (by simp)
    rw [hcongr]
    simp only [AddressedMerkleTree.getPutativeRootAddressedWithHash,
      List.Vector.head, List.Vector.tail]
    have htop : PerfectMerkleTree.nodeHashAt nodeHash (z + 1) (idx / 2 ^ (z + 1))
        .ofInternal = nodeHash (z + 1) (idx / 2 ^ (z + 1)) := rfl
    have hsub : (fun a => PerfectMerkleTree.nodeHashAt nodeHash (z + 1) (idx / 2 ^ (z + 1))
        (.ofRight a)) = PerfectMerkleTree.nodeHashAt nodeHash z (idx / 2 ^ z) := by
      funext a
      simp only [PerfectMerkleTree.nodeHashAt, BinaryTree.SkeletonInternalIndex.natAddr, hodd]
    rw [htop, hsub]

/-! ### Part 1: FORS `fors_pk_from_sig.default` -/

private theorem fors_loop0_spec
    (sig : slh_dsa.fors.ForsSignature) :
    ∀ (k : Nat) (s : Usize) (roots : Array (Array Std.U8 16#usize) 14#usize),
      s.val + k = 14 →
      (∀ i (_hi : i < s.val) (hi14 : i < 14),
        roots.val[i]'(by rw [roots.property]; simp; exact hi14) =
          (sig.val[i]'(by rw [sig.property]; simp; exact hi14)).sk) →
      ∃ roots' : Array (Array Std.U8 16#usize) 14#usize,
        slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop0
          { start := s, «end» := 14#usize } sig roots = ok (sig, roots') ∧
        ∀ i (hi : i < 14),
          roots'.val[i]'(by rw [roots'.property]; simp; exact hi) =
            (sig.val[i]'(by rw [sig.property]; simp; exact hi)).sk := by
  intro k
  induction k with
  | zero =>
    intro s roots hs hinv
    refine ⟨roots, ?_, fun i hi => hinv i (by omega) hi⟩
    unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop0
    apply loop_step_done
    unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop0.body
    dsimp only
    rw [range_next_usize_none (by simp; omega), bind_ok_pair]
  | succ k ih =>
    intro s roots hs hinv
    have hs_lt : s.val < 14 := by omega
    obtain ⟨s1, hs1_val, hnext⟩ := range_next_usize_some (s := s) (e := 14#usize) (by simp; omega)
    set roots1 : Array (Array Std.U8 16#usize) 14#usize :=
      Array.from (roots.val.set s.val (sig.val[s.val]'(by rw [sig.property]; simp; exact hs_lt)).sk)
        (by simp [roots.property])
    have hinv' : ∀ i (hi : i < s1.val) (hi14 : i < 14),
        roots1.val[i]'(by rw [roots1.property]; simp; exact hi14) =
          (sig.val[i]'(by rw [sig.property]; simp; exact hi14)).sk := by
      intro i hi hi14
      simp only [roots1, array_val_from]
      by_cases heq : i = s.val
      · subst heq; rw [List.getElem_set_self (by simp [roots.property]; exact hs_lt)]
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hinv i (by omega) hi14
    obtain ⟨roots', hrun, hpost⟩ := ih s1 roots1 (by omega) hinv'
    refine ⟨roots', ?_, hpost⟩
    unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop0
    apply loop_step_cont (a' := ({ start := s1, «end» := 14#usize }, sig, roots1))
    · unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop0.body
      dsimp only; rw [hnext, bind_ok_pair]; dsimp only
      rw [ha_index_usize_eq sig s (by simp; omega), bind_ok]
      rw [ha_clone_u8_array, bind_ok]
      rw [ha_index_mut_usize_eq roots s (by simp; omega), bind_ok_pair]
    · exact hrun


/-! #### Loop 1: individual F calls per tree (default_loop1) -/

private theorem fors_loop1_spec
    (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht)
    (sig : slh_dsa.fors.ForsSignature)
    (adrs : slh_dsa.address.ForsTree) (vAdrs : Adrs)
    (hlayer : adrs.layer_adrs.val.val = vAdrs.layer)
    (htree_hi : adrs.tree_adrs_high.val = 0#u32)
    (htree_lo : adrs.tree_adrs_low.val.val = vAdrs.tree)
    (htype : adrs.type_const.val.val = 3)
    (hvtype : vAdrs.type = 3)
    (hkp : adrs.key_pair_adrs.val.val = vAdrs.word1)
    (hth0 : adrs.tree_height.val = 0#u32)
    (indices : Array Std.U16 14#usize) :
    ∀ (k : Nat) (s : Usize) (u6 : zerocopy.byteorder.U32)
      (roots : Array (Array Std.U8 16#usize) 14#usize),
      s.val + k = 14 →
      (∀ t, t < s.val → (ht14 : t < 14) →
        let idx := t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val
        arrayToBytes (roots.val[t]'(by rw [roots.property]; simp; exact ht14)) =
          shakeF (arrayToBytes pk_seed) (forsNodeAdrs vAdrs 0 idx)
            (arrayToBytes (sig.val[t]'(by rw [sig.property]; simp; exact ht14)).sk)) →
      (∀ t (ht14 : t < 14), s.val ≤ t →
        roots.val[t]'(by rw [roots.property]; simp; exact ht14) =
          (sig.val[t]'(by rw [sig.property]; simp; exact ht14)).sk) →
      ∃ u' : zerocopy.byteorder.U32,
      ∃ roots' : Array (Array Std.U8 16#usize) 14#usize,
        slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1
          { start := s, «end» := 14#usize } ht
          adrs.layer_adrs adrs.tree_adrs_high adrs.tree_adrs_low
          adrs.type_const adrs.key_pair_adrs adrs.tree_height u6
          indices roots = ok (u', roots') ∧
        ∀ t (ht14 : t < 14),
          let idx := t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val
          arrayToBytes (roots'.val[t]'(by rw [roots'.property]; simp; exact ht14)) =
            shakeF (arrayToBytes pk_seed) (forsNodeAdrs vAdrs 0 idx)
              (arrayToBytes (sig.val[t]'(by rw [sig.property]; simp; exact ht14)).sk) := by
  intro k
  induction k with
  | zero =>
    intro s u6 roots hs hdone _htodo
    refine ⟨u6, roots, ?_, fun t ht14 => hdone t (by omega) ht14⟩
    unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1
    apply loop_step_done
    unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1.body
    dsimp only
    rw [range_next_usize_none (by simp; omega), bind_ok_pair]
  | succ k ih =>
    intro s u6 roots hs hdone htodo
    have hs_lt : s.val < 14 := by omega
    obtain ⟨s1, hs1_val, hnext⟩ := range_next_usize_some (s := s) (e := 14#usize) (by simp; omega)
    -- fors.index → i = s as U32
    have hfidx := fors_index_spec s (by omega)
    -- i <<< 12 → shift
    have hshl_const : typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.U32 = 12#u32 := by
      unfold typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.U32; rfl
    -- Shift left: s * 4096
    have hi1_bv_eq : (BitVec.ofNat 32 s.val <<< (12 : Nat) : BitVec 32).toNat =
        s.val * 4096 := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    set i1 : U32 := ⟨BitVec.ofNat 32 s.val <<< (12 : Nat)⟩
    have hi1_eq : (⟨BitVec.ofNat 32 s.val⟩ : U32) <<< 12#u32 = ok i1 := by
      simp only [i1, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft,
        UScalar.val, UScalarTy.numBits, BitVec.toNat_ofNat, - UScalar.bv_toNat]
      split
      · rfl
      · rename_i h; exact absurd (by decide : (12#UScalarTy.U32.numBits).toNat < 32) h
    have hi1_val : i1.val = s.val * 4096 := by
      simp only [i1, UScalar.val]; exact hi1_bv_eq
    -- ha_index_usize indices s
    set i2 := indices.val[s.val]'(by rw [indices.property]; simp; omega) with i2_def
    have hidx_i : Aeneas.Std.Mono.ha_index_usize indices s =
        ok i2 := ha_index_usize_eq indices s (by simp; omega)
    -- FromU32U16.from i2
    have hcast : (core.convert.num.FromU32U16.from i2).val = i2.val := by
      unfold core.convert.num.FromU32U16.from
      rw [← UScalar.bv_toNat, ← UScalar.bv_toNat]
      simp [BitVec.toNat_setWidth]; scalar_tac
    -- leaf = i1 + i3
    set idx : Nat := s.val * 4096 + i2.val with idx_def
    obtain ⟨leaf, hleaf_eq, hleaf_val⟩ :=
      of_wp (e := i1 + core.convert.num.FromU32U16.from i2)
        (P := fun u : U32 => u.val = idx) (by step; omega)
    -- BigEndian.set u6 leaf
    obtain ⟨u7, hu7_eq, hu7_val⟩ := big_endian_set_val u6 leaf
    -- ha_index_usize roots s → roots[s]
    set root_s := roots.val[s.val]'(by rw [roots.property]; simp; exact hs_lt)
    have hidx_r : Aeneas.Std.Mono.ha_index_usize roots s = ok root_s :=
      ha_index_usize_eq roots s (by simp; exact hs_lt)
    -- clone
    have hclone := ha_clone_u8_array root_s
    -- roots[s] = sig[s].sk
    have hroot_sk := htodo s.val hs_lt (Nat.le_refl _)
    -- F call
    have hth0_val : adrs.tree_height.val.val = 0 := by
      have := hth0; rw [this]; rfl
    have hu7_val' : u7.val.val = idx := by rw [hu7_val]; exact hleaf_val
    set fors_adrs : slh_dsa.address.ForsTree :=
      { layer_adrs := adrs.layer_adrs, tree_adrs_high := adrs.tree_adrs_high,
        tree_adrs_low := adrs.tree_adrs_low, type_const := adrs.type_const,
        key_pair_adrs := adrs.key_pair_adrs, tree_height := adrs.tree_height,
        tree_index := u7 }
    have hadrs_ok := adrs_fors_tree_refines_vcvio fors_adrs (forsNodeAdrs vAdrs 0 idx)
      (by simp only [fors_adrs, forsNodeAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
           Adrs.setTreeHeight, Adrs.setTreeIndex]; exact hlayer)
      (by simp only [fors_adrs]; exact htree_hi)
      (by simp only [fors_adrs, forsNodeAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
           Adrs.setTreeHeight, Adrs.setTreeIndex]; exact htree_lo)
      (by simp only [fors_adrs, forsNodeAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
           Adrs.setTreeHeight, Adrs.setTreeIndex, Adrs.getKeyPairAddress,
           AddrType.toCode]; rw [htype])
      (by simp only [fors_adrs, forsNodeAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
           Adrs.setTreeHeight, Adrs.setTreeIndex, Adrs.getKeyPairAddress]; exact hkp)
      (by simp only [fors_adrs, forsNodeAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
           Adrs.setTreeHeight, Adrs.setTreeIndex]; exact hth0_val)
      (by simp only [fors_adrs, forsNodeAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
           Adrs.setTreeHeight, Adrs.setTreeIndex]; exact hu7_val')
    obtain ⟨a1, ha1_run, ha1_spec⟩ := f_refines_vcvio pk_seed ht hinv fors_adrs root_s
      (forsNodeAdrs vAdrs 0 idx) hadrs_ok
    -- ha_index_mut_usize
    have hmut := ha_index_mut_usize_eq roots s (by simp; exact hs_lt)
    set roots1 : Array (Array Std.U8 16#usize) 14#usize :=
      Array.from (roots.val.set s.val a1) (by simp [roots.property])
    -- IH preconditions
    have hdone' : ∀ t, t < s1.val → (ht14 : t < 14) →
        let idx' := t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val
        arrayToBytes (roots1.val[t]'(by rw [roots1.property]; simp; exact ht14)) =
          shakeF (arrayToBytes pk_seed) (forsNodeAdrs vAdrs 0 idx')
            (arrayToBytes (sig.val[t]'(by rw [sig.property]; simp; exact ht14)).sk) := by
      intro t ht_lt ht14
      by_cases heq : t = s.val
      · subst heq
        -- Show roots1.val[s.val] = a1 via getElem?
        have hq : roots1.val[s.val]? = some a1 := by
          simp only [roots1, array_val_from]
          exact List.getElem?_set_self (by rw [roots.property]; simp; exact hs_lt)
        have h1 := List.getElem?_eq_getElem (show s.val < roots1.val.length by
          rw [show roots1.val.length = 14 from by rw [roots1.property]; simp]; exact hs_lt)
        rw [h1] at hq; have heq_a1 := Option.some.inj hq; rw [heq_a1]
        rw [← hroot_sk]; exact ha1_spec
      · -- Show roots1.val[t] = roots.val[t] via getElem?
        have hne : s.val ≠ t := Ne.symm heq
        have hq : roots1.val[t]? = roots.val[t]? := by
          simp only [roots1, array_val_from]
          exact List.getElem?_set_ne hne
        have h1 := List.getElem?_eq_getElem (show t < roots1.val.length by
          rw [show roots1.val.length = 14 from by rw [roots1.property]; simp]; exact ht14)
        have h2 := List.getElem?_eq_getElem (show t < roots.val.length by
          rw [show roots.val.length = 14 from by rw [roots.property]; simp]; exact ht14)
        rw [h1, h2] at hq; have := Option.some.inj hq; rw [this]
        exact hdone t (by rw [hs1_val] at ht_lt; omega) ht14
    have htodo' : ∀ t (ht14 : t < 14), s1.val ≤ t →
        roots1.val[t]'(by rw [roots1.property]; simp; exact ht14) =
          (sig.val[t]'(by rw [sig.property]; simp; exact ht14)).sk := by
      intro t ht14 hge
      have hne : s.val ≠ t := by rw [hs1_val] at hge; omega
      have hq : roots1.val[t]? = roots.val[t]? := by
        simp only [roots1, array_val_from]
        exact List.getElem?_set_ne hne
      have h1 := List.getElem?_eq_getElem (show t < roots1.val.length by
        rw [show roots1.val.length = 14 from by rw [roots1.property]; simp]; exact ht14)
      have h2 := List.getElem?_eq_getElem (show t < roots.val.length by
        rw [show roots.val.length = 14 from by rw [roots.property]; simp]; exact ht14)
      rw [h1, h2] at hq
      have := Option.some.inj hq
      rw [this]
      exact htodo t ht14 (by rw [hs1_val] at hge; omega)
    obtain ⟨u', roots', hrun, hpost⟩ := ih s1 u7 roots1 (by rw [hs1_val]; omega) hdone' htodo'
    refine ⟨u', roots', ?_, hpost⟩
    -- Execution trace
    unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1
    apply loop_step_cont
      (a' := ({ start := s1, «end» := 14#usize }, u7, roots1))
    · unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1.body
      dsimp only; rw [hnext, bind_ok_pair]; dsimp only
      rw [hfidx, bind_ok, hshl_const, hi1_eq, bind_ok]
      rw [hidx_i, bind_ok]
      -- lift (FromU32U16.from i2) = ok (FromU32U16.from i2)
      unfold lift; rw [bind_ok]
      rw [hleaf_eq, bind_ok]
      rw [hu7_eq, bind_ok]
      rw [hidx_r, bind_ok, hclone, bind_ok]
      rw [ha1_run, bind_ok]
      rw [hmut, bind_ok_pair]
    · unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop1 at hrun
      exact hrun

private theorem fors_parity_eq (s j i2_val : Nat) (hj : j < 12) :
    (s * 4096 + i2_val) / 2 ^ j % 2 = i2_val / 2 ^ j % 2 := by
  interval_cases j <;> omega

private theorem forsNodeHash_eq_shakeH (vAdrs : Adrs)
    (z t : ℕ) (l r : prims128s.Y) (pk : prims128s.PkSeed) :
    forsNodeHash prims128s pk vAdrs z t l r = shakeH pk (forsNodeAdrs vAdrs z t) l r := by
  unfold forsNodeHash forsNodeHashM forsNodeHashWith
  simp only [PublicHash.simulateQ_h]
  unfold Primitives.H prims128s approvedPrimitives shakePrimitives shakeThash shakeH
  simp only [FipsParameterSet.hashFamily, FipsParameterSet.params, concatBytes, List.foldl,
    shakeAddressKey, shakeAddress, bytesToByteArray, Adrs.toVector,
    ByteArray.empty_append, ByteArray.append_assoc]

/-! #### Loop 2.0: inner H-call loop per tree (default_loop2_loop0) -/

set_option maxHeartbeats 3200000 in
private theorem fors_loop2_loop0_spec
    (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht)
    (adrs : slh_dsa.address.ForsTree) (vAdrs : Adrs)
    (hlayer : adrs.layer_adrs.val.val = vAdrs.layer)
    (htree_hi : adrs.tree_adrs_high.val = 0#u32)
    (htree_lo : adrs.tree_adrs_low.val.val = vAdrs.tree)
    (htype : adrs.type_const.val.val = 3)
    (hvtype : vAdrs.type = 3)
    (hkp : adrs.key_pair_adrs.val.val = vAdrs.word1)
    (indices : Array Std.U16 14#usize)
    (sig : slh_dsa.fors.ForsSignature)
    (j : Std.U32) (hj : j.val < 12)
    (roots0 : Array (Array Std.U8 16#usize) 14#usize)
    (tree_height_field : zerocopy.byteorder.U32)
    (hth : tree_height_field.val.val = j.val + 1)
    (hindices_bound : ∀ t (ht14 : t < 14),
      (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val < 4096) :
    ∀ (k : Nat) (s : Usize)
      (roots : Array (Array Std.U8 16#usize) 14#usize)
      (tree_index_field : zerocopy.byteorder.U32),
      s.val + k = 14 →
      -- done: trees < s already processed
      (∀ t, t < s.val → (ht14 : t < 14) →
        let idx := t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val
        let prev := arrayToBytes (roots0.val[t]'(by rw [roots0.property]; simp; exact ht14))
        let auth_sib := arrayToBytes
          ((sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.val[j.val]'(by
            rw [(sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.property]; simp; exact hj))
        arrayToBytes (roots.val[t]'(by rw [roots.property]; simp; exact ht14)) =
          if (idx / 2 ^ j.val) % 2 = 0 then
            forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs (j.val + 1)
              (idx / 2 ^ (j.val + 1)) prev auth_sib
          else
            forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs (j.val + 1)
              (idx / 2 ^ (j.val + 1)) auth_sib prev) →
      -- todo: trees ≥ s unmodified
      (∀ t (ht14 : t < 14), s.val ≤ t →
        roots.val[t]'(by rw [roots.property]; simp; exact ht14) =
          roots0.val[t]'(by rw [roots0.property]; simp; exact ht14)) →
      ∃ u' : zerocopy.byteorder.U32,
      ∃ roots' : Array (Array Std.U8 16#usize) 14#usize,
        slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop2_loop0
          { start := s, «end» := 14#usize } ht sig
          adrs.layer_adrs adrs.tree_adrs_high adrs.tree_adrs_low
          adrs.type_const adrs.key_pair_adrs tree_height_field tree_index_field
          indices roots j = ok (sig, u', roots') ∧
        ∀ t (ht14 : t < 14),
          let idx := t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val
          let prev := arrayToBytes (roots0.val[t]'(by rw [roots0.property]; simp; exact ht14))
          let auth_sib := arrayToBytes
            ((sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.val[j.val]'(by
              rw [(sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.property]; simp; exact hj))
          arrayToBytes (roots'.val[t]'(by rw [roots'.property]; simp; exact ht14)) =
            if (idx / 2 ^ j.val) % 2 = 0 then
              forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs (j.val + 1)
                (idx / 2 ^ (j.val + 1)) prev auth_sib
            else
              forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs (j.val + 1)
                (idx / 2 ^ (j.val + 1)) auth_sib prev := by
  intro k
  induction k with
  | zero =>
    intro s roots tree_index_field hs hdone _htodo
    refine ⟨tree_index_field, roots, ?_, fun t ht14 => hdone t (by omega) ht14⟩
    unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop2_loop0
    apply loop_step_done
    unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop2_loop0.body
    dsimp only
    rw [range_next_usize_none (by simp; omega), bind_ok_pair]
  | succ k ih =>
    intro s roots tree_index_field hs hdone htodo
    have hs_lt : s.val < 14 := by omega
    obtain ⟨s1, hs1_val, hnext⟩ := range_next_usize_some (s := s) (e := 14#usize) (by simp; omega)
    -- 1. fors.index s → i (s as U32)
    have hfidx := fors_index_spec s (by omega)
    -- 2. i <<< 12 → shift
    have hshl_const : typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.U32 = 12#u32 := by
      unfold typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.U32; rfl
    have hi1_bv_eq : (BitVec.ofNat 32 s.val <<< (12 : Nat) : BitVec 32).toNat =
        s.val * 4096 := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
    set i1 : U32 := ⟨BitVec.ofNat 32 s.val <<< (12 : Nat)⟩
    have hi1_eq : (⟨BitVec.ofNat 32 s.val⟩ : U32) <<< 12#u32 = ok i1 := by
      simp only [i1, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft,
        UScalar.val, UScalarTy.numBits, BitVec.toNat_ofNat, - UScalar.bv_toNat]
      split
      · rfl
      · rename_i h; exact absurd (by decide : (12#UScalarTy.U32.numBits).toNat < 32) h
    have hi1_val : i1.val = s.val * 4096 := by
      simp only [i1, UScalar.val]; exact hi1_bv_eq
    -- 3. ha_index_usize indices s
    set i2 := indices.val[s.val]'(by rw [indices.property]; simp; omega) with i2_def
    have hidx_i : Aeneas.Std.Mono.ha_index_usize indices s =
        ok i2 := ha_index_usize_eq indices s (by simp; omega)
    -- 4. FromU32U16.from i2
    have hcast : (core.convert.num.FromU32U16.from i2).val = i2.val := by
      unfold core.convert.num.FromU32U16.from
      rw [← UScalar.bv_toNat, ← UScalar.bv_toNat]
      simp [BitVec.toNat_setWidth]; scalar_tac
    -- 5. leaf = i1 + i3 (idx)
    set idx : Nat := s.val * 4096 + i2.val with idx_def
    obtain ⟨leaf, hleaf_eq, hleaf_val⟩ :=
      of_wp (e := i1 + core.convert.num.FromU32U16.from i2)
        (P := fun u : U32 => u.val = idx) (by step; omega)
    -- 6. j + 1
    obtain ⟨i4, hi4_eq, hi4_val⟩ :=
      of_wp (e := j + 1#u32) (P := fun u : U32 => u.val = j.val + 1) (by step; omega)
    -- 7. leaf >>> i4 (parent index = idx / 2^(j+1))
    have hshr : ∃ i5 : U32, leaf >>> i4 = ok i5 ∧ i5.val = leaf.val / 2 ^ i4.val := by
      obtain ⟨u, hu, huv⟩ := of_wp (e := leaf >>> i4)
        (P := fun u => u.val = leaf.val / 2 ^ i4.val) (by step; omega)
      exact ⟨u, hu, huv⟩
    obtain ⟨i5, hi5_eq, hi5_val'⟩ := hshr
    have hi5_val : i5.val = idx / 2 ^ (j.val + 1) := by
      rw [hi5_val', hleaf_val, hi4_val]
    -- 8. BigEndian.set tree_index_field i5 → u7
    obtain ⟨u7, hu7_eq, hu7_val⟩ := big_endian_set_val tree_index_field i5
    -- 9. ha_index_usize sig s → fm
    set fm := sig.val[s.val]'(by rw [sig.property]; simp; exact hs_lt)
    have hfm_eq : Aeneas.Std.Mono.ha_index_usize sig s = ok fm :=
      ha_index_usize_eq sig s (by simp; exact hs_lt)
    -- 10. UScalar.cast .Usize j → i6
    have hcast_j : (UScalar.cast .Usize j).val = j.val := by
      scalar_tac
    set i6 : Usize := UScalar.cast .Usize j
    -- 11. ha_index_usize fm.auth i6 → auth
    set auth := fm.auth.val[j.val]'(by
      rw [fm.auth.property]; simp; exact hj)
    have hauth_eq : Aeneas.Std.Mono.ha_index_usize fm.auth i6 = ok auth := by
      have hi6v : i6.val = j.val := hcast_j
      have h := ha_index_usize_eq fm.auth i6 (by simp; rw [hi6v]; exact hj)
      simp only [hi6v] at h; exact h
    -- 12. ha_index_usize roots s → root
    set root_s := roots.val[s.val]'(by rw [roots.property]; simp; exact hs_lt)
    have hidx_r : Aeneas.Std.Mono.ha_index_usize roots s = ok root_s :=
      ha_index_usize_eq roots s (by simp; exact hs_lt)
    -- 13. ha_clone root → val
    have hclone := ha_clone_u8_array root_s
    -- 14. i2 >>> j → i7 (shifted index)
    obtain ⟨i7, hi7_eq, hi7_val⟩ :=
      of_wp (e := i2 >>> j) (P := fun u : U16 => u.val = i2.val / 2 ^ j.val) (by
        step; omega)
    -- 15. i7 &&& 1#u16 → i8 (parity)
    have hi8_eq : (i7 &&& 1#u16) = ⟨i7.bv &&& 1⟩ := rfl
    have hi8_val : (i7 &&& 1#u16).val = i2.val / 2 ^ j.val % 2 := by
      have : (i7 &&& 1#u16).val = i7.val &&& 1 := by cases i7; exact BitVec.toNat_and _ _
      rw [this, Nat.and_one_is_mod, hi7_val]
    -- 16. H call (parity-dependent)
    -- roots[s] is the previous value (roots0[s] after first loop1)
    have hroot_prev := htodo s.val hs_lt (Nat.le_refl _)
    -- Build fors address for height j+1
    set fors_adrs : slh_dsa.address.ForsTree :=
      { layer_adrs := adrs.layer_adrs, tree_adrs_high := adrs.tree_adrs_high,
        tree_adrs_low := adrs.tree_adrs_low, type_const := adrs.type_const,
        key_pair_adrs := adrs.key_pair_adrs, tree_height := tree_height_field,
        tree_index := u7 }
    have hu7_val' : u7.val.val = idx / 2 ^ (j.val + 1) := by rw [hu7_val]; exact hi5_val
    have hadrs_ok := adrs_fors_tree_refines_vcvio fors_adrs
      (forsNodeAdrs vAdrs (j.val + 1) (idx / 2 ^ (j.val + 1)))
      (by simp only [fors_adrs, forsNodeAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
           Adrs.setTreeHeight, Adrs.setTreeIndex]; exact hlayer)
      (by simp only [fors_adrs]; exact htree_hi)
      (by simp only [fors_adrs, forsNodeAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
           Adrs.setTreeHeight, Adrs.setTreeIndex]; exact htree_lo)
      (by simp only [fors_adrs, forsNodeAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
           Adrs.setTreeHeight, Adrs.setTreeIndex, Adrs.getKeyPairAddress,
           AddrType.toCode]; rw [htype])
      (by simp only [fors_adrs, forsNodeAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
           Adrs.setTreeHeight, Adrs.setTreeIndex, Adrs.getKeyPairAddress]; exact hkp)
      (by simp only [fors_adrs, forsNodeAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
           Adrs.setTreeHeight, Adrs.setTreeIndex]; exact hth)
      (by simp only [fors_adrs, forsNodeAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
           Adrs.setTreeHeight, Adrs.setTreeIndex]; exact hu7_val')
    -- Parity relation between i8 and idx
    have hi8_idx : (i7 &&& 1#u16).val = idx / 2 ^ j.val % 2 := by
      rw [hi8_val]; exact (fors_parity_eq s.val j.val i2.val hj).symm
    -- H call: get results for both orderings
    obtain ⟨a1e, ha1e_run, ha1e_spec⟩ := h_refines_vcvio pk_seed ht hinv fors_adrs root_s auth
      (forsNodeAdrs vAdrs (j.val + 1) (idx / 2 ^ (j.val + 1))) hadrs_ok
    obtain ⟨a1o, ha1o_run, ha1o_spec⟩ := h_refines_vcvio pk_seed ht hinv fors_adrs auth root_s
      (forsNodeAdrs vAdrs (j.val + 1) (idx / 2 ^ (j.val + 1))) hadrs_ok
    -- The if/else produces ok a1 with matching spec
    have ⟨a1, ha1_run, ha1_spec⟩ : ∃ a1 : Array Std.U8 16#usize,
        (if (i7 &&& 1#u16) = 0#u16
         then slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.h ht fors_adrs root_s auth
         else slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.h ht fors_adrs auth root_s)
        = ok a1 ∧
        arrayToBytes a1 =
          (if idx / 2 ^ j.val % 2 = 0
           then forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs (j.val + 1)
                  (idx / 2 ^ (j.val + 1)) (arrayToBytes root_s) (arrayToBytes auth)
           else forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs (j.val + 1)
                  (idx / 2 ^ (j.val + 1)) (arrayToBytes auth) (arrayToBytes root_s)) := by
      by_cases hpar : idx / 2 ^ j.val % 2 = 0
      · -- Even parity: i8 = 0
        have hi8_zero : (i7 &&& 1#u16) = 0#u16 := by
          have hv : (i7 &&& 1#u16).val = 0 := by rw [hi8_idx, hpar]
          scalar_tac
        rw [if_pos hi8_zero, if_pos hpar]
        exact ⟨a1e, ha1e_run, ha1e_spec.trans (forsNodeHash_eq_shakeH _ _ _ _ _ _).symm⟩
      · -- Odd parity: i8 ≠ 0
        have hi8_nz : ¬((i7 &&& 1#u16) = 0#u16) := by
          intro h; apply hpar; rw [← hi8_idx]; simp [h]
        rw [if_neg hi8_nz, if_neg hpar]
        exact ⟨a1o, ha1o_run, ha1o_spec.trans (forsNodeHash_eq_shakeH _ _ _ _ _ _).symm⟩
    -- 17. ha_index_mut_usize roots s
    have hmut := ha_index_mut_usize_eq roots s (by simp; exact hs_lt)
    set roots1 : Array (Array Std.U8 16#usize) 14#usize :=
      Array.from (roots.val.set s.val a1) (by simp [roots.property])
    -- root_s = roots0[s] via hroot_prev
    have hroot_s_eq : arrayToBytes root_s =
        arrayToBytes (roots0.val[s.val]'(by rw [roots0.property]; simp; exact hs_lt)) := by
      exact congrArg arrayToBytes hroot_prev
    -- IH preconditions: hdone' and htodo'
    have hdone' : ∀ t, t < s1.val → (ht14 : t < 14) →
        let idx' := t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val
        let prev := arrayToBytes (roots0.val[t]'(by rw [roots0.property]; simp; exact ht14))
        let auth_sib := arrayToBytes
          ((sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.val[j.val]'(by
            rw [(sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.property]; simp; exact hj))
        arrayToBytes (roots1.val[t]'(by rw [roots1.property]; simp; exact ht14)) =
          if (idx' / 2 ^ j.val) % 2 = 0 then
            forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs (j.val + 1)
              (idx' / 2 ^ (j.val + 1)) prev auth_sib
          else
            forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs (j.val + 1)
              (idx' / 2 ^ (j.val + 1)) auth_sib prev := by
      intro t ht_lt ht14
      by_cases heq : t = s.val
      · subst heq
        have hq : roots1.val[s.val]? = some a1 := by
          simp only [roots1, array_val_from]
          exact List.getElem?_set_self (by rw [roots.property]; simp; exact hs_lt)
        have h1 := List.getElem?_eq_getElem (show s.val < roots1.val.length by
          rw [show roots1.val.length = 14 from by rw [roots1.property]; simp]; exact hs_lt)
        rw [h1] at hq; have heq_a1 := Option.some.inj hq; rw [heq_a1]
        dsimp only
        rw [ha1_spec, hroot_s_eq]
      · have hne : s.val ≠ t := Ne.symm heq
        have hq : roots1.val[t]? = roots.val[t]? := by
          simp only [roots1, array_val_from]
          exact List.getElem?_set_ne hne
        have h1 := List.getElem?_eq_getElem (show t < roots1.val.length by
          rw [show roots1.val.length = 14 from by rw [roots1.property]; simp]; exact ht14)
        have h2 := List.getElem?_eq_getElem (show t < roots.val.length by
          rw [show roots.val.length = 14 from by rw [roots.property]; simp]; exact ht14)
        rw [h1, h2] at hq; have := Option.some.inj hq; rw [this]
        exact hdone t (by rw [hs1_val] at ht_lt; omega) ht14
    have htodo' : ∀ t (ht14 : t < 14), s1.val ≤ t →
        roots1.val[t]'(by rw [roots1.property]; simp; exact ht14) =
          roots0.val[t]'(by rw [roots0.property]; simp; exact ht14) := by
      intro t ht14 hge
      have hne : s.val ≠ t := by rw [hs1_val] at hge; omega
      have hq : roots1.val[t]? = roots.val[t]? := by
        simp only [roots1, array_val_from]
        exact List.getElem?_set_ne hne
      have h1 := List.getElem?_eq_getElem (show t < roots1.val.length by
        rw [show roots1.val.length = 14 from by rw [roots1.property]; simp]; exact ht14)
      have h2 := List.getElem?_eq_getElem (show t < roots.val.length by
        rw [show roots.val.length = 14 from by rw [roots.property]; simp]; exact ht14)
      rw [h1, h2] at hq
      have := Option.some.inj hq
      rw [this]
      exact htodo t ht14 (by rw [hs1_val] at hge; omega)
    -- Apply IH
    obtain ⟨u', roots', hrun, hpost⟩ := ih s1 roots1 u7 (by rw [hs1_val]; omega) hdone' htodo'
    refine ⟨u', roots', ?_, hpost⟩
    -- Execution trace
    unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop2_loop0
    apply loop_step_cont
      (a' := ({ start := s1, «end» := 14#usize }, sig, u7, roots1))
    · unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop2_loop0.body
      dsimp only; rw [hnext, bind_ok_pair]; dsimp only
      rw [hfidx, bind_ok, hshl_const, hi1_eq, bind_ok]
      rw [hidx_i, bind_ok]
      simp only [lift, bind_ok]
      rw [hleaf_eq, bind_ok]
      rw [hi4_eq, bind_ok, hi5_eq, bind_ok]
      rw [hu7_eq, bind_ok]
      rw [hfm_eq, bind_ok]
      rw [hauth_eq, bind_ok]
      rw [hidx_r, bind_ok, hclone, bind_ok]
      rw [hi7_eq, bind_ok]
      rw [ha1_run, bind_ok]
      rw [hmut, bind_ok_pair]
    · unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop2_loop0 at hrun
      exact hrun

/-! #### Loop 2: height loop (default_loop2) -/

set_option maxHeartbeats 3200000 in
private theorem fors_loop2_spec
    (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht)
    (adrs : slh_dsa.address.ForsTree) (vAdrs : Adrs)
    (hlayer : adrs.layer_adrs.val.val = vAdrs.layer)
    (htree_hi : adrs.tree_adrs_high.val = 0#u32)
    (htree_lo : adrs.tree_adrs_low.val.val = vAdrs.tree)
    (htype : adrs.type_const.val.val = 3)
    (hvtype : vAdrs.type = 3)
    (hkp : adrs.key_pair_adrs.val.val = vAdrs.word1)
    (indices : Array Std.U16 14#usize)
    (sig : slh_dsa.fors.ForsSignature)
    (hindices_bound : ∀ t (ht14 : t < 14),
      (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val < 4096) :
    ∀ (k : Nat) (sj : Std.U32)
      (roots : Array (Array Std.U8 16#usize) 14#usize)
      (tree_height_field tree_index_field : zerocopy.byteorder.U32),
      sj.val + k = 12 →
      -- Invariant: roots[t] = climb(nodeHash, idx, leaf, auth.take sj)
      (∀ t (ht14 : t < 14),
        let idx := t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val
        let leaf := shakeF (arrayToBytes pk_seed)
          (forsNodeAdrs vAdrs 0 idx)
          (arrayToBytes (sig.val[t]'(by rw [sig.property]; simp; exact ht14)).sk)
        let auth := ((sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.val.map arrayToBytes).take 12
        arrayToBytes (roots.val[t]'(by rw [roots.property]; simp; exact ht14)) =
          PerfectMerkleTree.climb (forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs)
            idx leaf (auth.take sj.val)) →
      ∃ u1' u2' : zerocopy.byteorder.U32,
      ∃ roots' : Array (Array Std.U8 16#usize) 14#usize,
        slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop2
          { start := 0#usize, «end» := 14#usize }
          { start := sj, «end» := 12#u32 } ht sig
          adrs.layer_adrs adrs.tree_adrs_high adrs.tree_adrs_low
          adrs.type_const adrs.key_pair_adrs tree_height_field tree_index_field
          indices roots = ok (u1', u2', roots') ∧
        ∀ t (ht14 : t < 14),
          let idx := t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val
          let leaf := shakeF (arrayToBytes pk_seed)
            (forsNodeAdrs vAdrs 0 idx)
            (arrayToBytes (sig.val[t]'(by rw [sig.property]; simp; exact ht14)).sk)
          let auth := ((sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.val.map arrayToBytes).take 12
          arrayToBytes (roots'.val[t]'(by rw [roots'.property]; simp; exact ht14)) =
            PerfectMerkleTree.climb (forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs)
              idx leaf auth := by
  intro k
  induction k with
  | zero =>
    intro sj roots tree_height_field tree_index_field hs hinv_roots
    have hsj12 : sj.val = 12 := by omega
    refine ⟨tree_height_field, tree_index_field, roots, ?_, ?_⟩
    · -- Execution trace: loop terminates at sj = 12
      unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop2
      apply loop_step_done
      unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop2.body
      dsimp only
      rw [range_next_u32_none (by intro hlt; have : sj.val < 12 := hlt; omega), bind_ok_pair]
    · -- Postcondition: auth.take 12 = auth (since auth = (...).take 12)
      intro t ht14; dsimp only
      have := hinv_roots t ht14; dsimp only at this
      erw [hsj12, List.take_take, Nat.min_self] at this; exact this
  | succ k ih =>
    intro sj roots tree_height_field tree_index_field hs hinv_roots
    have hsj_lt : sj.val < 12 := by omega
    -- Range step for outer loop
    have hlt : sj < 12#u32 := by change sj.val < 12; exact hsj_lt
    obtain ⟨sj1, hsj1_val, hnext_j⟩ := range_next_u32_some hlt
    -- j + 1 (height value)
    obtain ⟨i_h, hi_h_eq, hi_h_val⟩ :=
      of_wp (e := sj + 1#u32) (P := fun u : U32 => u.val = sj.val + 1) (by step; omega)
    -- BigEndian.set for tree_height
    obtain ⟨u7, hu7_eq, hu7_val⟩ := big_endian_set_val tree_height_field i_h
    have hth' : u7.val.val = sj.val + 1 := by rw [hu7_val]; exact hi_h_val
    -- Call fors_loop2_loop0_spec for this height
    -- The inner loop processes all 14 trees at height sj
    -- Its postcondition relates roots' to roots0 via forsNodeHash
    obtain ⟨u_ti', roots1, hinner_run, hinner_post⟩ :=
      fors_loop2_loop0_spec pk_seed ht hinv adrs vAdrs hlayer htree_hi htree_lo
        htype hvtype hkp indices sig sj hsj_lt roots u7 hth' hindices_bound
        14 0#usize roots tree_index_field (by simp) (by intro t ht_lt; simp at ht_lt)
        (fun t ht14 hge => rfl)
    -- Convert inner loop postcondition to climb invariant via climb_snoc
    have hinv_next : ∀ t (ht14 : t < 14),
        let idx := t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val
        let leaf := shakeF (arrayToBytes pk_seed)
          (forsNodeAdrs vAdrs 0 idx)
          (arrayToBytes (sig.val[t]'(by rw [sig.property]; simp; exact ht14)).sk)
        let auth := ((sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.val.map arrayToBytes).take 12
        arrayToBytes (roots1.val[t]'(by rw [roots1.property]; simp; exact ht14)) =
          PerfectMerkleTree.climb (forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs)
            idx leaf (auth.take sj1.val) := by
      intro t ht14; dsimp only; rw [hsj1_val]
      set idx := t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val
      set leaf := shakeF (arrayToBytes pk_seed) (forsNodeAdrs vAdrs 0 idx)
        (arrayToBytes (sig.val[t]'(by rw [sig.property]; simp; exact ht14)).sk)
      set auth := ((sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.val.map arrayToBytes).take 12
      have hauth_len : auth.length = 12 := by
        simp only [auth, List.length_take, List.length_map,
          (sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.property]; simp
      have hauth_succ : auth.take (sj.val + 1) =
          auth.take sj.val ++ [auth[sj.val]'(by omega)] := by
        exact List.take_succ_eq_append_getElem (by omega)
      have htake_len : (auth.take sj.val).length = sj.val := by
        rw [List.length_take]; omega
      have hauth_get : auth[sj.val]'(by omega) =
          arrayToBytes ((sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.val[sj.val]'(by
            rw [(sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.property]; simp; exact hsj_lt)) := by
        simp only [auth, List.getElem_take, List.getElem_map]
      have hprev : arrayToBytes (roots.val[t]'(by rw [roots.property]; simp; exact ht14)) =
          PerfectMerkleTree.climb (forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs)
            idx leaf (auth.take sj.val) := hinv_roots t ht14
      -- Use erw to bypass type-correctness issue from dsimp's decide reduction
      erw [hauth_succ, climb_snoc, htake_len, ← hprev, hauth_get]
      exact hinner_post t ht14
    -- Apply IH
    obtain ⟨u1', u2', roots', hrun, hpost⟩ :=
      ih sj1 roots1 u7 u_ti' (by rw [hsj1_val]; omega) hinv_next
    refine ⟨u1', u2', roots', ?_, hpost⟩
    -- Execution trace
    unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop2
    apply loop_step_cont
      (a' := ({ start := sj1, «end» := 12#u32 }, sig, u7, u_ti', roots1))
    · unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop2.body
      dsimp only; rw [hnext_j, bind_ok_pair]; dsimp only
      rw [hi_h_eq, bind_ok]
      rw [hu7_eq, bind_ok]
      rw [hinner_run, bind_ok_pair]; rfl
    · unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default_loop2 at hrun
      exact hrun

-- Helper: prove List.map f l = (Vector.ofFn g).toList by element-wise equality.
-- Takes the generating function g directly, so the callback receives g ⟨i, hi⟩ on
-- the RHS.  Avoids a WHNF timeout from List.ext_getElem processing the full vector.
private theorem list_map_eq_ofFn_toList {α β : Type _} {n : ℕ}
    (f : α → β) (l : List α) (hl : l.length = n) (g : Fin n → β)
    (h : ∀ (i : ℕ) (hi : i < n), f (l[i]'(hl ▸ hi)) = g ⟨i, hi⟩) :
    l.map f = (Vector.ofFn g).toList := by
  apply List.ext_getElem
  · simp [List.length_map, hl, Vector.length_toList]
  · intro i hi1 hi2
    have hi : i < n := by simp [List.length_map, hl] at hi1; exact hi1
    rw [List.getElem_map, Vector.getElem_toList, Vector.getElem_ofFn]
    exact h i hi

/-! #### Main theorem: fors_pk_from_sig_refines_vcvio -/

set_option maxHeartbeats 6400000 in
theorem fors_pk_from_sig_refines_vcvio
    (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht)
    (sig : slh_dsa.fors.ForsSignature)
    (md : Array Std.U8 21#usize)
    (adrs : slh_dsa.address.ForsTree) (vAdrs : Adrs)
    (hlayer : adrs.layer_adrs.val.val = vAdrs.layer)
    (hlayer0 : vAdrs.layer = 0)
    (htree_hi : adrs.tree_adrs_high.val = 0#u32)
    (htree_lo : adrs.tree_adrs_low.val.val = vAdrs.tree)
    (htype : adrs.type_const.val.val = 3)
    (hvtype : vAdrs.type = 3)
    (hkp : adrs.key_pair_adrs.val.val = vAdrs.word1) :
    ∃ out : Array Std.U8 16#usize,
      slh_dsa.fors.ForsParams.fors_pk_from_sig.default ht sig md adrs = ok out ∧
      arrayToBytes out =
        SLHDSA.forsPkFromSig prims128s (toVcvioFors sig) (md.val.map u8ToByte)
          (arrayToBytes pk_seed) vAdrs := by
  -- Step 1: Unfold and process clone
  unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.default
  rw [fors_tree_clone_eq, bind_ok]
  -- Step 2: ha_as_slice
  unfold Aeneas.Std.Mono.ha_as_slice
  rw [bind_ok]
  -- Step 3: base_2b
  have hmd_len : (Array.to_slice md).val.length ≥ 21 := by
    simp [Array.to_slice, md.property]
  obtain ⟨indices, hindices_eq, hindices_map⟩ := base_2b_refines_vcvio (Array.to_slice md) hmd_len
  rw [hindices_eq, bind_ok]
  -- Simplify typenum constant
  have h14 : typenum.uint.UInt_18.Insts.TypenumMarker_traitsUnsigned.USIZE = 14#usize := by
    unfold typenum.uint.UInt_18.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  -- Step 4: ha_default for roots
  have hroots0 : (Aeneas.Std.Mono.ha_default : Result (Array (Array Std.U8 16#usize) 14#usize)) =
      ok (Array.repeat 14#usize (Array.repeat 16#usize 0#u8)) := by
    simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default, bind_ok]
  rw [h14, hroots0, bind_ok]
  -- Step 5: range_into_iter (identity)
  unfold Aeneas.Std.Mono.range_into_iter
  rw [bind_ok]
  set roots0 : Array (Array Std.U8 16#usize) 14#usize :=
    Array.repeat 14#usize (Array.repeat 16#usize 0#u8)
  -- Step 6: loop0 — copy sig[t].sk into roots[t]
  obtain ⟨roots1, hloop0_eq, hloop0_post⟩ :=
    fors_loop0_spec sig 14 0#usize roots0 (by simp) (by intro i hi; simp at hi)
  rw [hloop0_eq, bind_ok_pair]
  -- Step 7: BigEndian.set tree_height to 0
  obtain ⟨u, hu_eq, hu_val⟩ := big_endian_set_val adrs.tree_height 0#u32
  rw [hu_eq, bind_ok]
  -- Step 8: loop1 — apply F hash to each root
  -- We need adrs with tree_height = u for fors_loop1_spec
  set adrs_u : slh_dsa.address.ForsTree := { adrs with tree_height := u }
  have hth0 : adrs_u.tree_height.val = 0#u32 := by
    simp only [adrs_u]
    exact UScalar.eq_of_val_eq (by simpa using hu_val)
  obtain ⟨u1, roots2, hloop1_eq, hloop1_post⟩ :=
    fors_loop1_spec pk_seed ht hinv sig adrs_u vAdrs
      (by simp only [adrs_u]; exact hlayer) htree_hi
      (by simp only [adrs_u]; exact htree_lo)
      (by simp only [adrs_u]; exact htype) hvtype
      (by simp only [adrs_u]; exact hkp)
      hth0 indices 14 0#usize adrs.tree_index roots1 (by simp)
      (fun t ht_lt ht14 => by simp at ht_lt)
      (fun t ht14 hge => hloop0_post t ht14)
  rw [show adrs_u.layer_adrs = adrs.layer_adrs from rfl,
      show adrs_u.tree_adrs_high = adrs.tree_adrs_high from rfl,
      show adrs_u.tree_adrs_low = adrs.tree_adrs_low from rfl,
      show adrs_u.type_const = adrs.type_const from rfl,
      show adrs_u.key_pair_adrs = adrs.key_pair_adrs from rfl,
      show adrs_u.tree_height = u from rfl] at hloop1_eq
  rw [hloop1_eq, bind_ok_pair]
  -- Step 9: range_into_iter for 0..12
  have h12 : typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.U32 = 12#u32 := by
    unfold typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.U32; rfl
  rw [h12]; simp only [Aeneas.Std.Mono.range_into_iter, bind_ok]
  -- Step 10: Establish indices bound for loop2
  have hsl : (Array.to_slice md).val = md.val := by simp [Array.to_slice]
  have hindices_map' : indices.val.map (fun u => u.val) = base2b (md.val.map u8ToByte) 12 14 := by
    rw [hindices_map, hsl]
  have hindices_eq_forsIdx : ∀ t (ht14 : t < 14),
      (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val =
        forsIdx p128s (md.val.map u8ToByte) t := by
    intro t ht14
    unfold forsIdx
    have hlen14 : (base2b (md.val.map u8ToByte) 12 14).length = 14 := by
      have := base2b_length (md.val.map u8ToByte) 12 14; exact this
    have hp : p128s.a = 12 := by simp [p128s, FipsParameterSet.params]
    have hk : p128s.k = 14 := by simp [p128s, FipsParameterSet.params]
    rw [hp, hk]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen14]; exact ht14)]
    simp only [Option.getD_some]
    have hmap := congrArg (fun l => l[t]?) hindices_map'
    simp only [List.getElem?_map] at hmap
    rw [List.getElem?_eq_getElem (by rw [indices.property]; simp; exact ht14),
        List.getElem?_eq_getElem (by rw [hlen14]; exact ht14)] at hmap
    exact Option.some.inj hmap
  have hindices_bound : ∀ t (ht14 : t < 14),
      (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val < 4096 := by
    intro t ht14
    rw [hindices_eq_forsIdx t ht14]
    have := forsIdx_lt p128s (md.val.map u8ToByte) t
    simp [p128s, FipsParameterSet.params] at this; exact this
  -- Step 11: Establish initial loop2 invariant from loop1 postcondition
  have hinit_loop2 : ∀ t (ht14 : t < 14),
      let idx := t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val
      let leaf := shakeF (arrayToBytes pk_seed)
        (forsNodeAdrs vAdrs 0 idx)
        (arrayToBytes (sig.val[t]'(by rw [sig.property]; simp; exact ht14)).sk)
      let auth := ((sig.val[t]'(by rw [sig.property]; simp; exact ht14)).auth.val.map arrayToBytes).take 12
      arrayToBytes (roots2.val[t]'(by rw [roots2.property]; simp; exact ht14)) =
        PerfectMerkleTree.climb (forsNodeHash prims128s (arrayToBytes pk_seed) vAdrs)
          idx leaf (auth.take (0#u32).val) := by
    intro t ht14
    simp only [show (0#u32 : U32).val = 0 from rfl, List.take_zero, climb_nil]
    exact hloop1_post t ht14
  -- Step 12: loop2 — height loop
  obtain ⟨u2, u3, roots3, hloop2_eq, hloop2_post⟩ :=
    fors_loop2_spec pk_seed ht hinv adrs vAdrs hlayer htree_hi htree_lo htype hvtype hkp
      indices sig hindices_bound 12 0#u32 roots2 u u1 (by simp) hinit_loop2
  -- Step 13: Compute the remaining tail (loop2 → fors_roots → T_l) in one shot
  -- to avoid type-correctness pollution from erw
  set fr : slh_dsa.address.ForsRoots :=
    { layer_adrs := ⟨0#u32⟩, tree_adrs_high := adrs.tree_adrs_high,
      tree_adrs_low := adrs.tree_adrs_low, type_const := ⟨4#u32⟩,
      key_pair_adrs := adrs.key_pair_adrs, padding := ⟨0#u64⟩ }
  have hfr : slh_dsa.address.ForsTree.fors_roots
      { adrs with tree_height := u2, tree_index := u3 } = ok fr := by
    unfold slh_dsa.address.ForsTree.fors_roots Aeneas.Std.Mono.into
      slh_dsa.address.ForsRoots.Insts.Slh_dsaAddressAddress.TYPE_CONST
    simp only [fr, Aeneas.Std.Mono.MonoFrom.fromVal, bind_ok]
  have hadrs_fr : ∀ s, zerocopy.IntoBytes.as_bytes.default fr = ok s →
      listU8ToByteArray s.val = shakeAddress (forsPkAdrs vAdrs) := by
    apply adrs_fors_roots_refines_vcvio
    · -- hlayer: fr.layer_adrs.val.val = (forsPkAdrs vAdrs).layer
      show (0#u32 : U32).val = (forsPkAdrs vAdrs).layer
      simp [forsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, hlayer0]
    · exact htree_hi
    · -- htree_lo: fr.tree_adrs_low.val.val = (forsPkAdrs vAdrs).tree
      simp only [fr, forsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress]; exact htree_lo
    · -- htype: fr.type_const.val.val = (forsPkAdrs vAdrs).type
      show (4#u32 : U32).val = (forsPkAdrs vAdrs).type
      simp [forsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, AddrType.toCode]
    · -- hkp: fr.key_pair_adrs.val.val = (forsPkAdrs vAdrs).word1
      simp only [fr, forsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
        Adrs.getKeyPairAddress]; exact hkp
    · -- hpad: fr.padding.val = 0#u64
      rfl
    · -- hw2: (forsPkAdrs vAdrs).word2 = 0
      simp [forsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress]
    · -- hw3: (forsPkAdrs vAdrs).word3 = 0
      simp [forsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress]
  obtain ⟨out, hout_eq, hout_spec⟩ :=
    t_refines_vcvio pk_seed ht hinv fr roots3 (forsPkAdrs vAdrs) hadrs_fr
  -- Step 15: Rewrite loop2 and tail into goal
  -- Use erw to handle the type-correctness pollution
  -- Build the full execution chain using bind_ok
  refine ⟨out, ?_, ?_⟩
  · -- Computation = ok out
    exact bind_ok_triple hloop2_eq (by simp [hfr, hout_eq])
  · -- Step 16: Connect to VCVio forsPkFromSig
    have hfpk := @forsPkFromSig_eq_tl p128s prims128s (toVcvioFors sig)
      (md.val.map u8ToByte) (arrayToBytes pk_seed) vAdrs
    rw [hout_spec]
    -- Unfold forsPkFromSig to reach prims128s.Thash directly
    have hfpk := @forsPkFromSig_eq_tl p128s prims128s (toVcvioFors sig)
      (md.val.map u8ToByte) (arrayToBytes pk_seed) vAdrs
    have h_fn_eq : ∀ (xs : List (Bytes (16#usize).val)),
        @shakeTl (16#usize).val (arrayToBytes pk_seed) (forsPkAdrs vAdrs) xs =
        prims128s.Tl (arrayToBytes pk_seed) (forsPkAdrs vAdrs) xs := fun _ => rfl
    rw [hfpk, h_fn_eq]
    -- Goal: prims128s.Tl pk adrs L1 = prims128s.Tl pk adrs (Vector.ofFn ...).toList
    apply congrArg
    -- Use Fin-indexed helper to avoid WHNF timeout on Vector.ofFn
    exact list_map_eq_ofFn_toList arrayToBytes roots3.val roots3.property _ fun t ht14 => by
      -- From loop2 postcondition
      have hpost := hloop2_post t ht14
      dsimp only at hpost
      rw [hpost]
      -- Match idx
      have hidx_eq : t * 4096 + (indices.val[t]'(by rw [indices.property]; simp; exact ht14)).val =
          t * 2 ^ p128s.a + forsIdx p128s (md.val.map u8ToByte) t := by
        rw [hindices_eq_forsIdx t ht14]
        simp [p128s, FipsParameterSet.params]
      rw [hidx_eq]
      -- Avoid 'congr 1' on climb (it calls whnf which triggers expensive unfolding).
      -- Instead, rewrite leaf and auth on the LHS to match toVcvioForsTree sig_t,
      -- then let simp normalise (toVcvioFors sig)[t] in the RHS via lemma rewriting.
      set sig_t := sig.val[t]'(by rw [sig.property]; simp; exact ht14) with hsig_t_def
      -- Rewrite leaf: shakeF = prims128s.F, arrayToBytes sig_t.sk = (toVcvioForsTree sig_t).sk
      have hleaf_eq : shakeF (arrayToBytes pk_seed)
          (forsNodeAdrs vAdrs 0 (t * 2 ^ p128s.a + forsIdx p128s (md.val.map u8ToByte) t))
          (arrayToBytes sig_t.sk) =
        prims128s.F (arrayToBytes pk_seed)
          (forsNodeAdrs vAdrs 0 (t * 2 ^ p128s.a + forsIdx p128s (md.val.map u8ToByte) t))
          (toVcvioForsTree sig_t).sk := rfl
      rw [hleaf_eq]
      -- Rewrite auth: .take 12 is a no-op, then match toVcvioForsTree sig_t's auth
      have hauth_len : sig_t.auth.val.length = 12 := by rw [sig_t.auth.property]; simp
      have hauth_eq : (sig_t.auth.val.map arrayToBytes).take 12 =
          (toVcvioForsTree sig_t).auth.toList := by
        rw [List.take_of_length_le (by rw [List.length_map]; omega)]
        apply List.ext_getElem
        · rw [List.length_map, hauth_len]; exact Vector.length_toList.symm
        · intro j hj1 hj2
          rw [List.getElem_map]
          refine Eq.trans ?_ (Eq.trans (Vector.getElem_toList ..) (Vector.getElem_ofFn ..)).symm
          rfl
      rw [hauth_eq]
      -- LHS now uses toVcvioForsTree sig_t; RHS uses (toVcvioFors sig)[t].
      -- Bridge: rewrite sig_t back to (toVcvioFors sig)[t] so both sides match.
      -- Bridge: (toVcvioFors sig)[t] = toVcvioForsTree sig_t, following the WOTS pattern.
      -- Provide the RHS in the exact form matching Vector.ofFn's body.
      have hsig_eq : (toVcvioFors sig)[t]'ht14 =
          toVcvioForsTree (sig.val[t]'(by rw [sig.property]; exact ht14)) :=
        Vector.getElem_ofFn ..
      -- sig_t = sig.val[t]'(by ...; simp; ...) which equals the above by proof irrelevance
      rw [show sig.val[t]'(by rw [sig.property]; exact ht14) = sig_t from rfl] at hsig_eq
      -- Rewrite both sides to use (toVcvioFors sig)[t], then rfl closes
      -- (↑⟨t,ht14⟩ = t definitionally, have-let zeta-reduces).
      rw [← hsig_eq]; rfl

/-! ### Part 2: WOTS+ `wots_pk_from_sig.default` -/

private theorem wots_loop0_spec (msg : Array Std.U16 32#usize)
    (hmsg_lt : ∀ i (hi : i < 32), (msg.val[i]'(by rw [msg.property]; simp; exact hi)).val < 16) :
    ∀ (k : Nat) (s : Usize) (acc : U16),
      s.val + k = 32 →
      acc.val ≤ 15 * s.val →
      ∃ csum : U16,
        slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop0
          { start := s, «end» := 32#usize } msg acc = ok csum ∧
        csum.val = acc.val + ((msg.val.drop s.val).map (fun u => 15 - u.val)).sum := by
  intro k
  induction k with
  | zero =>
    intro s acc hs hacc
    have hdrop : msg.val.drop s.val = [] := List.drop_eq_nil_iff.mpr (by rw [msg.property]; simp; omega)
    refine ⟨acc, ?_, by simp [hdrop]⟩
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop0
    apply loop_step_done
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop0.body
    dsimp only
    rw [range_next_usize_none (by simp; omega), bind_ok_pair]
  | succ k ih =>
    intro s acc hs hacc
    have hs_lt : s.val < 32 := by omega
    obtain ⟨s1, hs1_val, hnext⟩ := range_next_usize_some (s := s) (e := 32#usize) (by simp; omega)
    have hlogw : slh_dsa.wots.LOG_W = 4#usize := by unfold slh_dsa.wots.LOG_W; rfl
    have hshl : (1#u16 <<< 4#usize : Result U16) = ok 16#u16 := by
      obtain ⟨u, hu_eq, hu_val⟩ :=
        of_wp (e := 1#u16 <<< 4#usize) (P := fun u : U16 => u.val = 16) (by
          step as ⟨u, hu⟩; simp [hu, U16.size, U16.numBits])
      rw [hu_eq]; congr 1; apply UScalar.eq_of_val_eq; simpa using hu_val
    have hsub1 : (16#u16 - 1#u16 : Result U16) = ok 15#u16 := by
      obtain ⟨u, hu_eq, hu_val⟩ :=
        of_wp (e := 16#u16 - 1#u16) (P := fun u : U16 => u.val = 15) (by step; omega)
      rw [hu_eq]; congr 1; apply UScalar.eq_of_val_eq; simpa using hu_val
    set m_s := msg.val[s.val]'(by rw [msg.property]; simp; exact hs_lt)
    have hm_lt : m_s.val < 16 := hmsg_lt s.val hs_lt
    obtain ⟨d, hd_eq, hd_val⟩ :=
      of_wp (e := 15#u16 - m_s) (P := fun u : U16 => u.val = 15 - m_s.val) (by step; omega)
    obtain ⟨acc1, hacc1_eq, hacc1_val⟩ :=
      of_wp (e := acc + d) (P := fun u : U16 => u.val = acc.val + (15 - m_s.val)) (by step; omega)
    obtain ⟨csum, hcsum_eq, hcsum_val⟩ := ih s1 acc1 (by omega) (by omega)
    refine ⟨csum, ?_, ?_⟩
    · unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop0
      apply loop_step_cont (a' := ({ start := s1, «end» := 32#usize }, acc1))
      · unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop0.body
        dsimp only; rw [hnext, bind_ok_pair]; dsimp only
        rw [hlogw, hshl, bind_ok, hsub1, bind_ok]
        rw [ha_index_usize_eq msg s (by simp; omega), bind_ok]
        rw [hd_eq, bind_ok, hacc1_eq, bind_ok]
      · exact hcsum_eq
    · have hdrop : msg.val.drop s.val = m_s :: msg.val.drop s1.val := by
        rw [hs1_val, List.drop_eq_getElem_cons (by rw [msg.property]; simp; exact hs_lt)]
      rw [hdrop, List.map_cons, List.sum_cons]
      omega

private theorem wots_loop1_spec (msg : Array Std.U16 32#usize) :
    ∀ (k : Nat) (s : Usize) (start : Array Std.U32 35#usize),
      s.val + k = 32 →
      (∀ i (_hi : i < s.val) (hi32 : i < 32),
        (start.val[i]'(by rw [start.property]; simp; omega)).val =
          (msg.val[i]'(by rw [msg.property]; simp; exact hi32)).val) →
      ∃ start' : Array Std.U32 35#usize,
        slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop1
          { start := s, «end» := 32#usize } msg start = ok start' ∧
        ∀ i (hi : i < 32),
          (start'.val[i]'(by rw [start'.property]; simp; omega)).val =
            (msg.val[i]'(by rw [msg.property]; simp; exact hi)).val := by
  intro k
  induction k with
  | zero =>
    intro s start hs hinv
    refine ⟨start, ?_, fun i hi => hinv i (by omega) hi⟩
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop1
    apply loop_step_done
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop1.body
    dsimp only
    rw [range_next_usize_none (by simp; omega), bind_ok_pair]
  | succ k ih =>
    intro s start hs hinv
    have hs_lt : s.val < 32 := by omega
    obtain ⟨s1, hs1_val, hnext⟩ := range_next_usize_some (s := s) (e := 32#usize) (by simp; omega)
    set m_s := msg.val[s.val]'(by rw [msg.property]; simp; exact hs_lt)
    have hcast : (core.convert.num.FromU32U16.from m_s).val = m_s.val := by
      unfold core.convert.num.FromU32U16.from
      rw [← UScalar.bv_toNat, ← UScalar.bv_toNat]
      simp [BitVec.toNat_setWidth]
      scalar_tac
    set start1 : Array Std.U32 35#usize :=
      Array.from (start.val.set s.val (core.convert.num.FromU32U16.from m_s)) (by simp [start.property])
    have hinv' : ∀ i (hi : i < s1.val) (hi32 : i < 32),
        (start1.val[i]'(by rw [start1.property]; simp; omega)).val =
          (msg.val[i]'(by rw [msg.property]; simp; exact hi32)).val := by
      intro i hi hi32
      simp only [start1, array_val_from]
      by_cases heq : i = s.val
      · subst heq; rw [List.getElem_set_self (by simp [start.property]; omega), hcast]
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hinv i (by omega) hi32
    obtain ⟨start', hrun, hpost⟩ := ih s1 start1 (by omega) hinv'
    refine ⟨start', ?_, hpost⟩
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop1
    apply loop_step_cont (a' := ({ start := s1, «end» := 32#usize }, start1))
    · unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop1.body
      dsimp only; rw [hnext, bind_ok_pair]; dsimp only
      rw [ha_index_usize_eq msg s (by simp; omega), bind_ok]
      simp only [lift, bind_ok]
      rw [ha_index_mut_usize_eq start s (by simp; omega), bind_ok_pair]
    · exact hrun

private theorem wots_loop2_spec (csum_chunks : Array Std.U16 3#usize) :
    ∀ (k : Nat) (s : Usize) (start : Array Std.U32 35#usize),
      s.val + k = 3 →
      (∀ i (_hi : i < s.val) (hi3 : i < 3),
        (start.val[32 + i]'(by rw [start.property]; simp; omega)).val =
          (csum_chunks.val[i]'(by rw [csum_chunks.property]; simp; exact hi3)).val) →
      ∃ start' : Array Std.U32 35#usize,
        slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop2
          { start := s, «end» := 3#usize } csum_chunks start = ok start' ∧
        (∀ i (hi : i < 32),
          start'.val[i]'(by rw [start'.property]; simp; omega) =
            start.val[i]'(by rw [start.property]; simp; omega)) ∧
        (∀ i (hi : i < 3),
          (start'.val[32 + i]'(by rw [start'.property]; simp; omega)).val =
            (csum_chunks.val[i]'(by rw [csum_chunks.property]; simp; exact hi)).val) := by
  intro k
  induction k with
  | zero =>
    intro s start hs hinv
    refine ⟨start, ?_, fun _ _ => rfl, fun i hi => hinv i (by omega) hi⟩
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop2
    apply loop_step_done
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop2.body
    dsimp only
    rw [range_next_usize_none (by simp; omega), bind_ok_pair]
  | succ k ih =>
    intro s start hs hinv
    have hs_lt : s.val < 3 := by omega
    obtain ⟨s1, hs1_val, hnext⟩ := range_next_usize_some (s := s) (e := 3#usize) (by simp; omega)
    have h32 : typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE = 32#usize := by
      unfold typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
    obtain ⟨i3, hi3_eq, hi3_val⟩ :=
      of_wp (e := 32#usize + s) (P := fun u : Usize => u.val = 32 + s.val) (by step; omega)
    set c_s := csum_chunks.val[s.val]'(by rw [csum_chunks.property]; simp; exact hs_lt)
    have hcast : (core.convert.num.FromU32U16.from c_s).val = c_s.val := by
      unfold core.convert.num.FromU32U16.from
      rw [← UScalar.bv_toNat, ← UScalar.bv_toNat]
      simp [BitVec.toNat_setWidth]
      scalar_tac
    set start1 : Array Std.U32 35#usize :=
      Array.from (start.val.set i3.val (core.convert.num.FromU32U16.from c_s)) (by simp [start.property])
    have hinv' : ∀ i (hi : i < s1.val) (hi3 : i < 3),
        (start1.val[32 + i]'(by rw [start1.property]; simp; omega)).val =
          (csum_chunks.val[i]'(by rw [csum_chunks.property]; simp; exact hi3)).val := by
      intro i hi hi3
      simp only [start1, array_val_from, hi3_val]
      by_cases heq : i = s.val
      · subst heq; rw [List.getElem_set_self (by simp [start.property]; omega), hcast]
      · rw [List.getElem_set_ne (by omega)]; exact hinv i (by omega) hi3
    obtain ⟨start', hrun, hkeep, hpost⟩ := ih s1 start1 (by omega) hinv'
    refine ⟨start', ?_, fun i hi => ?_, hpost⟩
    · unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop2
      apply loop_step_cont (a' := ({ start := s1, «end» := 3#usize }, start1))
      · unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop2.body
        dsimp only; rw [hnext, bind_ok_pair]; dsimp only
        rw [ha_index_usize_eq csum_chunks s (by simp; omega), bind_ok]
        simp only [lift, bind_ok]
        rw [h32, hi3_eq, bind_ok]
        rw [ha_index_mut_usize_eq start i3 (by simp; omega), bind_ok_pair]
      · exact hrun
    · rw [hkeep i hi]
      simp only [start1, array_val_from, hi3_val]
      rw [List.getElem_set_ne (by omega)]

private theorem wots_loop3_spec (start : Array Std.U32 35#usize)
    (hstart_lt : ∀ i (hi : i < 35), (start.val[i]'(by rw [start.property]; simp; exact hi)).val < 16) :
    ∀ (k : Nat) (s : Usize) (steps : Array Std.U32 35#usize),
      s.val + k = 35 →
      (∀ i (_hi : i < s.val) (hi35 : i < 35),
        (steps.val[i]'(by rw [steps.property]; simp; exact hi35)).val =
          15 - (start.val[i]'(by rw [start.property]; simp; exact hi35)).val) →
      ∃ steps' : Array Std.U32 35#usize,
        slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop3
          { start := s, «end» := 35#usize } start steps = ok steps' ∧
        ∀ i (hi : i < 35),
          (steps'.val[i]'(by rw [steps'.property]; simp; exact hi)).val =
            15 - (start.val[i]'(by rw [start.property]; simp; exact hi)).val := by
  intro k
  induction k with
  | zero =>
    intro s steps hs hinv
    refine ⟨steps, ?_, fun i hi => hinv i (by omega) hi⟩
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop3
    apply loop_step_done
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop3.body
    dsimp only
    rw [range_next_usize_none (by simp; omega), bind_ok_pair]
  | succ k ih =>
    intro s steps hs hinv
    have hs_lt : s.val < 35 := by omega
    obtain ⟨s1, hs1_val, hnext⟩ := range_next_usize_some (s := s) (e := 35#usize) (by simp; omega)
    have hw : slh_dsa.wots.W = 16#u32 := by unfold slh_dsa.wots.W; rfl
    have hsub1 : (16#u32 - 1#u32 : Result U32) = ok 15#u32 := by
      obtain ⟨u, hu_eq, hu_val⟩ :=
        of_wp (e := 16#u32 - 1#u32) (P := fun u : U32 => u.val = 15) (by step; omega)
      rw [hu_eq]; congr 1; apply UScalar.eq_of_val_eq; simpa using hu_val
    set st_s := start.val[s.val]'(by rw [start.property]; simp; exact hs_lt)
    have hst_lt : st_s.val < 16 := hstart_lt s.val hs_lt
    obtain ⟨d, hd_eq, hd_val⟩ :=
      of_wp (e := 15#u32 - st_s) (P := fun u : U32 => u.val = 15 - st_s.val) (by step; omega)
    set steps1 : Array Std.U32 35#usize :=
      Array.from (steps.val.set s.val d) (by simp [steps.property])
    have hinv' : ∀ i (hi : i < s1.val) (hi35 : i < 35),
        (steps1.val[i]'(by rw [steps1.property]; simp; exact hi35)).val =
          15 - (start.val[i]'(by rw [start.property]; simp; exact hi35)).val := by
      intro i hi hi35
      simp only [steps1, array_val_from]
      by_cases heq : i = s.val
      · subst heq; rw [List.getElem_set_self (by simp [steps.property]; exact hs_lt), hd_val]
      · rw [List.getElem_set_ne (Ne.symm heq)]; exact hinv i (by omega) hi35
    obtain ⟨steps', hrun, hpost⟩ := ih s1 steps1 (by omega) hinv'
    refine ⟨steps', ?_, hpost⟩
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop3
    apply loop_step_cont (a' := ({ start := s1, «end» := 35#usize }, steps1))
    · unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default_loop3.body
      dsimp only; rw [hnext, bind_ok_pair]; dsimp only
      rw [hw, hsub1, bind_ok]
      rw [ha_index_usize_eq start s (by simp; omega), bind_ok]
      rw [hd_eq, bind_ok]
      rw [ha_index_mut_usize_eq steps s (by simp; omega), bind_ok_pair]
    · exact hrun

private theorem wots_checksum_eq_vcvio (digits : List ℕ) :
    (digits.map (fun d => 15 - d)).sum = WotsChecksum.wotsChecksumValue 16 digits := by
  unfold WotsChecksum.wotsChecksumValue
  induction digits with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rfl

private theorem u16_to_be_bytes_eq_toByte (x : U16) :
    (core.num.U16.to_be_bytes x).val.map u8ToByte =
      SLHDSA.toByte x.val 2 := by
  have h1 : ((core.num.U16.to_be_bytes x).val.map u8ToByte).length = 2 := by
    simp [(core.num.U16.to_be_bytes x).property]
  have h2 : (SLHDSA.toByte x.val 2).length = 2 := by
    simp [SLHDSA.toByte_length]
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hi_lt : i < 2 := by omega
  unfold core.num.U16.to_be_bytes SLHDSA.toByte VCVio.Algorithms.Encoding.natToBytesBE u8ToByte
  have hbe : x.bv.toBEBytes = [((x.bv >>> 8).setWidth 8).setWidth 8, x.bv.setWidth 8] := by
    unfold BitVec.toBEBytes BitVec.toLEBytes
    simp [BitVec.toLEBytes]
  have hrange2 : List.range 2 = [0, 1] := rfl
  simp only [Array.from_val, hbe, hrange2, List.map_cons, List.map_nil]
  have hx : x.val < 65536 := by scalar_tac
  interval_cases i
  · apply UInt8.toNat_inj.mp
    simp [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, UScalar.bv_toNat]
  · apply UInt8.toNat_inj.mp
    simp [BitVec.toNat_setWidth, UScalar.bv_toNat]

/-- Extracted `wots_pk_from_sig.default` never panics and computes `SLHDSA.wotsPkFromSig`
at `approvedPrimitives .SLHDSA_SHAKE_128s`. -/
private theorem chain_adrs_irrel (pk : prims128s.PkSeed)
    (a1 a2 : Adrs) (x : prims128s.Y) (i s1 s2 : Nat)
    (hs : s1 = s2)
    (h1 : a1.layer = a2.layer) (h2 : a1.tree = a2.tree) (h3 : a1.type = a2.type)
    (h4 : a1.word1 = a2.word1) (h5 : a1.word2 = a2.word2) :
    SLHDSA.chain prims128s pk a1 x i s1 =
    SLHDSA.chain prims128s pk a2 x i s2 := by
  subst hs
  induction s1 generalizing x i with
  | zero => rfl
  | succ s ih =>
    rw [chain_split_first, chain_split_first]
    have ha_eq : a1.setHashAddress i = a2.setHashAddress i := by
      cases a1; cases a2; simp only [Adrs.setHashAddress] at h1 h2 h3 h4 h5 ⊢
      congr
    rw [ha_eq]
    exact ih _ _

theorem wots_pk_from_sig_refines_vcvio
    (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht)
    (sig : slh_dsa.wots.WotsSig)
    (m : Array Std.U8 16#usize)
    (adrs : slh_dsa.address.WotsHash) (vAdrs : Adrs)
    (hlayer : adrs.layer_adrs.val.val = vAdrs.layer)
    (htree_hi : adrs.tree_adrs_high.val = 0#u32)
    (htree_lo : adrs.tree_adrs_low.val.val = vAdrs.tree)
    (htype : adrs.type_const.val.val = 0)
    (hvtype : vAdrs.type = 0)
    (hkp : adrs.key_pair_adrs.val.val = vAdrs.word1)
    (hha : adrs.hash_adrs.val.val = vAdrs.word3) :
    ∃ out : Array Std.U8 16#usize,
      slh_dsa.wots.WotsParams.wots_pk_from_sig.default ht sig m adrs = ok out ∧
      arrayToBytes out =
        SLHDSA.wotsPkFromSig prims128s (toVcvioWots sig) (arrayToBytes m)
          (arrayToBytes pk_seed) vAdrs := by
  unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default
    Aeneas.Std.Mono.ha_as_slice Aeneas.Std.Mono.range_into_iter
    Aeneas.Std.Mono.ha_default
  rw [bind_ok]
  rcases base_2b_1_refines_vcvio m.to_slice
    (by simp [Array.to_slice, m.property]) with ⟨msg, hmsg_eq, hmsg_map⟩
  rw [hmsg_eq, bind_ok]
  have h32 : typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE = 32#usize := by
    unfold typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have h3 : slh_dsa.wots.CK_LEN = 3#usize := by unfold slh_dsa.wots.CK_LEN; rfl
  have h35 : typenum.uint.UInt_23.Insts.TypenumMarker_traitsUnsigned.USIZE = 35#usize := by
    unfold typenum.uint.UInt_23.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  rw [h32, h3, h35, bind_ok]
  have hmsg_digits : msg.val.map (fun u => u.val) =
      wotsMsgDigitsCore prims128s.core (arrayToBytes m) := by
    rw [hmsg_map]
    unfold wotsMsgDigitsCore
    have hm_bytes : (prims128s.core.yToBytes (arrayToBytes m)).toList =
        m.val.map u8ToByte := by
      rfl
    rw [hm_bytes]
    simp [Array.to_slice, p128s, FipsParameterSet.params, Params.len1]
  have hmsg_lt : ∀ i (hi : i < 32), (msg.val[i]'(by rw [msg.property]; simp; exact hi)).val < 16 := by
    intro i hi
    have hmem : (msg.val[i]'(by rw [msg.property]; simp; exact hi)).val ∈
        wotsMsgDigitsCore prims128s.core (arrayToBytes m) := by
      rw [← hmsg_digits]; exact List.mem_map_of_mem (List.getElem_mem _)
    simpa [p128s, FipsParameterSet.params, Params.w] using
      wotsMsgDigitsCore_mem_lt prims128s.core (arrayToBytes m) _ hmem
  obtain ⟨csum, hcsum_eq, hcsum_val⟩ :=
    wots_loop0_spec msg hmsg_lt 32 0#usize 0#u16 (by simp) (by simp)
  rw [hcsum_eq, bind_ok]
  have hcsum_vcvio : csum.val =
      WotsChecksum.wotsChecksumValue 16 (wotsMsgDigitsCore prims128s.core (arrayToBytes m)) := by
    rw [hcsum_val, show (0#u16 : U16).val = 0 from rfl, Nat.zero_add,
      show (0#usize : Usize).val = 0 from rfl, List.drop_zero, ← wots_checksum_eq_vcvio,
      ← hmsg_digits, List.map_map]
    rfl
  have hcsum_le : csum.val ≤ 480 := by
    rw [hcsum_vcvio]
    have h := WotsChecksum.wotsChecksumValue_le
      (wotsMsgDigitsCore_length prims128s.core (arrayToBytes m))
      (wotsMsgDigitsCore_mem_lt prims128s.core (arrayToBytes m))
    simpa [p128s, FipsParameterSet.params, Params.w, Params.len1] using h
  obtain ⟨csum1, hcsum1_eq, hcsum1_val⟩ :=
    of_wp (e := csum <<< 4#i32) (P := fun u : U16 => u.val = csum.val <<< 4) (by
      step as ⟨u, hu⟩
      rw [hu]
      have hlt65536 : csum.val <<< 4 < 65536 := by rw [Nat.shiftLeft_eq]; omega
      simp [U16.size, U16.numBits, Nat.mod_eq_of_lt hlt65536])
  rw [hcsum1_eq, bind_ok]
  simp only [lift, bind_ok]
  set csum_bytes := core.num.U16.to_be_bytes csum1
  obtain ⟨csum_chunks, hcc_eq, hcc_map⟩ :=
    base_2b_2_refines_vcvio (Array.to_slice csum_bytes)
      (by simp [Array.to_slice, csum_bytes.property])
  rw [hcc_eq, bind_ok]
  have hcc_vcvio : csum_chunks.val.map (fun u => u.val) =
      WotsEncoding.checksumDigits p128s
        (wotsMsgDigitsCore prims128s.core (arrayToBytes m)) := by
    rw [hcc_map]
    unfold WotsEncoding.checksumDigits WotsEncoding.checksumBytes
      WotsEncoding.shiftedChecksumValue WotsEncoding.checksumShift
      WotsEncoding.checksumByteLength WotsEncoding.checksumBitLength
    have hbytes : (Array.to_slice csum_bytes).val.map u8ToByte =
        SLHDSA.toByte csum1.val 2 := by
      simpa [Array.to_slice] using u16_to_be_bytes_eq_toByte csum1
    rw [hbytes, hcsum1_val, hcsum_vcvio]
    rfl
  have hstart0 : (Aeneas.Std.Mono.MonoDefault.default : Result (Array Std.U32 35#usize)) =
      ok (Array.repeat 35#usize 0#u32) := by
    simp [Aeneas.Std.Mono.MonoDefault.default, bind_ok]
  rw [hstart0, bind_ok]
  set start0 : Array Std.U32 35#usize := Array.repeat 35#usize 0#u32
  obtain ⟨start1, hstart1_eq, hstart1_spec⟩ :=
    wots_loop1_spec msg 32 0#usize start0 (by simp) (fun i hi => by simp at hi)
  rw [hstart1_eq, bind_ok]
  obtain ⟨start2, hstart2_eq, hstart2_keep, hstart2_hi⟩ :=
    wots_loop2_spec csum_chunks 3 0#usize start1 (by simp) (fun i hi => by simp at hi)
  rw [hstart2_eq, bind_ok]
  have hstart2_vcvio : ∀ i (hi : i < 35),
      (start2.val[i]'(by rw [start2.property]; simp; exact hi)).val =
        chainStepsCore prims128s.core (arrayToBytes m) i := by
    intro i hi
    unfold chainStepsCore chainLengthsCore WotsEncoding.fullDigits
    rw [List.getD_eq_getElem?_getD]
    by_cases hlt32 : i < 32
    · rw [hstart2_keep i hlt32, hstart1_spec i hlt32]
      have hlen1 : (wotsMsgDigitsCore prims128s.core (arrayToBytes m)).length = 32 := by
        simpa [p128s, FipsParameterSet.params, Params.len1] using
          wotsMsgDigitsCore_length prims128s.core (arrayToBytes m)
      rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some]
      have := congrArg (fun l => l[i]?) hmsg_digits
      simp [msg.property, hlt32, hlen1] at this
      exact this
    · have hi' : i - 32 < 3 := by omega
      have heq : 32 + (i - 32) = i := by omega
      have h32_i := hstart2_hi (i - 32) hi'
      simp only [heq] at h32_i
      rw [h32_i]
      have hlen1 : (wotsMsgDigitsCore prims128s.core (arrayToBytes m)).length = 32 := by
        simpa [p128s, FipsParameterSet.params, Params.len1] using
          wotsMsgDigitsCore_length prims128s.core (arrayToBytes m)
      have hlen2 : (WotsEncoding.checksumDigits p128s
          (wotsMsgDigitsCore prims128s.core (arrayToBytes m))).length = 3 := by
        simp [WotsEncoding.checksumDigits, base2b_length, p128s, FipsParameterSet.params]
        rfl
      rw [List.getElem?_append_right (by omega), hlen1, List.getElem?_eq_getElem (by omega)]
      simp only [Option.getD_some]
      have := congrArg (fun l => l[i - 32]?) hcc_vcvio
      simp [csum_chunks.property, hi', hlen2] at this
      exact this
  have hstart2_lt : ∀ i (hi : i < 35),
      (start2.val[i]'(by rw [start2.property]; simp; exact hi)).val < 16 := by
    intro i hi
    rw [hstart2_vcvio i hi]
    simpa [p128s, FipsParameterSet.params, Params.w] using
      chainStepsCore_lt prims128s.core (arrayToBytes m) i
  obtain ⟨steps, hsteps_eq, hsteps_spec⟩ :=
    wots_loop3_spec start2 hstart2_lt 35 0#usize start0 (by simp) (fun i hi => by simp at hi)
  rw [hsteps_eq, bind_ok]
  rw [ha_clone_wots_sig, bind_ok]
  unfold Aeneas.Std.Mono.ha_as_mut_slice Array.to_slice_mut
  rw [bind_ok_pair]
  obtain ⟨s5, hs5_eq, hs5_len, hs5_spec⟩ :=
    f_chains_refines_vcvio pk_seed ht hinv adrs vAdrs ()
      sig.to_slice start2.to_slice steps.to_slice
      (by simp [Array.to_slice, sig.property, start2.property])
      (by simp [Array.to_slice, sig.property, steps.property])
      (by simp [Array.to_slice, sig.property])
      (fun j hj => by
        have hj35 : j < 35 := by simp [Array.to_slice, sig.property] at hj; exact hj
        have hs := hstart2_lt j hj35
        have hp := hsteps_spec j hj35
        simp only [Array.to_slice, Slice.from_val]
        omega)
      hlayer htree_hi htree_lo (by simpa [hvtype] using htype) hkp hha
  rw [hs5_eq, bind_ok]
  have hs5_len35 : s5.val.length = 35 := by
    rw [hs5_len]; simp [Array.to_slice, sig.property]
  set tmp1 : Array (Array Std.U8 16#usize) 35#usize := Array.from s5.val (by simp [hs5_len35])
  have hwp : slh_dsa.address.WotsHash.pk_adrs adrs =
      ok { layer_adrs := adrs.layer_adrs, tree_adrs_high := adrs.tree_adrs_high,
           tree_adrs_low := adrs.tree_adrs_low, type_const := ⟨1#u32⟩,
           key_pair_adrs := adrs.key_pair_adrs, padding := ⟨0#u64⟩ } := by
    unfold slh_dsa.address.WotsHash.pk_adrs Aeneas.Std.Mono.into
      slh_dsa.address.WotsPk.Insts.Slh_dsaAddressAddress.TYPE_CONST
    simp [Aeneas.Std.Mono.MonoFrom.fromVal, bind_ok]
  rw [hwp, bind_ok]
  have hback : sig.from_slice s5 = tmp1 := by
    unfold Array.from_slice
    simp [tmp1, hs5_len35]
  rw [hback]
  have hadrs_wp : ∀ s, zerocopy.IntoBytes.as_bytes_2.default
      { layer_adrs := adrs.layer_adrs, tree_adrs_high := adrs.tree_adrs_high,
        tree_adrs_low := adrs.tree_adrs_low, type_const := ⟨1#u32⟩,
        key_pair_adrs := adrs.key_pair_adrs, padding := ⟨0#u64⟩ } = ok s →
      listU8ToByteArray s.val = shakeAddress (wotsPkAdrs vAdrs) := by
    apply adrs_wots_pk_refines_vcvio
    · simpa [wotsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress] using hlayer
    · exact htree_hi
    · simpa [wotsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress] using htree_lo
    · simp [wotsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, AddrType.toCode]
    · simpa [wotsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, Adrs.getKeyPairAddress] using hkp
    · rfl
    · simp [wotsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress]
    · simp [wotsPkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress]
  obtain ⟨out, hout_eq, hout_spec⟩ :=
    t_1_refines_vcvio pk_seed ht hinv _ tmp1 (wotsPkAdrs vAdrs) hadrs_wp
  refine ⟨out, hout_eq, ?_⟩
  refine hout_spec.trans ?_
  have hspec := wotsPkFromSig_eq_tl prims128s (toVcvioWots sig) (arrayToBytes m) (arrayToBytes pk_seed) vAdrs
  have htops := wotsPkFromSigTops_eq_ofFn prims128s (toVcvioWots sig) (arrayToBytes m) (arrayToBytes pk_seed) vAdrs
  rw [hspec, htops]
  change shakeTl (arrayToBytes pk_seed) (wotsPkAdrs vAdrs) (tmp1.val.map arrayToBytes) =
    shakeTl (arrayToBytes pk_seed) (wotsPkAdrs vAdrs) _
  apply congrArg (shakeTl (arrayToBytes pk_seed) (wotsPkAdrs vAdrs))
  apply List.ext_getElem
  · exact Eq.trans (by rw [List.length_map, tmp1.property]; rfl) Vector.length_toList.symm
  · intro j hj1 hj2
    have hj35 : j < 35 := by simp [tmp1.property] at hj1; exact hj1
    rw [List.getElem_map]
    refine Eq.trans ?_ (Eq.trans (Vector.getElem_toList ..) (Vector.getElem_ofFn ..)).symm
    dsimp only
    have hsp := hs5_spec j (by simp [Array.to_slice, sig.property]; exact hj35)
    have ht_j : tmp1.val[j]'(by rw [tmp1.property]; simp; exact hj35) = s5.val[j]'(by omega) := by
      simp [tmp1]
    rw [ht_j, hsp]
    have hst_j := hstart2_vcvio j hj35
    have hstep_j := hsteps_spec j hj35
    have hsig_j : (toVcvioWots sig)[j]'(by exact hj35) =
        arrayToBytes (sig.val[j]'(by rw [sig.property]; simp; exact hj35)) :=
      Vector.getElem_ofFn ..
    simp only [Array.to_slice, Slice.from_val]
    rw [hst_j, hstep_j, hst_j, ← hsig_j]
    exact chain_adrs_irrel (arrayToBytes pk_seed) _ _ _ _ _ _
      (by simp [p128s, FipsParameterSet.params, Params.w])
      (by simp [wotsChainAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, Adrs.setChainAddress])
      (by simp [wotsChainAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, Adrs.setChainAddress])
      (by simp [wotsChainAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, Adrs.setChainAddress,
        AddrType.toCode, hvtype])
      (by simp [wotsChainAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, Adrs.getKeyPairAddress,
        Adrs.setChainAddress])
      (by simp [wotsChainAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress, Adrs.setChainAddress])

end SlhDsaExtracted.ForsWotsSpec
