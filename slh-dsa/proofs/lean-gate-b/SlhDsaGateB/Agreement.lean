import SlhDsaGateB.CacheAndParallel

/-! Lockstep proof for the two generated hypertree loops. -/
namespace SlhDsaGateB
open Aeneas Aeneas.Std Aeneas.Std.Mono Result ControlFlow
open slh_dsa_gate_b
open slh_dsa.cache.HypertreeCacheShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0 hiding precompute
open slh_dsa.hypertree.HypertreeParams slh_dsa.xmss.XmssParams
open Sponge
set_option maxHeartbeats 1500000

private abbrev Slots := Array slh_dsa.xmss.XmssSig 7#usize
private abbrev Path := Array Block 9#usize
private abbrev loc (j : U32) (tree : U64) (leaf : U32) : slh_dsa.address.WotsHash :=
  ⟨⟨j⟩, ⟨0#u32⟩, ⟨tree⟩, ⟨0#u32⟩, ⟨leaf⟩, ⟨0#u32⟩, ⟨0#u32⟩⟩

theorem clone_addr (a : slh_dsa.address.WotsHash) :
    slh_dsa.address.WotsHash.Insts.CoreCloneClone.clone a = ok a := by
  unfold slh_dsa.address.WotsHash.Insts.CoreCloneClone.clone
  simp only [zerocopy.byteorder.U32.Insts.CoreCloneClone.clone,
    zerocopy.byteorder.U64.Insts.CoreCloneClone.clone, bind_ok]

variable (c : Calls)

/-- Local obligations at each reachable subtree. The WOTS+ signature, sibling
path and root reconstruction terminate, and any successful lookup gives the
actual path and reconstructed root. The very last root must match the key. -/
def CacheLayersValid (k : Key) (cache : Cache) : Prop :=
  ∀ ht, ShakeSuiteInv k.verifying_key.pk_seed ht →
  ∀ (j : U32) (tree : U64) (leaf : U32) (m : Block), j.val < 7 →
    tree.val < 2 ^ (9 * (6 - j.val)) → leaf.val < 512 →
    ∃ ws auth root,
      c.wots_sign ht m k.sk_seed (loc j tree leaf) = ok ws ∧
      c.xmss_auth_path ht k.sk_seed leaf (loc j tree leaf) = ok auth ∧
      xmss_pk_from_sig.default c ht leaf ⟨ws, auth⟩ m (loc j tree leaf) = ok root ∧
      (lookup_auth_and_root cache (UScalar.cast .Usize j) tree leaf = ok none ∨
        (lookup_auth_and_root cache (UScalar.cast .Usize j) tree leaf = ok (some (auth, root)) ∧
          (j.val = 6 → root = k.verifying_key.pk_root)))

private theorem read_back (xs : Slots) (i : Usize) (hi : i.val < 7) (x : slh_dsa.xmss.XmssSig) :
    ha_index_usize (xs.set i x) i = ok x := by
  unfold ha_index_usize
  rw [array_index_ok _ _ hi]
  simp only [Std.Array.set, Array.from_val, List.getElem_set_self]

private theorem sign_at (ht : slh_dsa.hashes.shake.Shake) (sk m : Block)
    (j : U32) (tree : U64) (leaf : U32) (ws : slh_dsa.wots.WotsSig) (auth : Path)
    (hw : c.wots_sign ht m sk (loc j tree leaf) = ok ws)
    (ha : c.xmss_auth_path ht sk leaf (loc j tree leaf) = ok auth) (p : U32) :
    xmss_sign.default c ht m sk leaf (loc j tree p) = ok ⟨ws, auth⟩ := by
  unfold xmss_sign.default
  rw [clone_addr, bind_ok, zerocopy.byteorder.U32BigEndian.set, bind_ok]
  apply bind_step hw
  rw [ha, bind_ok]

private theorem recover_at (ht : slh_dsa.hashes.shake.Shake) (m : Block)
    (j : U32) (tree : U64) (leaf p : U32) (sig : slh_dsa.xmss.XmssSig) :
    xmss_pk_from_sig.default c ht leaf sig m (loc j tree p) =
      xmss_pk_from_sig.default c ht leaf sig m (loc j tree leaf) := by
  unfold xmss_pk_from_sig.default
  simp only [clone_addr, bind_ok, zerocopy.byteorder.U32BigEndian.set]

private theorem cast_value (j : U32) : (UScalar.cast .Usize j).val = j.val := by scalar_tac

private theorem cast_back (j : U32) :
    U32.Insts.CoreConvertTryFromUsize.try_from (UScalar.cast .Usize j) = ok (.Ok j) := by
  unfold U32.Insts.CoreConvertTryFromUsize.try_from
  rw [cast_value, ite_eq_left (by scalar_tac)]
  congr 2
  exact UScalar.eq_of_val_eq (Nat.mod_eq_of_lt j.hBounds)

private theorem upper_indices (tree : U64) :
    ∃ (t : U64) (l : U32),
      tree >>> 9#u64 = ok t ∧
      U64.Insts.CoreConvertTryIntoU32.try_into (tree &&& 511#u64) = ok (.Ok l) ∧
      t.val = tree.val / 512 ∧ l.val < 512 := by
  obtain ⟨t, ht, htv⟩ := of_wp (e := tree >>> 9#u64) (P := fun t => t.val = tree.val / 512) (by step; omega)
  have he : (tree &&& 511#u64).val = tree.val % 512 := by
    have hand : (tree &&& 511#u64).val = tree.val &&& (511#u64).val := by
      cases tree; exact BitVec.toNat_and _ _
    rw [hand]
    exact Nat.and_two_pow_sub_one_eq_mod tree.val 9
  unfold U64.Insts.CoreConvertTryIntoU32.try_into
  rw [he, ite_eq_left (show tree.val % 512 ≤ UScalar.max .U32 by scalar_tac)]
  refine ⟨t, _, ht, rfl, htv, ?_⟩
  change (BitVec.ofNat 32 (tree.val % 512)).toNat < 512
  rw [BitVec.toNat_ofNat]; omega

private theorem next_layer (j : U32) (hj : j.val < 7) :
    ∃ j' : U32, j + 1#u32 = ok j' ∧ j'.val = j.val + 1 ∧
      UScalar.cast .Usize j + 1#usize = ok (UScalar.cast .Usize j') := by
  obtain ⟨j', ha, h⟩ := of_wp (e := j + 1#u32) (P := fun y => y.val = j.val + 1) (by step; omega)
  obtain ⟨i, hi, hv⟩ := of_wp (e := UScalar.cast .Usize j + 1#usize)
    (P := fun y => y.val = j.val + 1) (by step as ⟨y, hy⟩; rw [cast_value] at hy; omega)
  refine ⟨j', ha, h, ?_⟩
  rw [hi]; congr 1
  apply UScalar.eq_of_val_eq; rw [cast_value]; omega

private theorem level_const :
    typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.U32 = 7#u32 := by
  unfold typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.U32; rfl

private theorem h_const :
    typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U32 = 9#u32 := by
  unfold typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U32; rfl

private theorem h64_const :
    typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U64 = 9#u64 := by
  unfold typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U64; rfl

private theorem len_const :
    typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.USIZE = 7#usize := by
  unfold typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl

private theorem shift : (1#u64 <<< 9#u32 : Result U64) = ok 512#u64 := by
  obtain ⟨x, hx, hv⟩ := of_wp (e := 1#u64 <<< 9#u32)
    (P := fun x => x.val = 512) (by step as ⟨u, hu⟩; rw [hu]; simp [U64.size, U64.numBits])
  rw [hx]; congr 1; exact UScalar.eq_of_val_eq hv

private theorem minus : (512#u64 - 1#u64 : Result U64) = ok 511#u64 := by rfl
private theorem minus7 : (7#u32 - 1#u32 : Result U32) = ok 6#u32 := by rfl

private theorem upper_lockstep (k : Key) (cache : Cache) (valid : CacheLayersValid c k cache)
    (ht : slh_dsa.hashes.shake.Shake) (hinv : ShakeSuiteInv k.verifying_key.pk_seed ht)
    (rem : Nat) (j prev : U32) (tree : U64) (leaf : U32) (sig : Slots) (m mc : Block)
    (hj : j.val + rem = 7) (hpos : 0 < j.val) (htree : tree.val < 2 ^ (9 * rem))
    (hm : j.val < 7 → m = mc) :
    ∃ out, ht_sign.default_loop c ⟨j, 7#u32⟩ ht k.sk_seed tree leaf
        ⟨prev⟩ ⟨0#u32⟩ ⟨tree⟩ ⟨0#u32⟩ ⟨0#u32⟩ ⟨0#u32⟩ ⟨0#u32⟩ sig m = ok out ∧
      ht_sign_with_cache.default_loop c ⟨UScalar.cast .Usize j, 7#usize⟩ ht k.sk_seed tree leaf
        k.verifying_key.pk_root cache (loc prev tree leaf) sig mc =
      ht_sign_with_cache.default_loop c ⟨7#usize, 7#usize⟩ ht k.sk_seed 0#u64 0#u32
        k.verifying_key.pk_root cache topAddress out k.sk_seed := by
  induction rem generalizing j prev tree leaf sig m mc with
  | zero =>
    refine ⟨sig, ?_, ?_⟩
    · unfold ht_sign.default_loop
      apply loop_step_done
      dsimp only
      unfold ht_sign.default_loop.body range_next_u32
      rw [ite_eq_right (show ¬j < 7#u32 by scalar_tac), bind_ok_pair]
    · have hx : UScalar.cast .Usize j = 7#usize := by apply UScalar.eq_of_val_eq; rw [cast_value]; exact hj
      rw [hx]
      unfold ht_sign_with_cache.default_loop
      rw [loop.eq_1]
      conv_rhs => rw [loop.eq_1]
      simp only [ht_sign_with_cache.default_loop.body, range_next_usize_ge _ _ (by exact le_rfl),
        Aeneas.Std.uncurry, bind_ok]
  | succ rem ih =>
    have hj7 : j.val < 7 := by omega
    specialize hm hj7
    subst mc
    obtain ⟨j', hj', hjv, hcast⟩ := next_layer j hj7
    obtain ⟨t, l, hshr, htry, htv, hl⟩ := upper_indices tree
    have htb : t.val < 2 ^ (9 * rem) := by
      rw [htv, Nat.div_lt_iff_lt_mul (by decide)]
      rw [Nat.mul_succ, Nat.pow_add] at htree
      exact htree
    obtain ⟨ws, auth, root, hw, ha, hp, hc⟩ :=
      valid ht hinv j t l m hj7 (by rw [show 6 - j.val = rem by omega]; exact htb) hl
    let xs : slh_dsa.xmss.XmssSig := ⟨ws, auth⟩
    let i := UScalar.cast .Usize j
    let i' := UScalar.cast .Usize j'
    let sig' := sig.set i xs
    have hil : i.val < 7 := by rw [show i.val = j.val from cast_value _]; omega
    have hgt : i > 0#usize := by change 0 < i.val; rw [show i.val = j.val from cast_value _]; omega
    have hn : range_next_u32 ⟨j, 7#u32⟩ = ok (some j, ⟨j', 7#u32⟩) := by
      unfold range_next_u32; rw [ite_eq_left (show j < 7#u32 from hj7), hj', bind_ok]
    have hn' : range_next_usize ⟨i, 7#usize⟩ = ok (some i, ⟨i', 7#usize⟩) := by
      unfold range_next_usize; rw [ite_eq_left (show i < 7#usize from hil), hcast, bind_ok]
    have he := sign_at c ht k.sk_seed m j t l ws auth hw ha 0#u32
    have he' := sign_at c ht k.sk_seed m j t l ws auth hw ha l
    have hp' : xmss_pk_from_sig.default c ht l xs m (loc j t 0#u32) = ok root := by
      rw [recover_at]; exact hp
    have htne : (j != 6#u32) = decide (j.val ≠ 6) := by apply Bool.eq_iff_iff.mpr; simp [bne_iff_ne]
    have hplain :
        ht_sign.default_loop.body c ht k.sk_seed ⟨0#u32⟩ ⟨0#u32⟩ ⟨0#u32⟩ ⟨0#u32⟩ ⟨0#u32⟩
          ⟨j, 7#u32⟩ tree leaf ⟨prev⟩ ⟨tree⟩ sig m =
        ok (cont (⟨j',7#u32⟩,t,l,⟨j⟩,⟨t⟩,sig', if j.val = 6 then m else root)) := by
      simp only [ht_sign.default_loop.body, hn, Aeneas.Std.uncurry, bind_ok, h_const, h64_const, level_const,
        shift, minus, lift, htry, result_expect, hshr, zerocopy.byteorder.U32BigEndian.set,
        zerocopy.byteorder.U64BigEndian.set]
      apply bind_step he
      simp only [ha_index_mut_usize, bind_ok, array_index_mut_ok sig (UScalar.cast .Usize j) hil, Aeneas.Std.uncurry, minus7, htne]
      by_cases hj6 : j.val = 6
      · simp only [hj6, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
      · simp only [hj6, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        rw [read_back _ _ hil, bind_ok]
        apply bind_step hp'
        rfl
    have hi7 : i' = 7#usize ↔ j.val = 6 := by
      have hv : i'.val = j.val + 1 := (cast_value j').trans hjv
      constructor
      · intro h; rw [h] at hv; simp at hv; omega
      · intro h; apply UScalar.eq_of_val_eq; rw [hv, h]; rfl
    have hcache :
        ∃ z, (j.val ≠ 6 → z = root) ∧
          ht_sign_with_cache.default_loop.body c ht k.sk_seed k.verifying_key.pk_root cache
            ⟨i,7#usize⟩ tree leaf (loc prev tree leaf) sig m =
          ok (cont (⟨i',7#usize⟩, t, l, loc j t l, sig', z)) := by
      have hcb : U32.Insts.CoreConvertTryFromUsize.try_from i = ok (.Ok j) := cast_back j
      have hinc : i + 1#usize = ok i' := hcast
      simp only [ht_sign_with_cache.default_loop.body, hn', Aeneas.Std.uncurry, bind_ok, hgt, ↓reduceIte,
        h_const, h64_const, len_const, shift, minus, lift, htry, result_expect, hshr, hcb,
        zerocopy.byteorder.U32BigEndian.set, zerocopy.byteorder.U64BigEndian.set, hinc]
      rcases hc with hc | ⟨hc,hroot⟩
      · refine ⟨if j.val = 6 then m else root, fun hn => ite_eq_right hn, ?_⟩
        rw [hc, bind_ok]
        apply bind_step he'
        simp only [hi7, ha_index_mut_usize, array_index_mut_ok sig i hil, bind_ok, Aeneas.Std.uncurry]
        by_cases hj6 : j.val = 6
        · simp only [hj6, ↓reduceIte]; rfl
        · simp only [hj6, ↓reduceIte]
          apply bind_step hp
          rfl
      · refine ⟨root, fun _ => rfl, ?_⟩
        rw [hc, bind_ok]
        apply bind_step hw
        apply bind_step hp
        simp only [ne_bytes, ne_eq, not_true_eq_false, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte,
          ha_index_mut_usize, array_index_mut_ok sig i hil, Aeneas.Std.uncurry, hi7]
        by_cases hj6 : j.val = 6
        · specialize hroot hj6
          simp only [hj6, hroot, ↓reduceIte, not_true_eq_false, decide_false, Bool.false_eq_true]
          rfl
        · simp only [hj6, ↓reduceIte]; rfl
    obtain ⟨z, hz, hcache⟩ := hcache
    obtain ⟨out, hpout, hcout⟩ := ih j' j t l sig' (if j.val = 6 then m else root) z
      (by omega) (by omega) htb (fun h => by rw [ite_eq_right (by omega), hz (by omega)])
    refine ⟨out, ?_, ?_⟩
    · unfold ht_sign.default_loop
      apply loop_step_cont (a' := (⟨j',7#u32⟩,t,l,⟨j⟩,⟨t⟩,sig', if j.val = 6 then m else root))
      · exact hplain
      · exact hpout
    · rw [ht_sign_with_cache.default_loop, loop.eq_1]
      apply bind_step hcache
      exact hcout

/-- The two actual hypertree loops agree given only per-subtree data.
The hypothesis does not mention either hypertree routine or the public signer. -/
theorem hypertree_agreement (k : Key) (cache : Cache) (valid : CacheLayersValid c k cache) :
    HypertreeAgreement c k cache := by
  intro ht hinv m tree leaf bounds
  unfold ht_sign_with_cache.default layers
  rw [bind_ok]
  split
  · rfl
  obtain ⟨ws, auth, root, hw, ha, hp, hc⟩ :=
    valid ht hinv 0#u32 tree leaf m (by decide) bounds.1 bounds.2
  let xs : slh_dsa.xmss.XmssSig := ⟨ws, auth⟩
  let blank : Block := Array.repeat 16#usize 0#u8
  let sig : Slots := Array.repeat 7#usize ⟨Array.repeat 35#usize blank, Array.repeat 9#usize blank⟩
  let sig' := sig.set 0#usize xs
  have hd : slh_dsa.address.WotsHash.Insts.CoreDefaultDefault.default =
      ok (loc 0#u32 0#u64 0#u32) := by
    unfold slh_dsa.address.WotsHash.Insts.CoreDefaultDefault.default
    simp only [into, MonoFrom.fromVal, bind_ok]
  have hs : (ha_default : Result Slots) = ok sig := by
    simp only [ha_default, MonoDefault.default, bind_ok, sig, blank]
  have he := sign_at c ht k.sk_seed m 0#u32 tree leaf ws auth hw ha 0#u32
  have he' := sign_at c ht k.sk_seed m 0#u32 tree leaf ws auth hw ha leaf
  have hp' : xmss_pk_from_sig.default c ht leaf xs m (loc 0#u32 tree 0#u32) = ok root := by
    rw [recover_at]; exact hp
  have hu : (0#usize + 1#usize : Result Usize) = ok 1#usize := by
    obtain ⟨v, hv, hvu⟩ := of_wp (e := 0#usize + 1#usize) (P := fun v => v.val = 1) (by step; omega)
    rw [hv]; congr 1; exact UScalar.eq_of_val_eq hvu
  have hz : UScalar.cast .Usize 0#u32 = 0#usize := UScalar.eq_of_val_eq (cast_value 0#u32)
  have hone : UScalar.cast .Usize 1#u32 = 1#usize := UScalar.eq_of_val_eq (cast_value 1#u32)
  rw [hz] at hc
  have hcstep :
      ht_sign_with_cache.default_loop.body c ht k.sk_seed k.verifying_key.pk_root cache
        ⟨0#usize,7#usize⟩ tree leaf (loc 0#u32 0#u64 0#u32) sig m =
      ok (cont (⟨1#usize,7#usize⟩, tree, leaf, loc 0#u32 tree leaf, sig', root)) := by
    have cb := cast_back 0#u32
    rw [hz] at cb
    simp only [ht_sign_with_cache.default_loop.body, range_next_usize,
      show 0#usize < 7#usize by decide, show ¬0#usize > 0#usize by decide, hu, Aeneas.Std.uncurry,
      bind_ok, ↓reduceIte, cb, result_expect, len_const, show (1#usize) ≠ 7#usize by decide,
      zerocopy.byteorder.U32BigEndian.set, zerocopy.byteorder.U64BigEndian.set]
    rcases hc with hc | ⟨hc,_⟩
    · rw [hc, bind_ok]
      apply bind_step he'
      apply bind_step hp
      rw [ha_index_mut_usize, array_index_mut_ok _ _ (by decide), bind_ok_pair]
    · rw [hc, bind_ok]
      apply bind_step hw
      apply bind_step hp
      simp only [ne_bytes, ne_eq, not_true_eq_false, decide_false, bind_ok, Bool.false_eq_true, ↓reduceIte,
        ha_index_mut_usize, array_index_mut_ok sig 0#usize (by decide), Aeneas.Std.uncurry]
      rfl
  obtain ⟨out, hpout, hcout⟩ := upper_lockstep c k cache valid ht hinv 6 1#u32 0#u32 tree leaf sig' root root
    rfl (by decide) bounds.1 (fun _ => rfl)
  rw [hone] at hcout
  have hfirst :
      ht_sign_with_cache.default_loop c ⟨0#usize,7#usize⟩ ht k.sk_seed tree leaf
        k.verifying_key.pk_root cache (loc 0#u32 0#u64 0#u32) sig m =
      ht_sign_with_cache.default_loop c ⟨7#usize,7#usize⟩ ht k.sk_seed 0#u64 0#u32
        k.verifying_key.pk_root cache topAddress out k.sk_seed := by
    rw [ht_sign_with_cache.default_loop, loop.eq_1]
    apply bind_step hcstep
    exact hcout
  have hsign : xmss_sign.default c ht m k.sk_seed leaf
      { loc 0#u32 0#u64 0#u32 with tree_adrs_low := ⟨tree⟩ } = ok xs := he
  have hpk : xmss_pk_from_sig.default c ht leaf xs m
      { loc 0#u32 0#u64 0#u32 with tree_adrs_low := ⟨tree⟩ } = ok root := hp'
  simp only [hd, hs, ha_clone_u8, range_into_iter, len_const, bind_ok, hfirst]
  rw [ht_sign_with_cache.default_loop, loop.eq_1]
  simp only [ht_sign_with_cache.default_loop.body, range_next_usize_ge _ _ (by exact le_rfl),
    Aeneas.Std.uncurry, bind_ok]
  unfold ht_sign.default
  simp only [hd, zerocopy.byteorder.U64BigEndian.set, hs, bind_ok, hsign, ha_index_mut_usize,
    array_index_mut_ok sig 0#usize (by decide), Aeneas.Std.uncurry, read_back sig 0#usize (by decide),
    hpk, range_into_iter, level_const]
  rw [hpout, bind_ok]
  simp

theorem cached_sign_eq_plain (k : Key) (layers : Usize) (cache : Cache)
    (hp : precompute c k layers = ok cache) (hv : CacheLayersValid c k cache)
    (m ctx : Buf) (r : Option Block) :
    sign_cached c k m ctx (r.map Array.to_slice) cache =
      slh_dsa_gate_b.sign c k m ctx (r.map Array.to_slice) :=
  cached_sign_eq_plain_of_agreement c k layers cache hp (hypertree_agreement c k cache hv) m ctx r

theorem cached_sign_refines_fips (h : SignComponents c) (k : Key) (layers : Usize)
    (cache : Cache) (hp : precompute c k layers = ok cache) (ha : CacheLayersValid c k cache)
    (m ctx : Buf) (r : Option Block) :
    (do let res ← sign_cached c k m ctx (r.map Array.to_slice) cache; ok (observed res)) =
      ok (Spec.Fips205.sign Spec.Fips205.shake_128s (Spec.Fips205.encodeSk (secret k))
        (sliceBytes m) (sliceBytes ctx) (bytes (r.getD k.verifying_key.pk_seed))) := by
  rw [cached_sign_eq_plain c k layers cache hp ha]
  exact sign_refines_fips c h k m ctx r

end SlhDsaGateB
