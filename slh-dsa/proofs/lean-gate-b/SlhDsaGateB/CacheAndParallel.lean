import SlhDsaGateB.RefinesFips

/-! Cache precomputation, validation and dispatch. No Rayon model is supplied. -/
namespace SlhDsaGateB
open Aeneas Aeneas.Std Aeneas.Std.Mono Result
open slh_dsa_gate_b
open slh_dsa.signing_key.SigningKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open slh_dsa.cache.HypertreeCacheShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0 hiding precompute

private theorem eqList_u8 (l1 l2 : List Std.U8) :
    Aeneas.Std.Mono.eqList Aeneas.Std.Mono.MonoPartialEq.eq l1 l2 = ok (decide (l1 = l2)) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 <;> simp [Aeneas.Std.Mono.eqList]
  | cons x xs ih =>
    cases l2 with
    | nil => simp [Aeneas.Std.Mono.eqList]
    | cons y ys =>
      unfold Aeneas.Std.Mono.eqList
      have hxy : (Aeneas.Std.Mono.MonoPartialEq.eq x y : Result Bool) = ok (decide (x = y)) := by
        change ok (x == y) = ok (decide (x = y))
        by_cases h : x = y <;> simp [h]
      rw [hxy, bind_ok]
      by_cases h : x = y
      · subst h; simp [ih ys]
      · simp [h]

private theorem cloneListLen_id {T : Type} :
    ∀ (xs : List T), cloneListLen (fun x => ok x) xs = ok ⟨xs, rfl⟩
  | [] => rfl
  | x :: xs => by simp [cloneListLen, cloneListLen_id xs]

theorem ha_clone_u8 {N : Usize} (a : Array U8 N) :
    ha_clone a = ok a := by
  unfold ha_clone
  change (do let r ← cloneListLen (fun x : U8 => ok x) a.val
             ok (Array.from r.val (r.property.trans a.property))) = ok a
  rw [cloneListLen_id]
  simp

theorem ne_bytes (a b : Block) : partial_eq_ne a b = ok (decide (a ≠ b)) := by
  unfold partial_eq_ne MonoPartialEq.eq
  dsimp only [instMonoPartialEqArray]
  rw [eqList_u8, bind_ok]
  simp [Array.eq_iff]

private theorem shl_one (k : Usize) (hk : k.val ≤ 10) :
    ∃ v, (1#usize <<< k : Result Usize) = ok v ∧ v.val = 2 ^ k.val := by
  apply of_wp (e := 1#usize <<< k) (P := fun v => v.val = 2 ^ k.val)
  have hp : 2 ^ k.val ≤ 1024 := Nat.pow_le_pow_right (by decide) hk
  have hbits : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  have hlt : 1024 < 2 ^ System.Platform.numBits :=
    lt_of_lt_of_le (show 1024 < 2 ^ 32 from by decide) (Nat.pow_le_pow_right (by decide) hbits)
  step as ⟨v, hv, _⟩
  rw [hv]
  simp [Nat.shiftLeft_eq, Usize.size, Usize.numBits, Nat.mod_eq_of_lt (show 2^k.val < 2^System.Platform.numBits by omega)]

private theorem nine_plus_one : (9#usize + 1#usize : Result Usize) = ok 10#usize := by
  obtain ⟨x, h, hx⟩ := of_wp (e := 9#usize + 1#usize) (P := fun v => v.val = 10) (by step; omega)
  rw [h]; congr 1; exact UScalar.eq_of_val_eq hx

theorem cache_nodes_per_tree : nodes_per_tree = ok 1023#usize := by
  unfold nodes_per_tree typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.USIZE
  obtain ⟨x, hx, hv⟩ := shl_one 10#usize (by decide)
  rw [nine_plus_one, bind_ok, hx, bind_ok]
  have hv' : x.val = 1024 := hv
  obtain ⟨z, hz, hz'⟩ := of_wp (e := x - 1#usize) (P := fun v => v.val = 1023) (by step; omega)
  rw [hz]; congr 1; exact UScalar.eq_of_val_eq hz'

theorem cache_level_offset (h : Usize) (hh : h.val ≤ 9) :
    ∃ off, level_offset h = ok off ∧ off.val = 1024 - 2 ^ (10 - h.val) := by
  unfold level_offset typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.USIZE
  obtain ⟨x, hx, hv⟩ := shl_one 10#usize (by decide)
  rw [nine_plus_one, bind_ok, hx, bind_ok]
  have hv' : x.val = 1024 := hv
  obtain ⟨k, hk, hk'⟩ := of_wp (e := 10#usize - h) (P := fun v => v.val = 10 - h.val) (by step; omega)
  obtain ⟨y, hy, hy'⟩ := shl_one k (by omega)
  rw [hk, bind_ok, hy, bind_ok]
  have hle : 2 ^ k.val ≤ 1024 := Nat.pow_le_pow_right (by decide) (show k.val ≤ 10 by omega)
  rw [hk'] at hy' hle
  apply of_wp (e := x - y) (P := fun v => v.val = 1024 - 2 ^ (10 - h.val))
  step; omega

variable (c : Calls)

theorem cache_too_deep (k : Key) (layers : Usize) (h : 7 < layers.val) :
    precompute c k layers = fail .panic := by
  unfold precompute precompute_hypertree
    slh_dsa.cache.HypertreeCacheShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.precompute
    typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.USIZE
  rw [ite_eq_right (show ¬layers ≤ 7#usize by scalar_tac)]
  unfold core.fmt.rt.Argument.new_display core.fmt.Arguments.new core.fmt.rt.Argument core.fmt.Arguments
  rw [bind_ok, bind_ok, bind_ok]

/-- Zero layers require no batch calls and allocate no tree rows. -/
theorem precompute_zero (k : Key) :
    precompute c k 0#usize =
      ok ⟨k.verifying_key.pk_seed, k.verifying_key.pk_root, alloc.vec.Vec.new _⟩ := by
  obtain ⟨ht, hinit, _⟩ := new_from_pk_seed_spec k.verifying_key.pk_seed
  obtain ⟨x, hx, _⟩ := shl_one 9#usize (by decide)
  unfold precompute precompute_hypertree
    slh_dsa.cache.HypertreeCacheShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.precompute
    typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.USIZE
    typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.USIZE
  rw [ite_eq_left (by decide), hinit, bind_ok, hx, bind_ok, cache_nodes_per_tree, bind_ok]
  unfold range_into_iter precompute_loop0
  rw [bind_ok, loop.eq_1]
  simp [precompute_loop0.body, range_next_usize, slh_dsa.verifying_key.PkSeed.Insts.CoreCloneClone.clone,
    ha_clone_u8, Aeneas.Std.uncurry, alloc.vec.Vec.with_capacity]

private theorem return_witness {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : Aeneas.Std.bind x f = ok b) : ∃ a, f a = ok b := by
  cases x with
  | ret a => exact ⟨a, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

/-- Successful precomputation records the supplied public key, for every
requested layer count. -/
theorem precompute_binding (k : Key) (layers : Usize) (cache : Cache)
    (h : precompute c k layers = ok cache) :
    cache.pk_seed = k.verifying_key.pk_seed ∧ cache.pk_root = k.verifying_key.pk_root := by
  by_cases hd : 7 < layers.val
  · rw [cache_too_deep c k layers hd] at h
    simp at h
  unfold precompute precompute_hypertree
    slh_dsa.cache.HypertreeCacheShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.precompute
    typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.USIZE at h
  rw [ite_eq_left (show layers ≤ 7#usize by scalar_tac)] at h
  simp only [slh_dsa.verifying_key.PkSeed.Insts.CoreCloneClone.clone, ha_clone_u8, bind_ok] at h
  obtain ⟨_, h⟩ := return_witness h
  obtain ⟨_, h⟩ := return_witness h
  obtain ⟨_, h⟩ := return_witness h
  obtain ⟨_, h⟩ := return_witness h
  obtain ⟨_, h⟩ := return_witness h
  rw [← Result.ok_injective h]
  exact ⟨rfl, rfl⟩

theorem cached_context_too_long (k : Key) (m ctx : Buf) (r : Option Buf)
    (cache : Cache) (h : 255 < ctx.val.length) :
    sign_cached c k m ctx r cache = ok (.Err ()) := by
  have hn : ¬ctx.val.length ≤ U8.max := by scalar_tac
  unfold sign_cached try_sign_with_cache_and_context U8.Insts.CoreConvertTryFromUsize.try_from
  simp [hn, core.result.Result.map_err,
    try_sign_with_cache_and_context.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntError.call_once,
    core.result.Result.Insts.CoreOpsTry.branch, result_from_residual, MonoFrom.fromVal,
    signature.error.Error.new, signature.error.Error.Insts.CoreDefaultDefault.default]

theorem cached_randomizer_wrong_size (k : Key) (m ctx r : Buf) (cache : Cache)
    (h : r.val.length ≠ 16) : sign_cached c k m ctx (some r) cache = ok (.Err ()) := by
  by_cases hc : 255 < ctx.val.length
  · exact cached_context_too_long c k m ctx _ cache hc
  have hn : ctx.val.length ≤ U8.max := by scalar_tac
  have hr : (r.len != 16#usize) = true := by simp [bne_iff_ne, h]
  unfold sign_cached try_sign_with_cache_and_context U8.Insts.CoreConvertTryFromUsize.try_from
  simp [lift, hn, core.result.Result.Insts.CoreOpsTry.branch,
    try_sign_with_cache_and_context.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU8.call_once,
    typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE, hr,
    signature.error.Error.new, signature.error.Error.Insts.CoreDefaultDefault.default]

theorem cache_rejects_wrong_binding (k : Key) (m ctx : Buf) (r : Option Buf) (cache : Cache)
    (h : cache.pk_seed ≠ k.verifying_key.pk_seed ∨ cache.pk_root ≠ k.verifying_key.pk_root) :
    sign_cached c k m ctx r cache = ok (.Err ()) := by
  by_cases hc : 255 < ctx.val.length
  · exact cached_context_too_long c k m ctx r cache hc
  have hn : ctx.val.length ≤ U8.max := by scalar_tac
  unfold sign_cached try_sign_with_cache_and_context U8.Insts.CoreConvertTryFromUsize.try_from
  simp only [lift, Slice.len_val, Slice.length, bind_ok,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, ne_bytes]
  cases r <;> simp [try_sign_with_cache_and_context.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU8.call_once,
      signature.error.Error.new, signature.error.Error.Insts.CoreDefaultDefault.default]
  all_goals split_ifs <;> simp_all

/-- The equality established in Agreement.lean concerns only the two hypertree routines.
No assumption on PRF, message hash, FORS, or the signing entrypoints is needed. -/
def HypertreeAgreement (k : Key) (cache : Cache) : Prop :=
  ∀ ht, ShakeSuiteInv k.verifying_key.pk_seed ht → ∀ fp tree leaf, InRange tree leaf →
    slh_dsa.hypertree.HypertreeParams.ht_sign_with_cache.default c ht fp k.sk_seed tree leaf k.verifying_key.pk_root cache =
      Aeneas.Std.bind (slh_dsa.hypertree.HypertreeParams.ht_sign.default c ht fp k.sk_seed tree leaf) (fun hs => ok (.Ok hs))

/-- The two extracted routines agree without any component assumptions on an
empty cache. This also covers nontermination and failure in the plain signer. -/
theorem hypertree_agreement_zero (k : Key) :
    HypertreeAgreement c k ⟨k.verifying_key.pk_seed, k.verifying_key.pk_root, alloc.vec.Vec.new _⟩ := by
  intro ht _ fp tree leaf _
  unfold slh_dsa.hypertree.HypertreeParams.ht_sign_with_cache.default layers
  rw [bind_ok, ite_eq_left (by rfl)]

theorem cached_sign_eq_plain_of_agreement (k : Key) (layers : Usize) (cache : Cache)
    (hp : precompute c k layers = ok cache) (h : HypertreeAgreement c k cache)
    (m ctx : Buf) (r : Option Block) :
    sign_cached c k m ctx (r.map Array.to_slice) cache =
      slh_dsa_gate_b.sign c k m ctx (r.map Array.to_slice) := by
  by_cases hc : 255 < ctx.val.length
  · rw [cached_context_too_long c k m ctx _ cache hc, sign_context_too_long c k m ctx _ hc]
  have hn : ctx.val.length ≤ U8.max := by scalar_tac
  obtain ⟨hpk, hroot⟩ := precompute_binding c k layers cache hp
  obtain ⟨ht, hinit, hinv⟩ := new_from_pk_seed_spec k.verifying_key.pk_seed
  have hr : core.option.Option.is_some_and
      ⟨try_sign_with_cache_and_context.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU8.call_once⟩
      (r.map Array.to_slice) () = ok false := opt_len r
  unfold sign_cached try_sign_with_cache_and_context slh_dsa_gate_b.sign try_sign_with_context
    raw_try_sign_with_context raw_slh_sign_internal U8.Insts.CoreConvertTryFromUsize.try_from
  simp [lift, hn, core.result.Result.Insts.CoreOpsTry.branch, opt_len, hr, hpk, hroot, ne_bytes,
    ha_as_slice, random_input, convert_block, core.result.Result.unwrap, hinit]
  apply congrArg
  funext rnd
  apply congrArg
  funext digest
  obtain ⟨md, tree, leaf, hsplit, bounds⟩ := split_digest_in_range digest
  have hh := fun fp => h ht hinv fp tree leaf bounds
  simp [hsplit, Aeneas.Std.uncurry, hh]

theorem cached_sign_eq_plain_zero (k : Key) (cache : Cache)
    (hp : precompute c k 0#usize = ok cache) (m ctx : Buf) (r : Option Block) :
    sign_cached c k m ctx (r.map Array.to_slice) cache =
      slh_dsa_gate_b.sign c k m ctx (r.map Array.to_slice) := by
  rw [precompute_zero] at hp
  rw [← Result.ok_injective hp]
  exact cached_sign_eq_plain_of_agreement c k _ _ (precompute_zero c k) (hypertree_agreement_zero c k) m ctx r

end SlhDsaGateB
