import SlhDsaGateB.Message
import SlhDsaGateB.SignCorrect

/-! SHAKE-128s. The call boundaries below are parameters, not implementations.
Generated callers use open components for SHAKE256 cursor absorption and
squeezing, Keccak-f[1600], and the tree and address operations listed below.
The message loops, cursor initialization and position, and padding are extracted. -/
namespace SlhDsaGateB
open Aeneas Aeneas.Std Aeneas.Std.Mono Result
open slh_dsa_gate_b
open Spec.Fips205
open slh_dsa.signing_key.SigningKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite

def secret (k : Key) : SecretKey :=
  ⟨bytes k.sk_seed, bytes k.sk_prf, bytes k.verifying_key.pk_seed, bytes k.verifying_key.pk_root⟩

def keyBytes (k : Key) : Bytes × Bytes :=
  (encodeSk (secret k), encodePk ⟨(secret k).pkSeed, (secret k).pkRoot⟩)

def forsBytes (fs : slh_dsa.fors.ForsSignature) : Bytes :=
  fs.val.flatMap fun tree => bytes tree.sk ++ tree.auth.val.flatMap bytes

def htBytes (hs : slh_dsa.hypertree.HypertreeSig) : Bytes :=
  hs.val.flatMap fun tree => tree.sig.val.flatMap bytes ++ tree.auth.val.flatMap bytes

def sigBytes (s : Sig) : Bytes :=
  encodeSig ⟨bytes s.randomizer, forsBytes s.fors_sig, htBytes s.ht_sig⟩

def observed : core.result.Result Sig signature.error.Error → Option Bytes
  | .Ok s => some (sigBytes s)
  | .Err _ => none

private theorem cloneListLen_id {T : Type} :
    ∀ (xs : List T), cloneListLen (fun x => ok x) xs = ok ⟨xs, rfl⟩
  | [] => rfl
  | x :: xs => by simp [cloneListLen, cloneListLen_id xs]

private theorem clone_input (a : Block) :
    ha_clone_from_slice (N := 16#usize) (Array.to_slice a) = ok a := by
  unfold ha_clone_from_slice
  change (do let r ← cloneListLen (fun x : U8 => ok x) (Array.to_slice a).val
             if h : r.val.length = (16#usize).val then ok (Array.from r.val h)
             else fail Error.panic) = ok a
  rw [cloneListLen_id, bind_ok]
  simp [Array.to_slice, a.property]

theorem convert_block (a : Block) :
    SharedSliceU8.Insts.CoreConvertTryIntoSharedArrayU816.try_into (Array.to_slice a) =
      ok (.Ok a) := by
  change (if h : (Array.to_slice a).val.length = (16#usize).val then
      ok (core.result.Result.Ok (Array.from (Array.to_slice a).val h))
    else ok (.Err ())) = _
  simp [Array.to_slice, a.property]

def topAddress : slh_dsa.address.WotsHash :=
  ⟨⟨6#u32⟩, ⟨0#u32⟩, ⟨0#u64⟩, ⟨0#u32⟩, ⟨0#u32⟩, ⟨0#u32⟩, ⟨0#u32⟩⟩

set_option maxRecDepth 8192 in
/-- The extracted top-tree call always takes the bottom-up branch, not the
small-subtree branch. No evaluation law for either batch routine is needed. -/
theorem xmss_root_dispatch (c : Calls) (ht : slh_dsa.hashes.shake.Shake) (sk : Block) :
    slh_dsa.xmss.XmssParams.xmss_node.default c ht sk 0#u32 9#u32 topAddress =
      c.xmss_node_bottom_up ht sk 0#u32 9#u32 topAddress := by
  have hb : slh_dsa.xmss.BATCH_HEIGHT = ok 3#u32 := by
    unfold slh_dsa.xmss.BATCH_HEIGHT slh_dsa.wots.KEYS core.num.Usize.trailing_zeros
    have he (v : BitVec System.Platform.numBits) (hv : v.toNat = 8) : v.ctz.toNat = 3 := by
      have hu : v = BitVec.ofNat System.Platform.numBits 8 := by
        simpa [hv] using (BitVec.ofNat_toNat System.Platform.numBits v).symm
      rw [hu]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide +kernel
    rw [he (Usize.bv 8#usize) rfl]
    rfl
  unfold slh_dsa.xmss.XmssParams.xmss_node.default
    typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U32
  have sub : (9#u32 - 9#u32 : Result U32) = ok 0#u32 := by rfl
  have sh : (1#u32 <<< 0#u32 : Result U32) = ok 1#u32 := by
    obtain ⟨x, hx, hv⟩ := of_wp (e := 1#u32 <<< 0#u32)
      (P := fun x => x.val = 1) (by step as ⟨x,hx,_⟩; rw [hx]; simp [U32.size, U32.numBits])
    rw [hx]; congr 1; exact UScalar.eq_of_val_eq hv
  simp [massert, hb, sub, sh]

/-- The remaining key-generation obligation: evaluating the top XMSS tree. -/
def XmssRootCorrect (c : Calls) : Prop :=
  ∀ (sk pk : Block) ht, ShakeSuiteInv pk ht →
    ∃ root, c.xmss_node_bottom_up ht sk 0#u32 9#u32 topAddress = ok root ∧
      bytes root = xmssNode shake_128s (bytes sk) 0 9 (bytes pk) { Adrs.zero with layer := 6 }

theorem keygen_refines_fips (c : Calls) (h : XmssRootCorrect c) (sk prf pk : Block) :
    (do let key ← keygen c sk prf pk; ok (keyBytes key)) =
      ok (keyGenInternal shake_128s (bytes sk) (bytes prf) (bytes pk)) := by
  obtain ⟨ht, hinit, hinv⟩ := new_from_pk_seed_spec pk
  obtain ⟨root, hnode, hroot⟩ := h sk pk ht hinv
  unfold keygen slh_keygen_internal slh_dsa.signing_key.SkSeed.Insts.CoreConvertFromSharedSliceU8.from
    slh_dsa.signing_key.SkPrf.Insts.CoreConvertFromSharedSliceU8.from
    slh_dsa.verifying_key.PkSeed.Insts.CoreConvertFromSharedSliceU8.from
  simp only [lift, bind_ok, clone_input]
  unfold from_seed_parts typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.U32
    typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U32
  have hd : slh_dsa.address.WotsHash.Insts.CoreDefaultDefault.default =
      ok { topAddress with layer_adrs := ⟨0#u32⟩ } := by
    unfold slh_dsa.address.WotsHash.Insts.CoreDefaultDefault.default
    simp only [into, MonoFrom.fromVal, bind_ok]
    rfl
  have hsub : (7#u32 - 1#u32 : Result U32) = ok 6#u32 := by rfl
  rw [hd, bind_ok, hsub, bind_ok]
  unfold zerocopy.byteorder.U32BigEndian.set
  rw [bind_ok, hinit, bind_ok]
  have top :
      slh_dsa.xmss.XmssParams.xmss_node.default c ht sk 0#u32 9#u32 topAddress = ok root := by
    rw [xmss_root_dispatch, hnode]
  simp only [topAddress] at top ⊢
  simp only [top, bind_ok]
  simp only [keyBytes, secret, hroot]
  rfl

theorem sign_context_too_long (c : Calls) (k : Key) (m ctx : Buf) (r : Option Buf)
    (h : 255 < ctx.val.length) :
    slh_dsa_gate_b.sign c k m ctx r = ok (.Err ()) := by
  have hn : ¬ctx.val.length ≤ U8.max := by scalar_tac
  unfold slh_dsa_gate_b.sign try_sign_with_context raw_try_sign_with_context
    U8.Insts.CoreConvertTryFromUsize.try_from
  simp [lift, hn, core.result.Result.map_err,
    raw_try_sign_with_context.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntError.call_once,
    core.result.Result.Insts.CoreOpsTry.branch, result_from_residual, MonoFrom.fromVal,
    signature.error.Error.new, signature.error.Error.Insts.CoreDefaultDefault.default]

theorem sign_randomizer_wrong_size (c : Calls) (k : Key) (m ctx r : Buf)
    (h : r.val.length ≠ 16) : slh_dsa_gate_b.sign c k m ctx (some r) = ok (.Err ()) := by
  by_cases hc : 255 < ctx.val.length
  · exact sign_context_too_long c k m ctx _ hc
  have hn : ctx.val.length ≤ U8.max := by scalar_tac
  have hr : (r.len != 16#usize) = true := by simp [bne_iff_ne, h]
  unfold slh_dsa_gate_b.sign try_sign_with_context raw_try_sign_with_context
    U8.Insts.CoreConvertTryFromUsize.try_from
  simp [lift, hn, core.result.Result.Insts.CoreOpsTry.branch,
    raw_try_sign_with_context.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU8.call_once,
    typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE, hr,
    signature.error.Error.new, signature.error.Error.Insts.CoreDefaultDefault.default]


/-- Field-wise address relation for the FORS layer. -/
def forsAddress (a : slh_dsa.address.ForsTree) : Adrs :=
  ⟨a.layer_adrs.val.val, a.tree_adrs_high.val.val * 2^64 + a.tree_adrs_low.val.val,
   a.type_const.val.val, a.key_pair_adrs.val.val, a.tree_height.val.val, a.tree_index.val.val⟩

theorem fors_address_correct (tree : U64) (leaf : U32) :
    ∃ a, slh_dsa.address.ForsTree.new tree leaf = ok a ∧
      forsAddress a = { { Adrs.zero with tree := tree.val }.setTypeAndClear FORS_TREE
                        with keypair := leaf.val } := by
  unfold slh_dsa.address.ForsTree.new slh_dsa.address.ForsTree.Insts.Slh_dsaAddressAddress.TYPE_CONST
  simp only [into, MonoFrom.fromVal, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp [forsAddress, Adrs.setTypeAndClear, Adrs.zero, FORS_TREE]

/-- Exactly the tree and leaf ranges supplied by the SHAKE-128s digest. -/
def InRange (tree : U64) (leaf : U32) : Prop :=
  tree.val < 2 ^ 54 ∧ leaf.val < 2 ^ 9

theorem split_digest_in_range (digest : Array U8 30#usize) :
    ∃ md tree leaf, slh_dsa.util.split_digest digest = ok (md, tree, leaf) ∧ InRange tree leaf := by
  obtain ⟨md, tree, leaf, hs, _, ht, hl⟩ := split_digest_refines_fips digest
  refine ⟨md, tree, leaf, hs, ?_⟩
  unfold InRange
  rw [ht, hl]
  exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩

def ForsInput (a : slh_dsa.address.ForsTree) : Prop :=
  ∃ tree leaf, InRange tree leaf ∧ slh_dsa.address.ForsTree.new tree leaf = ok a

def forsPrfAddress (a : slh_dsa.address.ForsPrf) : Adrs :=
  ⟨a.layer_adrs.val.val, a.tree_adrs_high.val.val * 2^64 + a.tree_adrs_low.val.val,
   a.type_const.val.val, a.key_pair_adrs.val.val, a.tree_height.val.val, a.tree_index.val.val⟩

/-- The production secret-value derivation refines Algorithm 14 assuming
only the address-dependent primitive. In particular, it replaces both
the address type and the caller's tree index before invoking that primitive. -/
theorem fors_sk_gen_refines_fips (c : Calls) (ht : slh_dsa.hashes.shake.Shake)
    (sk pk : Block) (a : slh_dsa.address.ForsTree) (idx : U32) (h : a.layer_adrs.val = 0#u32)
    (hprf : ∀ b, ∃ x, c.prf_sk ht sk b = ok x ∧
      bytes x = PRF shake_128s (bytes pk) (bytes sk) (forsPrfAddress b)) :
    ∃ x, slh_dsa.fors.ForsParams.fors_sk_gen.default c ht sk a idx = ok x ∧
      bytes x = forsSkGen shake_128s (bytes sk) (bytes pk) (forsAddress a) idx.val := by
  unfold slh_dsa.fors.ForsParams.fors_sk_gen.default slh_dsa.address.ForsTree.prf_adrs
    slh_dsa.address.ForsPrf.Insts.Slh_dsaAddressAddress.TYPE_CONST
  simp only [into, MonoFrom.fromVal, bind_ok, zerocopy.byteorder.U32BigEndian.set]
  obtain ⟨x, hx, hb⟩ := hprf
    ⟨⟨0#u32⟩, a.tree_adrs_high, a.tree_adrs_low, ⟨6#u32⟩, a.key_pair_adrs, ⟨0#u32⟩, ⟨idx⟩⟩
  refine ⟨x, hx, ?_⟩
  simpa [forsPrfAddress, forsSkGen, forsAddress, Adrs.setTypeAndClear, FORS_PRF, h] using hb

/-- The SHAKE256 sponge, Keccak, FORS and hypertree obligations. -/
structure SignComponents (c : Calls) : Prop where
  shake256 : Sponge.Shake256Correct c
  fors : ∀ (pk sk : Block) ht md a, ShakeSuiteInv pk ht → ForsInput a → ∃ fs,
    slh_dsa.fors.ForsParams.fors_sign.default c ht md sk a = ok fs ∧
    forsBytes fs = forsSign shake_128s (bytes md) (bytes sk) (bytes pk) (forsAddress a)
  recover : ∀ (pk : Block) ht fs md a, ShakeSuiteInv pk ht → ForsInput a → ∃ fp,
    c.fors_pk_from_sig ht fs md a = ok fp ∧
    bytes fp = forsPkFromSig shake_128s (forsBytes fs) (bytes md) (bytes pk) (forsAddress a)
  tree : ∀ (pk sk : Block) ht fp tree leaf, ShakeSuiteInv pk ht → InRange tree leaf → ∃ hs,
    slh_dsa.hypertree.HypertreeParams.ht_sign.default c ht fp sk tree leaf = ok hs ∧
    htBytes hs = htSign shake_128s (bytes fp) (bytes sk) (bytes pk) tree.val leaf.val

theorem random_input (r : Option Block) (pk : Block) :
    core.option.Option.unwrap_or (r.map Array.to_slice) (Array.to_slice pk) =
      Array.to_slice (r.getD pk) := by
  cases r <;> rfl

theorem raw_sign_refines_fips (c : Calls) (h : SignComponents c) (k : Key) (m : Parts)
    (r : Option Block) :
    ∃ sig, raw_slh_sign_internal c k m (r.map Array.to_slice) = ok sig ∧
      sigBytes sig = signInternal shake_128s (encodeSk (secret k)) (messageBytes m)
        (bytes (r.getD k.verifying_key.pk_seed)) := by
  obtain ⟨ht, hinit, hinv⟩ := new_from_pk_seed_spec k.verifying_key.pk_seed
  obtain ⟨rnd, hprf, hr⟩ := prf_msg_refines_fips c h.shake256 k.sk_prf (r.getD k.verifying_key.pk_seed) m
  obtain ⟨digest, hhash, hd⟩ := h_msg_refines_fips c h.shake256 rnd k.verifying_key.pk_seed k.verifying_key.pk_root m
  obtain ⟨md, tree, leaf, hsplit, hmd, htree, hleaf⟩ := split_digest_refines_fips digest
  have bounds : InRange tree leaf := by
    unfold InRange
    rw [htree, hleaf]
    exact ⟨Nat.mod_lt _ (by decide), Nat.mod_lt _ (by decide)⟩
  obtain ⟨a, hadrs, ha⟩ := fors_address_correct tree leaf
  have good : ForsInput a := ⟨tree, leaf, bounds, hadrs⟩
  obtain ⟨fs, hfs, hfs'⟩ := h.fors _ k.sk_seed _ md a hinv good
  obtain ⟨fp, hfp, hfp'⟩ := h.recover _ _ fs md a hinv good
  obtain ⟨hs, hhs, hhs'⟩ := h.tree _ k.sk_seed _ fp tree leaf hinv bounds
  refine ⟨⟨rnd, fs, hs⟩, ?_, ?_⟩
  · unfold raw_slh_sign_internal
    simp only [ha_as_slice, bind_ok, lift, random_input, convert_block, core.result.Result.unwrap,
      hinit, hprf, hhash, hsplit]
    simp only [Aeneas.Std.uncurry, hadrs, hfs, hfp, hhs, bind_ok]
  · have hlen : ∀ b : Block, (bytes b).length = shake_128s.n :=
      fun b => by simp only [bytes, List.length_map, b.property]; rfl
    unfold signInternal
    rw [skParts_encodeSk _ _ (hlen _) (hlen _) (hlen _)]
    simp only [sigBytes, secret, hhs', hfp', hfs', ha, htree, hleaf, hmd, hd, hr]

theorem opt_len (r : Option Block) :
    core.option.Option.is_some_and
      ⟨raw_try_sign_with_context.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU8.call_once⟩
      (r.map Array.to_slice) () = ok false := by
  cases r with
  | none => rfl
  | some b =>
    simp [raw_try_sign_with_context.closure_1.Insts.CoreOpsFunctionFnOnceTupleSharedSliceU8.call_once,
      typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE, Array.to_slice]
    apply UScalar.eq_of_val_eq; simp [b.property]

private theorem framed_bytes (m ctx : Buf) (n : U8) (hn : n.val = ctx.val.length) :
    messageBytes (Array.to_slice (Array.make 2#usize [
      Array.to_slice (Array.make 3#usize [Array.to_slice (Array.make 1#usize [0#u8]),
        Array.to_slice (core.num.U8.to_be_bytes n), ctx]),
      Array.to_slice (Array.make 1#usize [m])])) =
    [0, UInt8.ofNat (sliceBytes ctx).length] ++ sliceBytes ctx ++ sliceBytes m := by
  have ht : (core.num.U8.to_be_bytes n).val = [n] := by
    unfold core.num.U8.to_be_bytes
    have hbe : n.bv.toBEBytes = [n.bv] := by
      unfold BitVec.toBEBytes BitVec.toLEBytes
      simp [BitVec.toLEBytes]
    rw [Array.from_val, hbe]
    rfl
  have hb : u8ToByte n = UInt8.ofNat ctx.val.length := by
    rw [← hn]
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq
    exact (Nat.mod_eq_of_lt n.bv.isLt).symm
  simp [messageBytes, sliceBytes, Array.to_slice, Array.make, ht, hb, show u8ToByte 0#u8 = 0 from rfl]

/-- The extracted public entrypoint passes exactly the Algorithm 22 message
to the extracted internal signer, independently of any component contract. -/
theorem sign_context_encoding (c : Calls) (k : Key) (m ctx : Buf) (r : Option Block)
    (hc : ctx.val.length ≤ 255) :
    ∃ parts : Parts,
      messageBytes parts = [0, UInt8.ofNat (sliceBytes ctx).length] ++ sliceBytes ctx ++ sliceBytes m ∧
      slh_dsa_gate_b.sign c k m ctx (r.map Array.to_slice) =
        Aeneas.Std.bind (raw_slh_sign_internal c k parts (r.map Array.to_slice))
          (fun sig => ok (.Ok sig)) := by
  have hn : ctx.val.length ≤ U8.max := by scalar_tac
  let n : U8 := ⟨BitVec.ofNat 8 ctx.val.length⟩
  have hval : n.val = ctx.val.length := by
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨_, framed_bytes m ctx n hval, ?_⟩
  unfold slh_dsa_gate_b.sign try_sign_with_context raw_try_sign_with_context
    U8.Insts.CoreConvertTryFromUsize.try_from
  simp [lift, hn, core.result.Result.Insts.CoreOpsTry.branch, opt_len, n]

theorem sign_refines_fips (c : Calls) (h : SignComponents c) (k : Key) (m ctx : Buf)
    (r : Option Block) :
    (do let res ← slh_dsa_gate_b.sign c k m ctx (r.map Array.to_slice); ok (observed res)) =
      ok (Spec.Fips205.sign shake_128s (encodeSk (secret k)) (sliceBytes m) (sliceBytes ctx)
        (bytes (r.getD k.verifying_key.pk_seed))) := by
  have hl : (sliceBytes ctx).length = ctx.val.length := by simp [sliceBytes]
  by_cases hc : 255 < ctx.val.length
  · rw [sign_context_too_long c k m ctx _ hc]
    simp [Spec.Fips205.sign, hl, hc, observed]
  obtain ⟨parts, hparts, hcall⟩ := sign_context_encoding c k m ctx r (by omega)
  obtain ⟨sig, hs, hb⟩ := raw_sign_refines_fips c h k parts r
  rw [hparts] at hb
  simp [hcall, hs, observed, hb, Spec.Fips205.sign, hl, hc]

end SlhDsaGateB
