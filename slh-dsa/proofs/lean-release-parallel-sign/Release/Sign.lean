import Release.Inputs

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
open slh_dsa_gate_b.slh_dsa.signing_key.SigningKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease
open Direct
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

abbrev Key := slh_dsa.signing_key.SigningKey
abbrev Sig := slh_dsa.signature_encoding.Signature
abbrev Groups := Slice (Slice (Slice U8))

def secret (k : Key) : SecretKey :=
  ⟨Split.bytes k.sk_seed, Split.bytes k.sk_prf, Split.bytes k.verifying_key.pk_seed,
    Split.bytes k.verifying_key.pk_root⟩

theorem key_parts (k : Key) :
    skParts shake_128s (encodeSk (secret k)) = secret k := by
  have h := node_length k.sk_seed
  have g := node_length k.sk_prf
  have t := node_length k.verifying_key.pk_seed
  unfold skParts secret encodeSk
  simp only [show shake_128s.n = 16 by rfl, show 2 * 16 = 16 + 16 by rfl,
    show 3 * 16 = 16 + 16 + 16 by rfl, List.append_assoc, ← List.drop_drop]
  simp only [List.take_left' h, List.drop_left' h, List.take_left' g, List.drop_left' g,
    List.take_left' t, List.drop_left' t]

def randomizer (k : Key) (msg : Bytes) (rnd : Node) : Bytes :=
  PRFmsg shake_128s (secret k).skPrf (Split.bytes rnd) msg

def digestBytes (k : Key) (msg : Bytes) (rnd : Node) : Bytes :=
  Hmsg shake_128s (randomizer k msg rnd) (secret k).pkSeed (secret k).pkRoot msg

/-- The remaining calls in the emitted Algorithm 19 body, not a model of their internals. -/
noncomputable def finishSign (k : Key) (s : Suite) (r : Node)
    (md : Array U8 21#usize) (tree : U64) (leaf : U32) : Result Sig := do
  let a := forsStart tree leaf
  let fs ← slh_dsa.fors.ForsParams.fors_sign.default s md k.sk_seed a
  let pk ← slh_dsa.fors.ForsParams.fors_pk_from_sig.default s fs md a
  let ht ← slh_dsa.hypertree.HypertreeParams.ht_sign.default s pk k.sk_seed tree leaf
  ok ⟨r,fs,ht⟩

def specSuffix (k : Key) (md : Bytes) (tree leaf : Nat) : Bytes :=
  let a : Adrs := ⟨0,tree,FORS_TREE,leaf,0,0⟩
  let sk := secret k
  let fs := forsSign shake_128s md sk.skSeed sk.pkSeed a
  let pk := forsPkFromSig shake_128s fs md sk.pkSeed a
  fs ++ htSign shake_128s pk sk.skSeed sk.pkSeed tree leaf

theorem internal_bytes (k : Key) (msg : Bytes) (rnd : Node) :
    let d := digestBytes k msg rnd
    signInternal shake_128s (encodeSk (secret k)) msg (Split.bytes rnd) =
      randomizer k msg rnd ++ specSuffix k (d.take 21)
        (digestTree shake_128s d) (digestLeaf shake_128s d) := by
  unfold signInternal
  rw [key_parts]
  exact List.append_assoc _ _ _

theorem random_input (r : Option Node) (pk : Node) :
    core.option.Option.unwrap_or (r.map Array.to_slice) pk.to_slice =
      (r.getD pk).to_slice := by
  cases r <;> rfl

theorem convert_block (r : Node) :
    Mono.try_shared_array 16#usize r.to_slice = ok (.Ok r) := by
  unfold Mono.try_shared_array core.array.TryFromSharedArraySlice.try_from
  rw [dite_eq_left (by apply UScalar.eq_of_val_eq; simp [Slice.len])]
  apply congrArg Result.ok; apply congrArg core.result.Result.Ok; apply Std.Array.ext; simp

/-- Unconditional reduction to the actual FORS signing, FORS recovery and hypertree
signing calls, with the randomizer, digest and address tied to Algorithm 19. -/
theorem raw_sign_prefix (k : Key) (m : Groups) (opt : Option Node) :
    let rnd := opt.getD k.verifying_key.pk_seed
    let msg := Sponge.message m
    let d := digestBytes k msg rnd
    ∃ (s : Suite) (r : Node) (md : Array U8 21#usize) (tree : U64) (leaf : U32),
      Prepared s (secret k).pkSeed ∧ Split.bytes r = randomizer k msg rnd ∧
      Split.bytes md = d.take 21 ∧ tree.val = digestTree shake_128s d ∧
      leaf.val = digestLeaf shake_128s d ∧ tree.val < 2^54 ∧ leaf.val < 2^9 ∧
      raw_slh_sign_internal k m (opt.map Array.to_slice) = finishSign k s r md tree leaf ∧
      signInternal shake_128s (encodeSk (secret k)) msg (Split.bytes rnd) =
        Split.bytes r ++ specSuffix k (Split.bytes md) tree.val leaf.val := by
  intro rnd msg d
  obtain ⟨s,hs,es⟩ := new_from_pk_seed_refines k.verifying_key.pk_seed
  obtain ⟨r,hr,er⟩ := prf_msg_refines k.sk_prf rnd m
  obtain ⟨digest,hd,ed⟩ := h_msg_refines r k.verifying_key.pk_seed k.verifying_key.pk_root m
  obtain ⟨md,tree,leaf,hsp,em,et,el⟩ := Split.split_digest_refines_fips digest
  rw [er] at ed
  change Split.bytes digest = d at ed
  change Split.bytes r = randomizer k msg rnd at er
  rw [ed] at em et el
  refine ⟨s,r,md,tree,leaf,es,er,em,et,el,?_,?_,?_,?_⟩
  · rw [et]; exact Nat.mod_lt _ (by decide)
  · rw [el]; exact Nat.mod_lt _ (by decide)
  · unfold raw_slh_sign_internal
    simp only [Mono.ha_as_slice, bind_ok, lift, random_input, convert_block, slh_dsa_gate_b.core.result.Result.unwrap, Aeneas.Std.core.result.Result.unwrap,
      hs, hr, hd, hsp, fors_start, finishSign, rnd]
    rfl
  · rw [internal_bytes, er, em, et, el]
    rfl


theorem sign_context_too_long (k : Key) (m ctx : Slice U8) (opt : Option (Slice U8))
    (hc : 255 < ctx.val.length) :
    slh_dsa_gate_b.sign k m ctx opt = ok (.Err ()) := by
  have hmax : UScalar.max .U8 = 255 := by scalar_tac
  have hn : ¬ctx.len.val ≤ UScalar.max .U8 := by simp [hmax, Slice.len, hc]
  unfold slh_dsa_gate_b.sign try_sign_with_context raw_try_sign_with_context
  simp only [lift, bind_ok, Mono.try_u8, core.num.tryFromUScalar, ite_eq_right hn]
  simp only [slh_dsa_gate_b.core.result.Result.map_err, Aeneas.Std.core.result.Result.map_err,
    bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, Mono.result_from_residual, Mono.MonoFrom.fromVal]

theorem opt_len (opt : Option Node) :
    slh_dsa_gate_b.core.option.Option.is_some_and (opt.map Array.to_slice) () = ok false := by
  cases opt with
  | none => rfl
  | some b =>
    change ok (b.to_slice.len != 16#usize) = _
    simp
    apply UScalar.eq_of_val_eq; simp [Slice.len]

theorem sign_context (k : Key) (m ctx : Slice U8) (opt : Option Node)
    (hc : ctx.val.length ≤ 255) :
    slh_dsa_gate_b.sign k m ctx (opt.map Array.to_slice) =
      Std.bind (raw_slh_sign_internal k (framed m ctx) (opt.map Array.to_slice))
        (fun sig => ok (.Ok sig)) := by
  have hmax : UScalar.max .U8 = 255 := by scalar_tac
  have hn : ctx.len.val ≤ UScalar.max .U8 := by simpa [hmax, Slice.len] using hc
  unfold slh_dsa_gate_b.sign try_sign_with_context raw_try_sign_with_context
  simp only [lift, bind_ok, Mono.try_u8, core.num.tryFromUScalar, ite_eq_left hn,
    slh_dsa_gate_b.core.result.Result.map_err, Aeneas.Std.core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, opt_len, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem sign_randomizer_wrong_size (k : Key) (m ctx r : Slice U8)
    (h : r.val.length ≠ 16) : slh_dsa_gate_b.sign k m ctx (some r) = ok (.Err ()) := by
  by_cases hc : 255 < ctx.val.length
  · exact sign_context_too_long k m ctx _ hc
  have hmax : UScalar.max .U8 = 255 := by scalar_tac
  have hn : ctx.len.val ≤ UScalar.max .U8 := by simp [hmax, Slice.len]; omega
  have hr : (r.len != 16#usize) = true := by simp [bne_iff_ne, h]
  have invalid : slh_dsa_gate_b.core.option.Option.is_some_and (some r) () = ok true := by
    change ok (r.len != 16#usize) = _
    rw [hr]
  unfold slh_dsa_gate_b.sign try_sign_with_context raw_try_sign_with_context
  simp only [lift, bind_ok, Mono.try_u8, core.num.tryFromUScalar, ite_eq_left hn,
    slh_dsa_gate_b.core.result.Result.map_err, Aeneas.Std.core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, invalid, ↓reduceIte]
  simp only [signature.error.Error.new, signature.error.Error.Insts.CoreDefaultDefault.default, bind_ok]

def framedMessage (m ctx : Slice U8) : Bytes :=
  [0, UInt8.ofNat (bytes ctx).length] ++ bytes ctx ++ bytes m

/-- The public entry point supplies exactly Algorithm 22's frame and the
chosen 16-byte input. Both the successful prefix and the outstanding calls
are exposed without assuming their success. -/
theorem sign_prefix (k : Key) (m ctx : Slice U8) (opt : Option Node)
    (hc : ctx.val.length ≤ 255) :
    let rnd := opt.getD k.verifying_key.pk_seed
    let msg := framedMessage m ctx
    let d := digestBytes k msg rnd
    ∃ (s : Suite) (r : Node) (md : Array U8 21#usize) (tree : U64) (leaf : U32),
      Prepared s (secret k).pkSeed ∧ Split.bytes r = randomizer k msg rnd ∧
      Split.bytes md = d.take 21 ∧ tree.val = digestTree shake_128s d ∧
      leaf.val = digestLeaf shake_128s d ∧ tree.val < 2^54 ∧ leaf.val < 2^9 ∧
      slh_dsa_gate_b.sign k m ctx (opt.map Array.to_slice) =
        Std.bind (finishSign k s r md tree leaf) (fun sig => ok (.Ok sig)) ∧
      Spec.Fips205.sign shake_128s (encodeSk (secret k)) (bytes m) (bytes ctx) (Split.bytes rnd) =
        some (Split.bytes r ++ specSuffix k (Split.bytes md) tree.val leaf.val) := by
  intro rnd msg d
  have e : Sponge.message (framed m ctx) = msg := framed_bytes m ctx
  obtain ⟨s,r,md,tree,leaf,hs,hr,hm,ht,hl,bt,bl,hcall,hspec⟩ :=
    raw_sign_prefix k (framed m ctx) opt
  rw [e] at hr hm ht hl hspec
  refine ⟨s,r,md,tree,leaf,hs,hr,hm,ht,hl,bt,bl,?_,?_⟩
  · rw [sign_context k m ctx opt hc, hcall]
  · have hlen : (bytes ctx).length ≤ 255 := by simpa [bytes] using hc
    rw [Spec.Fips205.sign, ite_eq_right (by omega), ← hspec]
    rfl

theorem sign_rejects_long_context (k : Key) (m ctx : Slice U8) (opt : Option (Slice U8))
    (hc : 255 < ctx.val.length) (rand : Bytes) :
    slh_dsa_gate_b.sign k m ctx opt = ok (.Err ()) ∧
      Spec.Fips205.sign shake_128s (encodeSk (secret k)) (bytes m) (bytes ctx) rand = none := by
  have hlen : 255 < (bytes ctx).length := by simpa [bytes] using hc
  exact ⟨sign_context_too_long k m ctx opt hc, by rw [Spec.Fips205.sign, ite_eq_left hlen]⟩

end SlhSignRelease
