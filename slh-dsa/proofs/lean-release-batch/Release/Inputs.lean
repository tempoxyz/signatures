import Release.Suite
import Release.Message
import Release.Split

open Aeneas Aeneas.Std Result slh_dsa_gate_a Spec.Fips205
open slh_dsa_gate_a.slh_dsa.verifying_key.VerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open slh_dsa_gate_a.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
namespace SlhRelease
open Direct
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def forsBytes (sig : slh_dsa.fors.ForsSignature) : Bytes :=
  sig.val.flatMap fun t => Split.bytes t.sk ++ t.auth.val.flatMap Split.bytes

def htBytes (sig : slh_dsa.hypertree.HypertreeSig) : Bytes :=
  sig.val.flatMap fun t => t.sig.val.flatMap Split.bytes ++ t.auth.val.flatMap Split.bytes

def keyBytes (vk : slh_dsa.verifying_key.VerifyingKey) : Bytes :=
  Split.bytes vk.pk_seed ++ Split.bytes vk.pk_root

def signatureBytes (sig : slh_dsa.signature_encoding.Signature) : Bytes :=
  Split.bytes sig.randomizer ++ forsBytes sig.fors_sig ++ htBytes sig.ht_sig

theorem flat_length {α : Type} (xs : List α) (f : α → Bytes) (n : Nat)
    (h : ∀ a, (f a).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, h, Nat.succ_mul, Nat.add_comm]

theorem node_length (x : Node) : (Split.bytes x).length = 16 := by simp [Split.bytes]

theorem decode_key (vk : slh_dsa.verifying_key.VerifyingKey) :
    decodePk shake_128s (keyBytes vk) =
      some ⟨Split.bytes vk.pk_seed, Split.bytes vk.pk_root⟩ := by
  have len := node_length vk.pk_seed
  unfold decodePk keyBytes
  rw [ite_eq_right (by rw [List.length_append, len, node_length]; decide)]
  simp only [show shake_128s.n = 16 by rfl, ← len, List.take_left, List.drop_left]

theorem decode_signature (sig : slh_dsa.signature_encoding.Signature) :
    decodeSig shake_128s (signatureBytes sig) =
      some ⟨Split.bytes sig.randomizer, forsBytes sig.fors_sig, htBytes sig.ht_sig⟩ := by
  have hf : (forsBytes sig.fors_sig).length = 2912 := by
    unfold forsBytes
    rw [flat_length _ _ 208, Array.property]
    · rfl
    · intro x
      rw [List.length_append, node_length, flat_length _ _ 16 node_length, Array.property]; rfl
  have hh : (htBytes sig.ht_sig).length = 4928 := by
    unfold htBytes
    rw [flat_length _ _ 704, Array.property]
    · rfl
    · intro x
      rw [List.length_append, flat_length _ _ 16 node_length, flat_length _ _ 16 node_length,
        Array.property, Array.property]; rfl
  have hr := node_length sig.randomizer
  unfold decodeSig signatureBytes
  rw [ite_eq_right (by rw [List.length_append, List.length_append, hr, hf, hh]; decide)]
  simp only [show shake_128s.n = 16 by rfl, show shake_128s.forsSigBytes = 2912 by rfl,
    ← hr, ← hf, List.append_assoc, List.take_left, List.drop_left, ← List.drop_drop]

def forsStart (tree : U64) (leaf : U32) : slh_dsa.address.ForsTree :=
  ⟨⟨0#u32⟩,⟨0#u32⟩,⟨tree⟩,⟨3#u32⟩,⟨leaf⟩,⟨0#u32⟩,⟨0#u32⟩⟩

theorem fors_start (tree : U64) (leaf : U32) :
    slh_dsa.address.ForsTree.new tree leaf = ok (forsStart tree leaf) := by
  simp only [slh_dsa.address.ForsTree.new, U32.Insts.CoreConvertIntoU32BigEndian.into,
    U64.Insts.CoreConvertIntoU64BigEndian.into, bind_ok,
    slh_dsa.address.ForsTree.Insts.Slh_dsaAddressAddress.TYPE_CONST, forsStart]

noncomputable def recover (s : Suite) (sig : slh_dsa.signature_encoding.Signature) (md : Array U8 21#usize)
    (tree : U64) (leaf : U32) (root : Node) : Result (core.result.Result Unit signature.error.Error) := do
  let pk ← slh_dsa.fors.ForsParams.fors_pk_from_sig.default s sig.fors_sig md (forsStart tree leaf)
  let b ← slh_dsa.hypertree.HypertreeParams.ht_verify.default s pk sig.ht_sig tree leaf root
  ok (if b then .Ok () else .Err ())

theorem verdict (b : Bool) :
    (do
      let o ← core.bool.Bool.then_some b ()
      let e ← signature.error.Error.new
      core.option.Option.ok_or o e) =
    ok (if b then core.result.Result.Ok () else .Err ()) := by
  cases b <;> simp [core.bool.Bool.then_some, signature.error.Error.new,
    signature.error.Error.Insts.CoreDefaultDefault.default, core.option.Option.ok_or]

def verifierDigest (vk : slh_dsa.verifying_key.VerifyingKey) (msg ctx : Slice U8)
    (sig : slh_dsa.signature_encoding.Signature) :=
  Hmsg shake_128s (Split.bytes sig.randomizer) (Split.bytes vk.pk_seed) (Split.bytes vk.pk_root)
    ([0, UInt8.ofNat (bytes ctx).length] ++ bytes ctx ++ bytes msg)

/-- For every in-range context the two verifiers enter recovery with the
same digest, tree and leaf. The two recovery computations remain distinct. -/
theorem verify_prefix (vk : slh_dsa.verifying_key.VerifyingKey) (msg ctx : Slice U8)
    (sig : slh_dsa.signature_encoding.Signature) (h : ctx.val.length ≤ 255) :
    ∃ (s : Suite) (md : Array U8 21#usize) (tree : U64) (leaf : U32),
      Prepared s (Split.bytes vk.pk_seed) ∧
      Split.bytes md = (verifierDigest vk msg ctx sig).take 21 ∧
      tree.val = digestTree shake_128s (verifierDigest vk msg ctx sig) ∧
      leaf.val = digestLeaf shake_128s (verifierDigest vk msg ctx sig) ∧
      slh_dsa_gate_a.verify vk msg ctx sig = recover s sig md tree leaf vk.pk_root ∧
      Spec.Fips205.verify shake_128s (keyBytes vk) (bytes msg) (bytes ctx) (signatureBytes sig) =
        htVerify shake_128s
          (forsPkFromSig shake_128s (forsBytes sig.fors_sig) (Split.bytes md) (Split.bytes vk.pk_seed)
            ⟨0,tree.val,FORS_TREE,leaf.val,0,0⟩)
          (htBytes sig.ht_sig) (Split.bytes vk.pk_seed) tree.val leaf.val (Split.bytes vk.pk_root) := by
  obtain ⟨s,hs,es⟩ := new_from_pk_seed_refines vk.pk_seed
  obtain ⟨digest,hd,ed⟩ := framed_h_msg_refines sig.randomizer vk.pk_seed vk.pk_root msg ctx
  obtain ⟨md,tree,leaf,hsp,em,et,el⟩ := Split.split_digest_refines_fips digest
  change Split.bytes digest = verifierDigest vk msg ctx sig at ed
  rw [ed] at em et el
  refine ⟨s,md,tree,leaf,es,em,et,el,?_,?_⟩
  · rw [verify_context, ite_eq_right (by omega), raw_slh_verify_internal, hs, bind_ok,
      hd, bind_ok, hsp, bind_ok]
    change Std.bind (slh_dsa.address.ForsTree.new tree leaf) _ = _
    rw [fors_start, bind_ok]
    unfold recover
    simp only [verdict]
  · have hc : ¬ (bytes ctx).length > 255 := by simp [bytes]; omega
    rw [Spec.Fips205.verify, ite_eq_right hc, verifyInternal, decode_key, decode_signature, em, et, el]
    rfl

end SlhRelease
