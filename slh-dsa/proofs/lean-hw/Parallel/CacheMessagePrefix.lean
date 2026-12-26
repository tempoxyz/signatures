import Parallel.CachePrepared
import Cachepath.Public

open Aeneas Aeneas.Std Result slhdsa slhdsa.ParallelCachedRead
namespace CacheopsRust.cache.parallelSign

/-- Signing operands passed from the public message and digest prefix to the
    parallel signer. The forest seed retains the family and SHA-2 midstate. -/
structure MessageFields (N : Usize) where
  sk : Array U8 N
  r : Array U8 N
  seed : ForestSeed N
  address : address.Adrs
  tree : U64
  leaf : U32
  md : Slice U8

def MessageFields.signature (p : params.Params) (f : MessageFields N) : Spec.Bytes :=
  let P := f.seed.param p
  let pk := bytes f.seed.public.val
  let a := adrsS (toSlhAdrs f.address)
  let fors := Spec.forsSign P (bytes f.md.val) (bytes f.sk.val) pk a
  let root := Spec.forsPkFromSig P fors (bytes f.md.val) pk a
  bytes f.r.val ++ fors ++ Spec.htSign P root (bytes f.sk.val) pk f.tree.val f.leaf.val

def digestFields (family : family.HashFamily) (p : params.Params) (sk pk r : Array U8 N) (digest : Slice U8) :
    Result (MessageFields N) := do
  match family with
  | .Sha2 =>
    let i ← sha2Prepare p pk digest
    ok ⟨sk,r,.sha2 i.seed,i.address,i.tree,i.leaf,i.md⟩
  | .Shake =>
    let i ← shakePrepare p pk digest
    ok ⟨sk,r,.shake i.seed,i.address,i.tree,i.leaf,i.md⟩

private theorem digest_fields (family : family.HashFamily) (p : params.Params) (pn : PN (toSlhParams p) N)
    (sk pk r : Array U8 N) (digest : Slice U8) (len : digest.length=p.m.val) :
    digestFields family p sk pk r digest ⦃ fields =>
      fields.signature p=signatureBody (Public.familyParams p family) sk pk r digest ⦄ := by
  cases family with
  | Sha2 =>
    unfold digestFields
    step with sha2_prepare_fips p pn pk digest len as ⟨i,geo,pub,_⟩
    exact (prepared_signature_body p (.sha2 i.seed) pk sk r pub digest i geo)
  | Shake =>
    unfold digestFields
    step with shake_prepare_fips p pn pk digest len as ⟨i,geo,pub⟩
    exact (prepared_signature_body p (.shake i.seed) pk sk r pub digest i geo)

def messagePrefix (family : family.HashFamily) (p : params.Params) (msg ctx key : Slice U8)
    (rnd : Array U8 N) : Result (Option (MessageFields N)) :=
  if ctx.len > 255#usize then ok none else do
    let sk ← slhdsa.util.block N key 0#usize
    let prf ← slhdsa.util.block N key 1#usize
    let pk ← slhdsa.util.block N key 2#usize
    let root ← slhdsa.util.block N key 3#usize
    let (r,digest) ← Public.digestFor family p prf pk root rnd ctx msg
    let fields ← digestFields family p sk pk r digest.deref
    ok (some fields)

/-- The prefix either declines the context before signing or supplies the
    exact operands whose signature is FIPS 205 Algorithm 22 for this call. -/
theorem message_prefix (family : family.HashFamily) (p : params.Params) (pn : PN (toSlhParams p) N)
    (msg ctx key : Slice U8) (rnd : Array U8 N) (size : key.length=4*N.val)
    (room : family=.Sha2 → Room msg.length (msgSlack N.val+257)) :
    messagePrefix family p msg ctx key rnd ⦃ result => result.map (MessageFields.signature p) =
      Spec.slhSign (Public.familyParams p family) (bytes msg.val) (bytes ctx.val) (bytes key.val) (bytes rnd.val) ⦄ := by
  unfold messagePrefix
  by_cases long : ctx.len > 255#usize
  · simp [long,Spec.slhSign]; scalar_tac
  have good : ctx.length≤255 := by scalar_tac
  have short : ¬(bytes ctx.val).length>255 := by simp [bytes]; scalar_tac
  simp only [long,ite_false]
  let* ⟨sk,b0⟩ ← block_spec
  let* ⟨prf,b1⟩ ← block_spec
  let* ⟨pk,b2⟩ ← block_spec
  let* ⟨root,b3⟩ ← block_spec
  have block (v : Array U8 N) (i : Nat) (eq : v.val=(key.val.drop (i*N.val)).take N.val) :
      bytes v.val=Spec.block (Public.familyParams p family) (bytes key.val) i := by
    cases family <;> exact bytes_block_N _ pn _ _ _ eq
  have digest := show Public.digestFor family p prf pk root rnd ctx msg ⦃ rd =>
      Public.DigestOk (Public.familyParams p family) prf pk root rnd ctx msg rd ⦄ from by
    cases family with
    | Sha2 => exact Public.sha2_digest_spec p pn _ _ _ _ _ _ good (room rfl)
    | Shake => exact Public.shake_digest_spec p pn _ _ _ _ _ _ good
  obtain ⟨⟨r,d⟩,prepared,hr,hd,len⟩ := spec_imp_exists digest
  rw [prepared,bind_ok]
  have length : d.deref.length=p.m.val := by rw [vec_deref_length]; cases family <;> exact len
  step with digest_fields family p pn sk pk r d.deref length as ⟨fields,sig⟩
  simp only [WP.spec_ok,Option.map_some,Spec.slhSign,short,ite_false,Option.some.injEq,Spec.slhSignInternal]
  simpa only [signatureBody,digestAddress,block sk 0 b0,block prf 1 b1,block pk 2 b2,block root 3 b3,hr,vec_deref_val,hd] using sig

/-- The returned bytes verify the message-level postcondition for every
    public call whose executed prefix supplied these exact operands. -/
def MessageFields.PublicResult (f : MessageFields N) (family : family.HashFamily) (p : params.Params)
    (out : Spec.Bytes) : Prop :=
  ∀ (msg ctx key : Slice U8) (rnd : Array U8 N), key.length=4*N.val →
    (family=.Sha2 → Room msg.length (msgSlack N.val+257)) →
    messagePrefix family p msg ctx key rnd=ok (some f) →
    some out=Spec.slhSign (Public.familyParams p family) (bytes msg.val) (bytes ctx.val) (bytes key.val) (bytes rnd.val)

theorem MessageFields.public_result (f : MessageFields N) (family : family.HashFamily)
    (p : params.Params) (pn : PN (toSlhParams p) N) (out : Spec.Bytes) (signature : out=f.signature p) :
    f.PublicResult family p out := by
  intro msg ctx key rnd size room ready
  have checked := message_prefix family p pn msg ctx key rnd size room
  rw [ready,WP.spec_ok] at checked
  exact signature ▸ checked

end CacheopsRust.cache.parallelSign
