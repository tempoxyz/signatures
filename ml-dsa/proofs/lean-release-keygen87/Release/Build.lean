import Release.Cache

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.signing ml_dsa.verifying ml_dsa.crypto ml_dsa.sampling ml_dsa.algebra
open NttMatrixUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_29UInt_30UInt_5UTermB1B1B1
open module_lattice.algebra module_lattice.algebra.Vector_1.Insts.Ml_dsaAlgebraAlgebraExt
open ml_dsa.signing.ExpandedSigningKey.Insts.SignatureKeypairKeypair
namespace MlRelease.Build
open Wire DecodeStrict Power KeyMath Seeds
set_option maxHeartbeats 1250000
set_option maxRecDepth 5000

abbrev Public := Array U8 2592#usize
abbrev Private := Array U8 4896#usize

/-- The no-allocation API recomputes the verifying key. The cache is
populated, but the returned encoding uses only ρ and the high rows. -/
theorem recover (e : ExpandedSigningKey) (u t x y : Vec) (pk : Public)
    (hm : mul_ntt_inverse e.A_hat e.s1_hat = ok u)
    (ha : add_assign u e.s2 = ok t) (hp : power2round t = ok (x,y))
    (hx : All High x) (he : VerifyingKeyMlDsa87.encode_internal e.rho x = ok pk) :
    ∃ vk, verifying_key e = ok vk ∧ VerifyingKeyMlDsa87.encode vk = ok pk := by
  obtain ⟨s,v,tr,last,hs,hv,hr,_⟩ := Matrix.tr_refines pk.to_slice
  have hh : VerifyingKeyMlDsa87.hash_encoding e.rho x = ok tr := by
    rw [VerifyingKeyMlDsa87.hash_encoding,he,bind_ok,hs,bind_ok,Mono.ha_as_slice,
      bind_ok,hv,bind_ok,hr,Sponge.bind_pair]
  obtain ⟨vk,hvk,er,ex⟩ := Cache.new_key e.rho x hx e.A_hat tr
  refine ⟨vk,?_,?_⟩
  · rw [verifying_key,hm,bind_ok,ha,bind_ok,hp,Sponge.bind_pair,hh,bind_ok,
      ha_clone_u8_ok,bind_ok,Cache.clone_matrix,bind_ok,hvk]
  · rw [VerifyingKeyMlDsa87.encode,module_lattice.maybe_box.MaybeBox_3.Insts.CoreOpsDerefDeref.deref,
      bind_ok,er,ex,he]

theorem root (xi : Seed) (rho : Seed) (rhop : Long) (key : Seed)
    (m : NttMatrix) (x : module_lattice.algebra.Vector) (y : Vec) (xh : NttVector)
    (u t highPart lowPart : Vec) (pk : Public)
    (s a b c d f g : ShakeState)
    (hs : ShakeState.Insts.CoreDefaultDefault.default = ok s)
    (ha : ShakeStateShake136.absorb s xi.to_slice = ok a)
    (hb : ShakeStateShake136.absorb a Seeds.rowsByte = ok b)
    (hc : ShakeStateShake136.absorb b Seeds.colsByte = ok c)
    (hd : ShakeStateShake136.squeeze_new c = ok (rho,d))
    (hf : ShakeStateShake136.squeeze_new_1 d = ok (rhop,f))
    (hg : ShakeStateShake136.squeeze_new f = ok (key,g))
    (hm : expand_a rho.to_slice = ok m)
    (hxy : expand_s_pair rhop.to_slice .Two = ok (x,y))
    (cx : Codec.SmallVec x) (cy : Codec.SmallVec y)
    (ht : ml_dsa.ntt.ntt_vector x = ok xh)
    (hu : mul_ntt_inverse m xh = ok u)
    (hadd : add_assign u y = ok t)
    (hp : power2round t = ok (highPart,lowPart))
    (ch : All High highPart) (cl : All Low lowPart)
    (hpk : VerifyingKeyMlDsa87.encode_internal rho highPart = ok pk) :
    ∃ sk, keygen87 xi = ok (pk,sk) ∧
      wire (sk : Private) = encodeSk mlDsa87 (wire rho) (wire key)
        (Spec.Keccak.shake256 (wire pk) 64) (vectorView x) (vectorView y) (vectorView lowPart) := by
  obtain ⟨s',v,tr,last,hs',hv,hr,er⟩ := Matrix.tr_refines pk.to_slice
  have se := Result.ok_injective (hs.symm.trans hs')
  subst s'
  obtain ⟨yh,hy,_,_⟩ := vectorK_refines y (fun p h => (cy p h).1)
  obtain ⟨lh,hl,_,_⟩ := vectorK_refines lowPart (fun p h z hz => (cl p h z hz).1)
  let e : ExpandedSigningKey := ⟨rho,key,tr,x,y,lowPart,xh,yh,lh,m⟩
  let skey : SigningKey := ⟨⟨e⟩,⟨xi⟩⟩
  have fromSeed : SigningKeyMlDsa87.from_seed xi = ok skey := by
    simp only [SigningKeyMlDsa87.from_seed,Mono.ha_as_slice,lift,bind_ok,
      typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.U8,
      typenum.uint.UInt_29.Insts.TypenumMarker_traitsUnsigned.U8,
      typenum.uint.UInt_4.Insts.Ml_dsaParamSamplingSize.ETA]
    apply bind_step hs
    apply bind_step ha
    apply bind_step hb
    apply bind_step hc
    apply bind_step hd
    apply bind_step hf
    apply bind_step hg
    apply bind_step hm
    apply bind_step hxy
    apply bind_step ht
    apply bind_step hu
    apply bind_step hadd
    apply bind_step hp
    apply bind_step hpk
    apply bind_step hv
    apply bind_step hr
    apply bind_step hy
    apply bind_step hl
    simp [module_lattice.maybe_box.MaybeBoxExpandedSigningKeyMlDsa87.new,
      module_lattice.maybe_box.MaybeBox_1ArrayU832.new,ha_clone_u8_ok,skey,e]
  obtain ⟨vk,hvk,ev⟩ := recover e u t highPart lowPart pk hu hadd hp ch hpk
  obtain ⟨sk,hsk,esk⟩ := Codec.encode_sk_refines e cx cy cl
  refine ⟨sk,?_,?_⟩
  · rw [keygen87,fromSeed,bind_ok,SigningKeyMlDsa87.expanded_key,
      module_lattice.maybe_box.MaybeBox.Insts.CoreOpsDerefDeref.deref,bind_ok]
    apply bind_step hvk
    apply bind_step ev
    apply bind_step hsk;rfl
  · change wire tr = Spec.Keccak.shake256 (bytes pk.to_slice) 64 at er
    rw [bytes,Array.val_to_slice] at er
    simp only [e,er] at esk
    exact esk

end MlRelease.Build
