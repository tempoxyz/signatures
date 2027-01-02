import Release.Build

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
namespace MlRelease65
open MlRelease Wire DecodeStrict Seeds KeyMath Build
set_option maxHeartbeats 1100000
set_option maxRecDepth 5000

/-- A predicate only on the two bounded reference samplers, never an
assumption about the extracted implementation or any of its subroutines. -/
def SamplesComplete (xi : Seed) : Prop :=
  ∃ m x y, expandA mlDsa65 (slice (seeds xi) 0 32) = some m ∧
    expandS mlDsa65 (slice (seeds xi) 32 64) = some (x,y)

private theorem reference (xi : Seed) :
    keyGenInternal mlDsa65 (wire xi) =
      match expandA mlDsa65 (slice (seeds xi) 0 32),
            expandS mlDsa65 (slice (seeds xi) 32 64) with
      | some m, some (x,y) =>
        let parts := power2RoundVec (sum (matVecInv mlDsa65 m (x.map Spec.Ntt.ntt)) y)
        let rho := slice (seeds xi) 0 32
        let pk := encodePk mlDsa65 rho parts.1
        some (pk,encodeSk mlDsa65 rho (slice (seeds xi) 96 32) (Spec.Keccak.shake256 pk 64) x y parts.2)
      | _,_ => none := by
  unfold keyGenInternal
  simp only [show UInt8.ofNat mlDsa65.k = 6 by rfl,show UInt8.ofNat mlDsa65.l = 5 by rfl,
    seeds]
  cases expandA mlDsa65 (slice (Spec.Keccak.shake256 (wire xi ++ [6,5]) 128) 0 32) <;>
    cases expandS mlDsa65 (slice (Spec.Keccak.shake256 (wire xi ++ [6,5]) 128) 32 64) <;> rfl

theorem samples_iff (xi : Seed) :
    SamplesComplete xi ↔ (keyGenInternal mlDsa65 (wire xi)).isSome = true := by
  rw [reference,SamplesComplete]
  cases expandA mlDsa65 (slice (seeds xi) 0 32) <;>
    cases expandS mlDsa65 (slice (seeds xi) 32 64) <;> simp
  exact ⟨_,_,rfl⟩

/-- Algorithm 6 at the unfiltered root, including the serialized expanded
secret key, public key recovery, and the additional cached transforms. -/
theorem keygen65_of_samples (xi : Seed) (h : SamplesComplete xi) :
    ∃ pk sk, keygen65 xi = ok (pk,sk) ∧
      keyGenInternal mlDsa65 (wire xi) = some (wire pk,wire sk) := by
  obtain ⟨m,x,y,hm,hxy⟩ := h
  obtain ⟨s,a,b,c,d,f,g,rho,rhop,key,hs,ha,hb,hc,hd,hf,hg,er,ep,ek⟩ := derive xi
  obtain ⟨mat,hmat,cm,em⟩ := Matrix.expand_refines rho.to_slice m (by
    rw [bytes,Array.val_to_slice];rw [← er] at hm;exact hm)
  obtain ⟨v,w,hvw,cv,cw,ev,ew⟩ := Secret.expand_s_refines rhop.to_slice x y (by
    rw [bytes,Array.val_to_slice];rw [← ep] at hxy;exact hxy)
  obtain ⟨vh,hvh,cvh,evh⟩ := vector_refines v (fun p h => (cv p h).1)
  obtain ⟨u,hu,cu,eu⟩ := mat_vec_refines mat vh cm cvh
  obtain ⟨t,ht,ct,et⟩ := add_refines u w cu (fun p h => (cw p h).1)
  obtain ⟨t1,t0,hp,c1,c0,eq⟩ := Power.power2round_refines t ct
  obtain ⟨pk,hpk,epk⟩ := Codec.encode_pk_refines rho t1 c1
  obtain ⟨sk,hsk,esk⟩ := Build.root xi rho rhop key mat v w vh u t t1 t0 pk s a b c d f g
    hs ha hb hc hd hf hg hmat hvw cv cw hvh hu ht hp c1 c0 hpk
  refine ⟨pk,sk,hsk,?_⟩
  change matrixView mat = m at em
  rw [reference,hm,hxy]
  dsimp only
  rw [← em,← ev,← ew,← evh,← eu,← et,← eq,← er,← ek]
  rw [esk,epk]

/-- Every key pair returned by FIPS 204 is produced byte-for-byte by the
extracted computation. No separate sampler premise is needed. -/
theorem keygen65_refines_fips204 (xi : Seed) (pk sk : Bytes)
    (h : keyGenInternal mlDsa65 (wire xi) = some (pk,sk)) :
    ∃ p s, keygen65 xi = ok (p,s) ∧ wire p = pk ∧ wire s = sk := by
  obtain ⟨p,s,he,eq⟩ := keygen65_of_samples xi ((samples_iff xi).mpr (by rw [h];rfl))
  exact ⟨p,s,he,Prod.mk.inj (Option.some.inj (eq.symm.trans h))⟩

/-- For every seed, the exact graph of the bounded specification is the
graph of the scalar implementation restricted to sampler completion. -/
theorem keygen65_iff (xi : Seed) (pk sk : Bytes) :
    keyGenInternal mlDsa65 (wire xi) = some (pk,sk) ↔
    SamplesComplete xi ∧ ∃ p s, keygen65 xi = ok (p,s) ∧ wire p = pk ∧ wire s = sk := by
  constructor
  · intro h
    exact ⟨(samples_iff xi).mpr (by rw [h];rfl),keygen65_refines_fips204 xi pk sk h⟩
  · rintro ⟨h,p,s,he,rfl,rfl⟩
    obtain ⟨p',s',hr,eq⟩ := keygen65_of_samples xi h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (he.symm.trans hr))
    exact eq

end MlRelease65
