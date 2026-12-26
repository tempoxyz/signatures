import PeerEquality.Providers
import PeerEquality.CallerComplete

namespace slhdsa.PeerCall
open Spec

/-- Observations of a complete public session of the pinned RustCrypto caller
model. Verification receives exactly the signature returned by signing. -/
noncomputable def shakeSession (impl : PeerShake.Backend.Implementation) (p : Params)
    (secret prf seed supplied msg ctx : Bytes) (deterministic : Bool) :=
  let c := Providers.nativeShake impl p
  let key := keygen c p secret prf seed
  let rand := if deterministic then none else some supplied
  let sig := signCtx c p key [msg] ctx rand
  (key.bytes,key.public.bytes,sig.map Signature.bytes,sig.any (verifyCtx c p key.public [msg] ctx))

theorem shakeSession_fips (impl : PeerShake.Backend.Implementation) (p : Params)
    (v : p.Valid) (family : p.family=.shake) (secret prf seed supplied msg ctx : Bytes)
    (h₁ : secret.length=p.n) (h₂ : prf.length=p.n) (h₃ : seed.length=p.n) (deterministic : Bool) :
    let keys := slhKeygenInternal p secret prf seed
    shakeSession impl p secret prf seed supplied msg ctx deterministic =
      (keys.1,keys.2,slhSign p msg ctx keys.1 (if deterministic then block p keys.1 2 else supplied),
        decide (ctx.length≤255)) := by
  let c := Providers.nativeShake impl p
  let k := keygen c p secret prf seed
  let rand := if deterministic then none else some supplied
  have laws : ChildLaws c p := by unfold c;rw [Providers.nativeShake_eq];exact Providers.shake_laws p v family
  have shape := key_shape c p v laws.node secret prf seed h₁ h₂ h₃
  have keys := keygen_fips c p laws.node secret prf seed
  have sig := sign_context c p laws (by have := v.d_ge;omega) k shape [msg] ctx rand
  have accepts := round_trip c p laws v secret prf seed h₁ h₂ h₃ (contextParts ctx [msg]) rand
  have verdict : (signCtx c p k [msg] ctx rand).any (verifyCtx c p k.public [msg] ctx)=decide (ctx.length≤255) := by
    by_cases valid : ctx.length≤255 <;> simp [signCtx,verifyCtx,valid,k,accepts]
  have random : rand.getD k.publicSeed=(if deterministic then block p k.bytes 2 else supplied) := by
    cases deterministic <;> simp [rand,key_public_block p k shape]
  change (k.bytes,k.public.bytes,(signCtx c p k [msg] ctx rand).map Signature.bytes,(signCtx c p k [msg] ctx rand).any (verifyCtx c p k.public [msg] ctx)) = _
  simp only [sig,List.flatten_cons,List.flatten_nil,List.append_nil,verdict,random]
  rw [show k.bytes=_ from congrArg Prod.fst keys,show k.public.bytes=_ from congrArg Prod.snd keys]

end slhdsa.PeerCall
