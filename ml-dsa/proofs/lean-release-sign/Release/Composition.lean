import Release.Attempt

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.signing ml_dsa.signing.ExpandedSigningKeyMlDsa44 ml_dsa.crypto
namespace MlRelease.Signing
open DecodeStrict Wire KeyMath
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

/-- Representation invariant for Gate B's expanded-key input. The signing
entry does not deserialize a key or generate its cached transforms. -/
def KeyMatches (sk : ExpandedSigningKey) (raw : Bytes) : Prop :=
  decodeSk mlDsa44 raw = some (wire sk.rho,wire sk.K,wire sk.tr,
    vectorView sk.s1,vectorView sk.s2,vectorView sk.t0) ∧
  expandA mlDsa44 (wire sk.rho) = some (matrixView sk.A_hat) ∧
  vectorView sk.s1_hat = (vectorView sk.s1).map Spec.Ntt.ntt ∧
  vectorView sk.s2_hat = (vectorView sk.s2).map Spec.Ntt.ntt ∧
  vectorView sk.t0_hat = (vectorView sk.t0).map Spec.Ntt.ntt

/-- Reference-domain condition. `signAttempt` conflates sampler exhaustion
and ordinary rejection. Only rejected attempts up to the first success
need an extra hypothesis, and it mentions no extracted computation. -/
def DrawsComplete (a : _root_.Array Carry.V) (x y t : Carry.V) (mu seed : Bytes) (fuel : Nat) :=
  ∀ i < fuel, (∀ j ≤ i, signAttempt mlDsa44 a x y t mu seed (4*j) = none) →
    ∃ c, sampleInBall (commitment a mu seed (4*i)) mlDsa44.tau = some c

def SamplesComplete (sk : ExpandedSigningKey) (m : Slice U8) (rnd : Seed) (fuel : Nat) : Prop :=
  let mu := Spec.Keccak.shake256 (wire sk.tr ++ bytes m) 64
  let seed := Spec.Keccak.shake256 (wire sk.K ++ wire rnd ++ mu) 64
  DrawsComplete (matrixView sk.A_hat) (vectorView sk.s1_hat) (vectorView sk.s2_hat)
    (vectorView sk.t0_hat) mu seed fuel

private theorem accepted_draw (a : _root_.Array Carry.V) (x y t : Carry.V) (mu seed : Bytes)
    (k : Nat) (sig : Bytes) (h : signAttempt mlDsa44 a x y t mu seed k = some sig) :
    ∃ c, sampleInBall (commitment a mu seed k) mlDsa44.tau = some c := by
  unfold signAttempt at h
  dsimp only at h
  split at h
  · cases h
  · rename_i c hc
    exact ⟨c,hc⟩

/-- Algorithm 7 on the bounded success domain. The one additional sampling
condition concerns only failed attempts earlier than the winning one. -/
theorem sign_of_samples (sk : ExpandedSigningKey) (raw : Bytes) (m : Slice U8)
    (rnd : Seed) (fuel : Nat) (sig : Bytes)
    (hk : KeyMatches sk raw) (valid : ValidKey sk) (hf : fuel ≤ 16384)
    (samples : SamplesComplete sk m rnd fuel)
    (hs : signInternal mlDsa44 raw (bytes m) (wire rnd) fuel = some sig) :
    ∃ out, sign44 sk m rnd = ok out ∧ wire out = sig := by
  obtain ⟨ss,mu,seed,hd,em,er,root⟩ := sign44_setup sk m rnd
  obtain ⟨dec,mat,hx,hy,ht⟩ := hk
  rw [signInternal,dec] at hs
  simp only [mat,← hx,← hy,← ht,← em,← er] at hs
  rw [signLoop_iff] at hs
  simp only [Nat.zero_add] at hs
  obtain ⟨i,hi,accepted,prior⟩ := hs
  simp only [SamplesComplete,← em,← er] at samples
  let run := fun j d p => try_raw_sign_mu_loop ss (atAttempt j) sk.s1_hat sk.s2_hat sk.t0_hat
    sk.A_hat mu seed d (some p)
  have reach (j : Nat) (hj : j ≤ i) :
      ∃ d p, Mask.Ready (wire seed) j p ∧ run 0 zeroVec emptyPool = run j d p := by
    induction j with
    | zero => exact ⟨_,_,Mask.ready_zero _,rfl⟩
    | succ j ih =>
      obtain ⟨d,p,hp,he⟩ := ih (by omega)
      have draw := samples j (by omega) (fun k h => prior k (by omega))
      have step := attempt_refines sk valid ss hd mu seed j (by omega) d p hp draw
      rw [prior j (by omega),Matches] at step
      obtain ⟨d',p',next,hp'⟩ := step
      refine ⟨d',p',hp',he.trans ?_⟩
      unfold run try_raw_sign_mu_loop
      rw [loop.eq_1];dsimp only;rw [next,bind_ok]
  obtain ⟨d,p,hp,he⟩ := reach i le_rfl
  have last := attempt_refines sk valid ss hd mu seed i (by omega) d p hp
    (accepted_draw _ _ _ _ _ _ _ _ accepted)
  rw [accepted,Matches] at last
  obtain ⟨s,out,done,encoded,eq⟩ := last
  have finish : run i d p = ok (.Ok s) := by
    unfold run try_raw_sign_mu_loop
    rw [loop.eq_1];dsimp only;rw [done,bind_ok]
  have first := he.trans finish
  unfold run at first
  refine ⟨out,?_,eq⟩
  rw [root,first,bind_ok,Mono.result_expect,bind_ok,encoded]

/-- Algorithm 2 with its framing supplied to the extracted internal API. -/
theorem sign_refines_fips204 (sk : ExpandedSigningKey) (raw msg ctx : Bytes)
    (m : Slice U8) (rnd : Seed) (fuel : Nat) (sig : Bytes)
    (frame : bytes m = [0,UInt8.ofNat ctx.length] ++ ctx ++ msg)
    (hk : KeyMatches sk raw) (valid : ValidKey sk) (hf : fuel ≤ 16384)
    (samples : SamplesComplete sk m rnd fuel)
    (hs : sign mlDsa44 raw msg ctx (wire rnd) fuel = some sig) :
    ∃ out, sign44 sk m rnd = ok out ∧ wire out = sig := by
  apply sign_of_samples sk raw m rnd fuel sig hk valid hf samples
  rw [sign] at hs
  split at hs
  · cases hs
  · rw [frame];exact hs

/-- The successful first attempt supplies its own sampler completion. -/
theorem first_attempt (sk : ExpandedSigningKey) (raw : Bytes) (m : Slice U8)
    (rnd : Seed) (sig : Bytes) (hk : KeyMatches sk raw) (valid : ValidKey sk)
    (hs : signInternal mlDsa44 raw (bytes m) (wire rnd) 1 = some sig) :
    ∃ out, sign44 sk m rnd = ok out ∧ wire out = sig := by
  apply sign_of_samples sk raw m rnd 1 sig hk valid (by decide) _ hs
  obtain ⟨dec,mat,hx,hy,ht⟩ := hk
  rw [signInternal,dec] at hs
  simp only [mat,← hx,← hy,← ht] at hs
  rw [signLoop_iff] at hs
  obtain ⟨i,hi,he,_⟩ := hs
  have ei : i = 0 := by omega
  subst i
  intro j hj prior
  exact False.elim (by have e := prior 0 (by omega); simp only [Nat.mul_zero] at e he;rw [e] at he;cases he)

end MlRelease.Signing
