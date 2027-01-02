import Release.VerifyRows
import Release.Reject
import Release.Ball
import Release.Message

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open module_lattice.algebra ml_dsa.verifying.VerifyingKeyMlDsa65
namespace MlRelease65
open MlRelease
open Wire VerifyRow
open DecodeStrict hiding wire

set_option maxHeartbeats 1300000
set_option maxRecDepth 4500

private def framed (msg ctx : Slice U8) : Bytes :=
  [0,UInt8.ofNat (bytes ctx).length] ++ bytes ctx ++ bytes msg

private def answer (key message : Bytes) (pk : PublicKey) (sig : Signature)
    (m : Matrix.Ref) (c : Spec.Ntt.Poly) : Bool :=
  let tr := Spec.Keccak.shake256 key 64
  let mu := Spec.Keccak.shake256 (tr ++ message) 64
  let z := sig.z.map (fun p => Spec.Ntt.ntt (p.map intToModQ))
  let ws := w1 pk m z (Spec.Ntt.ntt c) sig.h
  sig.cTilde == Spec.Keccak.shake256 (mu ++ w1Encode mlDsa65 ws) mlDsa65.lambdaBytes

private theorem spec_result (key message sig : Bytes) (pk : PublicKey) (s : Signature)
    (hp : decodePk mlDsa65 key = some pk) (hs : checked mlDsa65 sig = some s) :
    verifyInternal mlDsa65 key message sig =
      match expandA mlDsa65 pk.rho, sampleInBall s.cTilde mlDsa65.tau with
      | some a, some c => answer key message pk s a c
      | _, _ => false := by
  unfold checked at hs
  cases e : decodeSig mlDsa65 sig with
  | none => rw [e] at hs;cases hs
  | some s' =>
    rw [e,Option.filter] at hs
    split at hs
    · rename_i h
      obtain rfl := Option.some.inj hs
      rw [verifyInternal,hp,e]
      simp only [h,Bool.not_true,Bool.false_eq_true,↓reduceIte]
      cases expandA mlDsa65 pk.rho <;> cases sampleInBall s'.cTilde mlDsa65.tau <;> rfl
    · cases hs

private theorem representative (tr : Array U8 64#usize) (ctx msg : Slice U8) :
    ∃ mb mu, ml_dsa.MuBuilder.new tr.to_slice ctx = ok mb ∧
      ml_dsa.MuBuilder.message mb (Array.make 1#usize [msg]).to_slice = ok mu ∧
      wire mu = Spec.Keccak.shake256 (wire tr ++ framed msg ctx) 64 := by
  obtain ⟨mb,mu,hm,hu,eu⟩ := mu_refines tr.to_slice ctx (Array.make 1#usize [msg]).to_slice
  refine ⟨mb,mu,hm,hu,?_⟩
  rw [wire,eu,framed,bytes,Array.val_to_slice,Array.val_to_slice,Array.make_val,
    List.flatMap_singleton];rfl

private theorem matrix_default : ∃ rows : Matrix.Mat, Mono.ha_default = ok rows := by
  simp [Mono.ha_default,Mono.MonoDefault.default,NttVector,NttPolynomial,Elem]

private theorem execute (key : Array U8 1952#usize) (msg ctx : Slice U8) (sig : Array U8 3309#usize)
    (hc : ¬ 255 < ctx.val.length) (pk : PublicKey) (sigma : ml_dsa.Signature)
    (hd : ml_dsa.SignatureMlDsa65.decode sig = ok (some sigma))
    (hz : ∀ p ∈ sigma.z.inner.val, canonicalPoly p)
    (hrho : pk.rho = (wire key).take 32)
    (hpk : ∀ i, i < 6 → ∀ enc : Slice U8, bytes enc = ((wire key).drop (32+320*i)).take 320 →
      ∀ out, ∃ r, ml_dsa.encode.decode_t1_poly enc out = ok r ∧ canonicalPoly r ∧ residues r = scaled pk i)
    (m : Matrix.Ref) (c : Spec.Ntt.Poly)
    (ha : expandA mlDsa65 pk.rho = some m)
    (hb : sampleInBall (wire sigma.c_tilde) mlDsa65.tau = some c) :
    verify65 key msg ctx sig = ok (answer (wire key) (framed msg ctx) pk (sigView65 sigma) m c) := by
  obtain ⟨rho,t1,hk,er,et⟩ := split_vk65 key
  obtain ⟨init,hi⟩ := matrix_default
  have e : bytes rho.to_slice = pk.rho := by rw [bytes,Array.val_to_slice,hrho]; exact er
  obtain ⟨tr,rows,he,etr,cr,em⟩ := Matrix.expand_refines rho.to_slice key.to_slice init m
    (by rw [e];exact ha)
  obtain ⟨mb,mu,hm,hu,eu⟩ := representative tr ctx msg
  have ect : bytes sigma.c_tilde.to_slice = wire sigma.c_tilde := by
    rw [bytes,Array.val_to_slice]; rfl
  have ball := (congrArg (fun t => sampleInBall t mlDsa65.tau) ect).trans hb
  obtain ⟨cp,hs,cc,ec⟩ := Ball.sample_in_ball_refines sigma.c_tilde.to_slice c ball
  obtain ⟨z,hv,cv,ev⟩ := vector_refines sigma.z.inner hz
  obtain ⟨ch,hch,cch,ech⟩ := challenge_ntt cp cc
  obtain ⟨t,ht⟩ := poly_default
  obtain ⟨d,hn⟩ := ntt_default
  have inputs : Inputs (wire key) pk rows z ch := ⟨hpk,cr,cv,cch⟩
  have go := VerifyRow.check _ _ _ _ _ inputs sigma.h mu sigma.c_tilde t1 et t d
  have ekey : bytes key.to_slice = wire key := by rw [bytes,Array.val_to_slice];rfl
  have emat : matrixView rows = m := em
  rw [ekey] at etr
  rw [eu,etr,rowsW,emat,ev,ech,ec] at go
  have hctx : ¬ ctx.len > 255#usize := by change ¬ ctx.len.val > 255;simpa [Slice.len] using hc
  rw [verify65,verify_encoded_with_context,ite_eq_right hctx,hd,bind_ok]
  dsimp only
  apply bind_step hk
  apply bind_step hi
  simp only [Mono.ha_as_slice,bind_ok,lift,has_avx512,Bool.false_eq_true,↓reduceIte,
    module_lattice.maybe_box.MaybeBox_3.Insts.CoreOpsDerefDeref.deref,
    typenum.uint.UInt_27.Insts.TypenumMarker_traitsUnsigned.USIZE]
  apply bind_step he
  apply bind_step hm
  apply bind_step hu
  apply bind_step hs
  apply bind_step hv
  apply bind_step hch
  apply bind_step ht
  apply bind_step hn
  simp only [Mono.ha_as_slice,bind_ok] at go
  exact go

/-- A condition on the bounded reference computation only. No premise
mentions execution, intermediate results, or a return value of the MIR. -/
def SamplesComplete (key sig : Bytes) : Prop :=
  ∀ pk s, decodePk mlDsa65 key = some pk → checked mlDsa65 sig = some s →
    ∃ m c, expandA mlDsa65 pk.rho = some m ∧ sampleInBall s.cTilde mlDsa65.tau = some c

/-- End-to-end refinement on the domain where both bounded reference
samplers return a value if reached. The hypothesis is not a fuel bound
for the extracted loops: those loops have no fuel counter. -/
theorem verify65_of_samples (key : Array U8 1952#usize) (msg ctx : Slice U8) (sig : Array U8 3309#usize)
    (samples : SamplesComplete (wire key) (wire sig)) :
    verify65 key msg ctx sig = ok (verify mlDsa65 (wire key) (bytes msg) (bytes ctx) (wire sig)) := by
  by_cases hc : 255 < ctx.val.length
  · exact verify_overlong _ _ _ _ hc
  obtain ⟨o,hd,eo,hz⟩ := sig65_canonical z65_agrees sig
  cases o with
  | none => exact (verify_rejected_signature key msg ctx sig eo.symm).1
  | some sigma =>
    obtain ⟨pk,hp,hr,hpk⟩ := pk65_refines key
    have hs : checked mlDsa65 (wire sig) = some (sigView65 sigma) := eo.symm
    obtain ⟨m,c,ha,hb⟩ := samples pk _ hp hs
    have hctx : ¬ (bytes ctx).length > 255 := by simpa [bytes] using hc
    rw [verify,ite_eq_right hctx]
    change verify65 key msg ctx sig = ok (verifyInternal mlDsa65 (wire key) (framed msg ctx) (wire sig))
    have hpkDecoded : decodePk mlDsa65 (wire key) = some pk := hp
    rw [spec_result _ _ _ _ _ hpkDecoded hs,ha,hb]
    exact execute key msg ctx sig hc pk sigma hd (hz sigma rfl) hr hpk m c ha hb

theorem samples_of_acceptance (key msg ctx sig : Bytes)
    (h : verify mlDsa65 key msg ctx sig = true) : SamplesComplete key sig := by
  intro pk s hp hs
  rw [verify] at h
  split at h
  · cases h
  · rw [spec_result _ _ _ _ _ hp hs] at h
    cases ha : expandA mlDsa65 pk.rho with
    | none => rw [ha] at h; cases h
    | some m =>
      cases hb : sampleInBall s.cTilde mlDsa65.tau with
      | none => rw [ha,hb] at h; cases h
      | some c => exact ⟨m,c,rfl,rfl⟩

/-- Reference acceptance itself implies that no bounded draw failed.
This direction therefore needs no sampling hypothesis. -/
theorem verify65_accepts (key : Array U8 1952#usize) (msg ctx : Slice U8) (sig : Array U8 3309#usize)
    (h : verify mlDsa65 (wire key) (bytes msg) (bytes ctx) (wire sig) = true) :
    verify65 key msg ctx sig = ok true := by
  have samples := samples_of_acceptance _ _ _ _ h
  rw [verify65_of_samples _ _ _ _ samples,h]

end MlRelease65
