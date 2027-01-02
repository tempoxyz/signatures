import Release.Low
import Release.Root
import Release.Pool
import Release.W1

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.signing ml_dsa.signing.ExpandedSigningKeyMlDsa44 ml_dsa.crypto
open ml_dsa.MlDsa44.Insts.Ml_dsaParamSignatureParams
open MlDsaGateB.Sampling
namespace MlRelease.Signing
open DecodeStrict Wire KeyMath
set_option maxHeartbeats 350000
set_option maxRecDepth 6000

def SmallSecret (s : Carry.V) : Prop :=
  s.size = 4 ∧ ∀ i, i < 4 → s[i]!.size = 256 ∧ AllEntries (EtaBounded mlDsa44.eta) s[i]!

def ValidKey (sk : ExpandedSigningKey) : Prop :=
  CanonicalMat sk.A_hat ∧ CanonicalVec sk.s1_hat ∧ CanonicalVec sk.s2_hat ∧
  CanonicalVec sk.t0_hat ∧ SmallSecret (vectorView sk.s2) ∧
  vectorView sk.s2_hat = (vectorView sk.s2).map Spec.Ntt.ntt

def commitment (a : _root_.Array Carry.V) (mu seed : Bytes) (k : Nat) :=
  let y := expandMask mlDsa44 seed k
  let w := matVecInv mlDsa44 a (y.map Spec.Ntt.ntt)
  Spec.Keccak.shake256 (mu ++ w1Encode mlDsa44 (highBitsVec mlDsa44 w)) mlDsa44.lambdaBytes

private theorem small (s : Carry.V) (hs : SmallSecret s) (ct : Bytes) (c : Spec.Ntt.Poly)
    (hc : sampleInBall ct mlDsa44.tau = some c) :
    Carry.Small (scalarVecInv (Spec.Ntt.ntt c) (s.map Spec.Ntt.ntt)) := by
  intro i hi j hj
  rw [scalarVecInv,MlDsaGateB.PolyAlg.getElem!_map _ _ i (by simp [hs.1,hi]),
    MlDsaGateB.PolyAlg.getElem!_map _ _ i (by rw [hs.1];exact hi)]
  exact MlDsaGateB.SignCorrect.cs_bound mlDsa44 (.inl rfl) ct c s[i]! hc
    (hs.2 i hi).1 (hs.2 i hi).2 j hj

private theorem bounded_z (z : Vec) (cz : CanonicalVec z) (hz : normLt (vectorView z) 130994 = true) :
    Codec.All (Codec.inRange 131071 131072) z := by
  simp only [normLt,vectorView,List.all_toArray,List.all_map,Function.comp_def,residues,
    List.all_eq_true,decide_eq_true_eq] at hz
  intro p hp x hx
  have b := hz p hp x hx
  exact ⟨cz _ hp _ hx,by omega,by omega⟩

private theorem params : GAMMA1_MINUS_BETA = ok 130994#u32 ∧ GAMMA2_MINUS_BETA = ok 95154#u32 := by
  have e : UScalar.cast .U32 ml_dsa.MlDsa44.Insts.Ml_dsaParamParameterSet.TAU = 39#u32 := by
    apply UScalar.eq_of_val_eq
    rw [ml_dsa.MlDsa44.Insts.Ml_dsaParamParameterSet.TAU]
    change (BitVec.setWidth 32 (39#usize).bv).toNat = 39
    rw [BitVec.toNat_setWidth,show (39#usize).bv.toNat = 39 by rfl]
  have beta : ml_dsa.param.ParameterSet.BETA.default = ok 78#u32 := by
    rw [ml_dsa.param.ParameterSet.BETA.default,e,lift,bind_ok,
      typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.U32];rfl
  rw [GAMMA1_MINUS_BETA,GAMMA2_MINUS_BETA,beta,bind_ok,bind_ok,
    typenum.uint.UInt_46.Insts.TypenumMarker_traitsUnsigned.U32,
    typenum.uint.UInt_72.Insts.TypenumMarker_traitsUnsigned.U32]
  exact ⟨rfl,rfl⟩

abbrev Flow := ControlFlow (Iter × Vec × Option Pool) (core.result.Result ml_dsa.Signature signature.error.Error)

/-- The observable consequences of the generated body's two exits. -/
def Matches (seed : Long) (i : Nat) (body : Result Flow) : Option Bytes → Prop
  | none => ∃ d p, body = ok (.cont (atAttempt (i+1),d,some p)) ∧ Mask.Ready (wire seed) (i+1) p
  | some sig => ∃ s out, body = ok (.done (.Ok s)) ∧
      ml_dsa.SignatureMlDsa44.encode s = ok out ∧ wire out = sig

/-- One complete pass through the release loop, including short-circuit
rejections, mask lookahead and the successful return. -/
theorem attempt_refines (sk : ExpandedSigningKey) (valid : ValidKey sk)
    (ss : ShakeState) (hs : ShakeState.Insts.CoreDefaultDefault.default = ok ss)
    (mu seed : Long) (i : Nat) (hi : i < 16384) (d : Vec) (p : Pool)
    (hp : Mask.Ready (wire seed) i p)
    (draw : ∃ c, sampleInBall (commitment (matrixView sk.A_hat) (wire mu) (wire seed) (4*i))
      mlDsa44.tau = some c) :
    Matches seed i (try_raw_sign_mu_loop.body ss sk.s1_hat sk.s2_hat sk.t0_hat sk.A_hat
      mu seed (atAttempt i) d (some p))
      (signAttempt mlDsa44 (matrixView sk.A_hat) (vectorView sk.s1_hat) (vectorView sk.s2_hat)
        (vectorView sk.t0_hat) (wire mu) (wire seed) (4*i)) := by
  obtain ⟨cm,c1,c2,ct,eta,s2⟩ := valid
  have ws (a : Long) : bytes a.to_slice = wire a := by rw [bytes,Array.val_to_slice];rfl
  rw [← ws] at hp
  obtain ⟨y,p',hy,hp',cy,ey⟩ := Mask.next_refines seed.to_slice i hi p hp
  rw [ws] at hp' ey
  obtain ⟨yh,hyh,cyh,eyh⟩ := vector_refines y cy
  obtain ⟨w,hw,cw,ew⟩ := mat_vec_refines sk.A_hat yh cm cyh
  obtain ⟨high,low,hd,cHigh,cLow,eHigh,eLow⟩ := Split.decompose_refines d w cw
  obtain ⟨packed,hpack,epack⟩ := w1_refines high cHigh
  obtain ⟨s,u,v,challenge,last,hdef,hu,hv,hch,ech⟩ := challenge_refines mu packed
  have eqs := Result.ok_injective (hdef.symm.trans hs)
  subst s
  obtain ⟨cp,draw⟩ := draw
  have eqch : commitment (matrixView sk.A_hat) (wire mu) (wire seed) (4*i) = wire challenge := by
    rw [ech,epack,eHigh,ew,eyh,ey];rfl
  rw [eqch] at draw
  obtain ⟨c,ch,hc,hch',cch,ech'⟩ := ball_ntt_refines challenge.to_slice cp
    (by rw [bytes,Array.val_to_slice];exact draw)
  obtain ⟨z,hz,cz,ez⟩ := response_refines y ch sk.s1_hat cy cch c1
  obtain ⟨r,hr,cr,er⟩ := low_bits_refines low ch sk.s2_hat cLow cch c2
  obtain ⟨t,l,ht,ct',cl,et,el⟩ := hint_polynomials_refines r ch sk.t0_hat cr cch ct
  obtain ⟨hint,hh,eh⟩ := Carry.flags_refines l high cl cHigh
  obtain ⟨weight,hweight,eweight⟩ := HintPack.weight_refines hint
  let sig : ml_dsa.Signature := ⟨challenge,⟨z⟩,hint⟩
  let reject : Result Flow := ok (.cont (atAttempt (i+1),high,some p'))
  have reject_ok : Matches seed i reject none := ⟨high,p',rfl,hp'⟩
  have run : try_raw_sign_mu_loop.body ss sk.s1_hat sk.s2_hat sk.t0_hat sk.A_hat
      mu seed (atAttempt i) d (some p) =
      (if normLt (vectorView z) 130994 = true then
        if normLt (vectorView r) 95154 = true then
          if normLt (vectorView t) 95232 = true then
            if hintWeight (HintPack.view hint) > 80 then reject else ok (.done (.Ok sig))
          else reject
        else reject
      else reject) := by as_aux_lemma =>
    rw [try_raw_sign_mu_loop.body,nonces_next i hi,Sponge.bind_pair]
    dsimp only
    rw [Mono.ha_as_slice,bind_ok,hy,Sponge.bind_pair,Sponge.bind_pair]
    rw [hyh,bind_ok,hw,bind_ok,hd,Sponge.bind_pair]
    rw [hpack,bind_ok,Mono.ha_as_slice,bind_ok,hu,bind_ok,Mono.ha_as_slice,bind_ok,hv,bind_ok]
    rw [hch,Sponge.bind_pair]
    simp only [Mono.ha_as_slice,bind_ok,hc,hch',hz,params.1,
      Norm.norm_refines z 130994#u32 cz (by decide) (by decide),hr,params.2,
      Norm.norm_refines r 95154#u32 cr (by decide) (by decide) ]
    simp only [ht,Sponge.bind_pair]
    simp only [hh,bind_ok,
      typenum.uint.UInt_72.Insts.TypenumMarker_traitsUnsigned.U32,
      Norm.norm_refines t 95232#u32 ct' (by decide) (by decide),hweight,
      typenum.uint.UInt_86.Insts.TypenumMarker_traitsUnsigned.USIZE]
    have gt : weight > 80#usize ↔ hintWeight (HintPack.view hint) > 80 := by
      change weight.val > 80 ↔ _
      rw [eweight]
    simp only [gt,module_lattice.maybe_box.MaybeBox_1VectorBaseFieldUInt_3UInt_4UInt_5UTermB1B0B0UInt_16UInt_17UInt_15UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.new,bind_ok,show (130994#u32).val = 130994 by rfl,
      show (95154#u32).val = 95154 by rfl,show (95232#u32).val = 95232 by rfl]
    cases normLt (vectorView z) 130994 <;> cases normLt (vectorView r) 95154 <;>
      cases normLt (vectorView t) 95232 <;> rfl
  rw [run]
  let b := scalarVecInv (residues ch) (vectorView sk.s2_hat)
  have cb : Carry.Valid b := by
    obtain ⟨b',_,c',e'⟩ := scalar_refines ch sk.s2_hat cch c2
    unfold b;rw [← e'];exact Carry.valid_view b' c'
  have sb : Carry.Small b := by
    unfold b
    rw [ech',s2]
    exact small _ eta _ _ draw
  have check : normLt (vectorView r) 95154 =
      intNormLt (lowBitsVec mlDsa44 (diff (vectorView w) b)) 95154 := by
    rw [er,eLow]
    exact Carry.low_check _ _ (Carry.valid_view _ cw) cb sb
  unfold signAttempt
  dsimp only
  rw [← ey,← eyh,← ew]
  have hash : Spec.Keccak.shake256 (wire mu ++ w1Encode mlDsa44
      (highBitsVec mlDsa44 (vectorView w))) mlDsa44.lambdaBytes = wire challenge := by
    rw [ech,epack,eHigh]
  rw [hash,draw]
  dsimp only
  rw [← ech',← et]
  let hints := makeHintVec mlDsa44 ((vectorView t).map fun poly => poly.map negModQ)
    (sum (diff (vectorView w) b) (vectorView t))
  have es : sum (vectorView y) (scalarVecInv (residues ch) (vectorView sk.s1_hat)) =
      vectorView z := ez.symm
  have check' := check
  unfold sum at es
  unfold diff b at check'
  rw [show mlDsa44.l = mlDsa44.k by rfl,es,
    show mlDsa44.gamma1 - mlDsa44.beta = 130994 by rfl,
    show mlDsa44.gamma2 - mlDsa44.beta = 95154 by rfl,← check',
    show mlDsa44.gamma2 = 95232 by rfl,show mlDsa44.omega = 80 by rfl]
  cases zOk : normLt (vectorView z) 130994 with
  | false => exact reject_ok
  | true =>
    cases rOk : normLt (vectorView r) 95154 with
    | false => exact reject_ok
    | true =>
      simp only [Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte]
      cases tOk : normLt (vectorView t) 95232 with
      | false => exact reject_ok
      | true =>
        have agree : HintPack.view hint = hints := by
          rw [eh,el,er,eLow,eHigh]
          exact Carry.hint_eq _ _ _ (Carry.valid_view _ cw) cb (Carry.valid_view _ ct') sb
            (check.symm.trans rOk) tOk
        unfold hints sum diff b at agree
        rw [← agree]
        by_cases limit : hintWeight (HintPack.view hint) > 80
        · simp only [limit,↓reduceIte,decide_true,Bool.or_true];exact reject_ok
        · have bound : hintWeight (HintPack.view hint) ≤ mlDsa44.omega := Nat.le_of_not_gt limit
          obtain ⟨out,hout,eout⟩ := encode_sig_refines sig (bounded_z z cz zOk) bound
          simp only [limit,↓reduceIte,decide_false,Bool.not_true,Bool.false_or,Bool.false_eq_true]
          exact ⟨sig,out,rfl,hout,eout⟩

end MlRelease.Signing
