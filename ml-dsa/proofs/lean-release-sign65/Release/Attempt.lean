import Release.Low
import Release.Root
import Release.ExpandMask
import Release.W1

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.signing ml_dsa.signing.ExpandedSigningKeyMlDsa65 ml_dsa.crypto
open ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams
open MlDsaGateB.Sampling
namespace MlRelease65.Signing
open DecodeStrict Wire KeyMath
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

def SmallSecret (s : Carry.V) : Prop :=
  s.size = 6 ∧ ∀ i, i < 6 → s[i]!.size = 256 ∧ AllEntries (EtaBounded mlDsa65.eta) s[i]!

def ValidKey (sk : ExpandedSigningKey) : Prop :=
  CanonicalMat sk.A_hat ∧ CanonicalVec sk.s1_hat ∧ CanonicalVec sk.s2_hat ∧
  CanonicalVec sk.t0_hat ∧ SmallSecret (vectorView sk.s2) ∧
  vectorView sk.s2_hat = (vectorView sk.s2).map Spec.Ntt.ntt

def commitment (a : _root_.Array Carry.V) (mu seed : Bytes) (k : Nat) :=
  let y := expandMask mlDsa65 seed k
  let w := matVecInv mlDsa65 a (y.map Spec.Ntt.ntt)
  Spec.Keccak.shake256 (mu ++ w1Encode mlDsa65 (highBitsVec mlDsa65 w)) mlDsa65.lambdaBytes

private theorem small (s : Carry.V) (hs : SmallSecret s) (ct : Bytes) (c : Spec.Ntt.Poly)
    (hc : sampleInBall ct mlDsa65.tau = some c) :
    Carry.Small (scalarVecInv (Spec.Ntt.ntt c) (s.map Spec.Ntt.ntt)) := by
  intro i hi j hj
  rw [scalarVecInv,MlDsaGateB.PolyAlg.getElem!_map _ _ i (by simp [hs.1,hi]),
    MlDsaGateB.PolyAlg.getElem!_map _ _ i (by rw [hs.1];exact hi)]
  exact MlDsaGateB.SignCorrect.cs_bound mlDsa65 (.inr (.inl rfl)) ct c s[i]! hc
    (hs.2 i hi).1 (hs.2 i hi).2 j hj

private theorem bounded_z (z : VecL) (cz : CanonicalVec z) (hz : normLt (vectorView z) 524092 = true) :
    Codec.All (Codec.inRange 524287 524288) z := by
  simp only [normLt,vectorView,List.all_toArray,List.all_map,Function.comp_def,residues,
    List.all_eq_true,decide_eq_true_eq] at hz
  intro p hp x hx
  have b := hz p hp x hx
  exact ⟨cz _ hp _ hx,by omega,by omega⟩

private theorem params : GAMMA1_MINUS_BETA = ok 524092#u32 ∧ GAMMA2_MINUS_BETA = ok 261692#u32 := by
  have e : UScalar.cast .U32 ml_dsa.MlDsa65.Insts.Ml_dsaParamParameterSet.TAU = 49#u32 := by
    apply UScalar.eq_of_val_eq
    rw [ml_dsa.MlDsa65.Insts.Ml_dsaParamParameterSet.TAU]
    change (BitVec.setWidth 32 (49#usize).bv).toNat = 49
    rw [BitVec.toNat_setWidth,show (49#usize).bv.toNat = 49 by rfl]
  have beta : ml_dsa.param.ParameterSet.BETA.default = ok 196#u32 := by
    rw [ml_dsa.param.ParameterSet.BETA.default,e,lift,bind_ok,
      typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.U32];rfl
  rw [GAMMA1_MINUS_BETA,GAMMA2_MINUS_BETA,beta,bind_ok,bind_ok,
    typenum.uint.UInt_49.Insts.TypenumMarker_traitsUnsigned.U32,
    typenum.uint.UInt_73.Insts.TypenumMarker_traitsUnsigned.U32]
  exact ⟨rfl,rfl⟩

abbrev Flow := ControlFlow (Iter × Vec × Option Pool) (core.result.Result ml_dsa.Signature signature.error.Error)

/-- The observable consequences of the generated body's two exits. -/
def Matches (i : Nat) (body : Result Flow) : Option Bytes → Prop
  | none => ∃ d, body = ok (.cont (atAttempt (i+1),d,none))
  | some sig => ∃ s out, body = ok (.done (.Ok s)) ∧
      ml_dsa.SignatureMlDsa65.encode s = ok out ∧ wire out = sig

/-- One complete pass through the release loop, including short-circuit
rejections, direct mask expansion and the successful return. -/
theorem attempt_refines (sk : ExpandedSigningKey) (valid : ValidKey sk)
    (ss : ShakeState) (hs : ShakeState.Insts.CoreDefaultDefault.default = ok ss)
    (mu seed : Long) (i : Nat) (hi : i < 13107) (d : Vec)
    (draw : ∃ c, sampleInBall (commitment (matrixView sk.A_hat) (wire mu) (wire seed) (5*i))
      mlDsa65.tau = some c) :
    Matches i (try_raw_sign_mu_loop.body ss sk.s1_hat sk.s2_hat sk.t0_hat sk.A_hat
      mu seed (atAttempt i) d none)
      (signAttempt mlDsa65 (matrixView sk.A_hat) (vectorView sk.s1_hat) (vectorView sk.s2_hat)
        (vectorView sk.t0_hat) (wire mu) (wire seed) (5*i)) := by
  obtain ⟨cm,c1,c2,ct,eta,s2⟩ := valid
  have ws (a : Long) : bytes a.to_slice = wire a := by rw [bytes,Array.val_to_slice];rfl
  obtain ⟨y,hy,cy,ey⟩ := Mask.expand_refines seed.to_slice i hi
  rw [ws] at ey
  obtain ⟨yh,hyh,cyh,eyh⟩ := vector_refines y cy
  obtain ⟨w,hw,cw,ew⟩ := mat_vec_refines sk.A_hat yh cm cyh
  obtain ⟨high,low,hd,cHigh,cLow,eHigh,eLow⟩ := Split.decompose_refines d w cw
  obtain ⟨packed,hpack,epack⟩ := w1_refines high cHigh
  obtain ⟨s,u,v,challenge,last,hdef,hu,hv,hch,ech⟩ := challenge_refines mu packed
  have eqs := Result.ok_injective (hdef.symm.trans hs)
  subst s
  obtain ⟨cp,draw⟩ := draw
  have eqch : commitment (matrixView sk.A_hat) (wire mu) (wire seed) (5*i) = wire challenge := by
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
  let reject : Result Flow := ok (.cont (atAttempt (i+1),high,none))
  have reject_ok : Matches i reject none := ⟨high,rfl⟩
  have run : try_raw_sign_mu_loop.body ss sk.s1_hat sk.s2_hat sk.t0_hat sk.A_hat
      mu seed (atAttempt i) d none =
      (if normLt (vectorView z) 524092 = true then
        if normLt (vectorView r) 261692 = true then
          if normLt (vectorView t) 261888 = true then
            if hintWeight (HintPack.view hint) > 55 then reject else ok (.done (.Ok sig))
          else reject
        else reject
      else reject) := by as_aux_lemma =>
    rw [try_raw_sign_mu_loop.body,nonces_next i hi,Sponge.bind_pair]
    dsimp only
    rw [Mono.ha_as_slice,bind_ok,hy,bind_ok,Sponge.bind_pair]
    rw [hyh,bind_ok,hw,bind_ok,hd,Sponge.bind_pair]
    rw [hpack,bind_ok,Mono.ha_as_slice,bind_ok,hu,bind_ok,Mono.ha_as_slice,bind_ok,hv,bind_ok]
    rw [hch,Sponge.bind_pair]
    simp only [Mono.ha_as_slice,bind_ok,hc,hch',hz,params.1,
      Norm.norm_refines z 524092#u32 cz (by decide) (by decide),hr,params.2,
      Norm.norm_refinesK r 261692#u32 cr (by decide) (by decide) ]
    simp only [ht,Sponge.bind_pair]
    simp only [hh,bind_ok,
      typenum.uint.UInt_73.Insts.TypenumMarker_traitsUnsigned.U32,
      Norm.norm_refinesK t 261888#u32 ct' (by decide) (by decide),hweight,
      typenum.uint.UInt_88.Insts.TypenumMarker_traitsUnsigned.USIZE]
    have gt : weight > 55#usize ↔ hintWeight (HintPack.view hint) > 55 := by
      change weight.val > 55 ↔ _
      rw [eweight]
    simp only [gt,module_lattice.maybe_box.MaybeBox_1VectorBaseFieldUInt_18UInt_4UInt_5UTermB1B0B1UInt_19UInt_20UInt_17UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.new,bind_ok,show (524092#u32).val = 524092 by rfl,
      show (261692#u32).val = 261692 by rfl,show (261888#u32).val = 261888 by rfl]
    cases normLt (vectorView z) 524092 <;> cases normLt (vectorView r) 261692 <;>
      cases normLt (vectorView t) 261888 <;> rfl
  rw [run]
  let b := scalarVecInv (residues ch) (vectorView sk.s2_hat)
  have cb : Carry.Valid b := by
    obtain ⟨b',_,c',e'⟩ := scalar_refines ch sk.s2_hat cch c2
    unfold b;rw [← e'];exact Carry.valid_view b' c'
  have sb : Carry.Small b := by
    unfold b
    rw [ech',s2]
    exact small _ eta _ _ draw
  have check : normLt (vectorView r) 261692 =
      intNormLt (lowBitsVec mlDsa65 (diff (vectorView w) b)) 261692 := by
    rw [er,eLow]
    exact Carry.low_check _ _ (Carry.valid_view _ cw) cb sb
  unfold signAttempt
  dsimp only
  rw [← ey,← eyh,← ew]
  have hash : Spec.Keccak.shake256 (wire mu ++ w1Encode mlDsa65
      (highBitsVec mlDsa65 (vectorView w))) mlDsa65.lambdaBytes = wire challenge := by
    rw [ech,epack,eHigh]
  rw [hash,draw]
  dsimp only
  rw [← ech',← et]
  let hints := makeHintVec mlDsa65 ((vectorView t).map fun poly => poly.map negModQ)
    (sum (diff (vectorView w) b) (vectorView t))
  have es : sumL (vectorView y) (scalarVecInv (residues ch) (vectorView sk.s1_hat)) =
      vectorView z := ez.symm
  have check' := check
  unfold sumL at es
  unfold diff b at check'
  rw [es,
    show mlDsa65.gamma1 - mlDsa65.beta = 524092 by rfl,
    show mlDsa65.gamma2 - mlDsa65.beta = 261692 by rfl,← check',
    show mlDsa65.gamma2 = 261888 by rfl,show mlDsa65.omega = 55 by rfl]
  cases zOk : normLt (vectorView z) 524092 with
  | false => exact reject_ok
  | true =>
    cases rOk : normLt (vectorView r) 261692 with
    | false => exact reject_ok
    | true =>
      simp only [Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte]
      cases tOk : normLt (vectorView t) 261888 with
      | false => exact reject_ok
      | true =>
        have agree : HintPack.view hint = hints := by
          rw [eh,el,er,eLow,eHigh]
          exact Carry.hint_eq _ _ _ (Carry.valid_view _ cw) cb (Carry.valid_view _ ct') sb
            (check.symm.trans rOk) tOk
        unfold hints sum diff b at agree
        rw [← agree]
        by_cases limit : hintWeight (HintPack.view hint) > 55
        · simp only [limit,↓reduceIte,decide_true,Bool.or_true];exact reject_ok
        · have bound : hintWeight (HintPack.view hint) ≤ mlDsa65.omega := Nat.le_of_not_gt limit
          obtain ⟨out,hout,eout⟩ := encode_sig_refines sig (bounded_z z cz zOk) bound
          simp only [limit,↓reduceIte,decide_false,Bool.not_true,Bool.false_or,Bool.false_eq_true]
          exact ⟨sig,out,rfl,hout,eout⟩

end MlRelease65.Signing
