import Platformadapter.Kat
import Platformadapter.Errors
open Aeneas Aeneas.Std Result
open slhdsa (Room msgSlack bytes paramsS PN)
open slh_dsa
namespace slh_dsa.Kat

theorem shake_kat_algorithms {P N Sk Vk Sig Rand}
    (C : params.Core P (Std.Array U8 Sk) (Std.Array U8 Vk) (Std.Array U8 Sig) Rand)
    (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (sklen : Sk.val=4*N.val) (vklen : Vk.val=2*N.val) (siglen : Sig.val=(paramsS p).sigBytes)
    (skBuf : C.SigningKeyStorageInst.BufferInst=ArrayU8N.Insts.Slh_dsaParamsBuffer Sk)
    (vkBuf : C.VerifyingKeyStorageInst.BufferInst=ArrayU8N.Insts.Slh_dsaParamsBuffer Vk)
    (sigBuf : C.SignatureStorageInst.BufferInst=ArrayU8N.Insts.Slh_dsaParamsBuffer Sig)
    (kg : C.keygen_seeds=_root_.slhdsa.shake.adapter.keygen_seeds (N := N) ⟨{}⟩ p)
    (sg : ∀ m sk r dest, C.sign_internal m sk r dest=
      _root_.slhdsa.shake.adapter.sign_internal_into (N := N) ⟨{}⟩ p m sk r dest)
    (vf : C.verify_internal=_root_.slhdsa.shake.adapter.verify_internal (N := N) ⟨{}⟩ p) :
    Algorithms C (_root_.slhdsa.Shake.params p) := by
  have hShakeN : (_root_.slhdsa.Shake.params p).n = N.val := hp.n
  have hv : (_root_.slhdsa.Shake.params p).Valid := _root_.slhdsa.Suite.valid .shake hp
  have hs : Sig.val = (_root_.slhdsa.Shake.params p).sigBytes := siglen
  refine ⟨?_,?_,?_⟩
  · intro a b c ha hb hc
    unfold signing_key.SigningKey.slh_keygen_internal
    rw [skBuf, vkBuf, kg]
    simp only [ArrayU8N.Insts.Slh_dsaParamsBuffer.zeroed, ArrayU8N.Insts.Slh_dsaParamsBuffer.as_mut_slice,
      Array.to_slice_mut, bind_ok, uncurry]
    obtain ⟨⟨ok1, sk, vk⟩, hgen, hok, hbytes⟩ := _root_.slhdsa.spec_imp_exists
      (_root_.slhdsa.Shake.adapter_keygen_seeds_spec (vsp := ⟨{}⟩) p hp a b c
        (Array.repeat Sk 0#u8).to_slice (Array.repeat Vk 0#u8).to_slice
        (ha.trans hp.n) (hb.trans hp.n) (hc.trans hp.n)
        (by simpa [Slice.length] using sklen) (by simpa [Slice.length] using vklen))
    rw [hgen]
    simp only at hok hbytes
    subst hok
    have lengths := congrArg (fun (x : Spec.Bytes × Spec.Bytes) => (x.1.length, x.2.length)) hbytes
    simp only [Spec.slhKeygenInternal, List.length_append, Spec.xmssNode_length _ hv,
      _root_.slhdsa.bytes_length, Prod.mk.injEq] at lengths
    have hn : (_root_.slhdsa.Shake.params p).n = N.val := hp.n
    have la : a.val.length = N.val := ha.trans hp.n
    have lb : b.val.length = N.val := hb.trans hp.n
    have lc : c.val.length = N.val := hc.trans hp.n
    have h1 : sk.val.length = Sk.val := by omega
    have h2 : vk.val.length = Vk.val := by omega
    simpa only [massert, ↓reduceIte, bind_ok, uncurry, WP.spec_ok, keyBytes, Array.from_slice_val _ _ h1,
      Array.from_slice_val _ _ h2] using hbytes
  · intro sk parts rnd valid room
    unfold signing_key.SigningKey.slh_sign_internal
    rw [skBuf,sigBuf]
    have fits := room.1
    obtain ⟨m,join,mval⟩ := _root_.slhdsa.spec_imp_exists (multipart.join_spec parts (by omega))
    rw [join]
    simp only [ArrayU8N.Insts.Slh_dsaParamsBuffer.zeroed,ArrayU8N.Insts.Slh_dsaParamsBuffer.as_slice,
      ArrayU8N.Insts.Slh_dsaParamsBuffer.as_mut_slice,Array.to_slice_mut,bind_ok,uncurry,sg]
    have validRnd : ∀ r ∈ rnd, r.length = N.val := fun r hr => (valid r hr).trans hp.n
    obtain ⟨⟨ok1, out⟩, eq, hok, data⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.Shake.adapter_sign_internal_into_spec (vsp := ⟨{}⟩) p hp m.deref
      sk.bytes.to_slice rnd (Array.repeat Sig 0#u8).to_slice
      (by simpa [Slice.length] using sklen) (by simpa [Slice.length] using siglen) validRnd
      (by simpa only [Slice.length,_root_.slhdsa.vec_deref_val,mval,hShakeN] using room))
    rw [eq]
    simp only at hok data
    subst hok
    simp only [_root_.slhdsa.vec_deref_val,Array.val_to_slice,mval] at data
    have sized := congrArg List.length data
    rw [_root_.slhdsa.bytes_length,Spec.slhSignInternal_length _ hv,←hs] at sized
    have hval : ((Array.repeat Sig 0#u8).from_slice out).val = out.val :=
      Array.from_slice_val _ _ (by simpa [Slice.length] using sized)
    simp only [massert, bind_ok]
    cases rnd <;> simp [_root_.slhdsa.randS, hval, data, Spec.block, _root_.slhdsa.Shake.params]
  · intro pk parts sig room
    unfold verifying_key.VerifyingKey.slh_verify_internal
    have fits := room.1
    obtain ⟨m,join,mval⟩ := _root_.slhdsa.spec_imp_exists (multipart.join_spec parts (by omega))
    rw [join,vkBuf,sigBuf]
    simp only [ArrayU8N.Insts.Slh_dsaParamsBuffer.as_slice,bind_ok,vf]
    obtain ⟨b,eq,correct⟩ := _root_.slhdsa.spec_imp_exists (_root_.slhdsa.Shake.adapter_verify_internal_spec (vsp := ⟨{}⟩) p hp m.deref
      sig.bytes.to_slice pk.bytes.to_slice
      (by simpa only [Slice.length,_root_.slhdsa.vec_deref_val,mval,hShakeN] using room))
    have pklen : pk.bytes.to_slice.length = 2 * N.val := by simpa [Slice.length] using vklen
    simp only [pklen, decide_true, Bool.true_and, _root_.slhdsa.vec_deref_val, Array.val_to_slice, mval] at correct
    rw [eq, ←correct]
    cases b <;> simp [core.bool.Bool.then_some, signature.error.Error.new,Std.core.option.Option.ok_or]

theorem shake_context_errors {P N Sk Vk Sig Rand}
    (C : params.Core P (Std.Array U8 Sk) (Std.Array U8 Vk) (Std.Array U8 Sig) Rand) (p : _root_.slhdsa.params.Params)
    (skBuf : C.SigningKeyStorageInst.BufferInst=ArrayU8N.Insts.Slh_dsaParamsBuffer Sk)
    (sigBuf : C.SignatureStorageInst.BufferInst=ArrayU8N.Insts.Slh_dsaParamsBuffer Sig)
    (dispatch : ∀ m ctx sk r dest, C.sign m ctx sk r dest=
      _root_.slhdsa.shake.adapter.sign_into (N := N) ⟨{}⟩ p m ctx sk r dest)
    (hp : _root_.slhdsa.PN p N) :
    ContextErrors C N.val := by
  intro key m ctx
  let parts := (Array.make 1#usize [m]).to_slice
  have fit : (parts.val.flatMap (·.val)).length≤Usize.max := by simpa [parts,Array.make] using m.property
  obtain ⟨joined,join,_⟩ := _root_.slhdsa.spec_imp_exists (multipart.join_spec parts fit)
  constructor
  all_goals intro r hc
  all_goals unfold signing_key.SigningKey.try_sign_with_context signing_key.SigningKey.raw_try_sign_with_context
  all_goals simp only [lift,bind_ok,skBuf,sigBuf,ArrayU8N.Insts.Slh_dsaParamsBuffer.zeroed,
    ArrayU8N.Insts.Slh_dsaParamsBuffer.as_slice,ArrayU8N.Insts.Slh_dsaParamsBuffer.as_mut_slice,
    Array.to_slice_mut,uncurry]
  · have hgt : ctx.len > 255#usize := by scalar_tac
    simp [hgt, signature.error.Error.new]
  · intro bad
    have hnot : ¬ ctx.len > 255#usize := by scalar_tac
    simp only [hnot, ite_false]
    rw [join]
    simp only [bind_ok, dispatch]
    have refuse : ∀ sk sig, _ = ok (false, sig) := fun sk sig => by
      obtain ⟨out, run, refused⟩ := _root_.slhdsa.spec_imp_exists
        (_root_.slhdsa.Shake.adapter_sign_into_bad_len (vsp := ⟨{}⟩) p hp joined.deref ctx sk (some r) sig
          (fun h => bad (h.2 r (by simp))))
      exact refused ▸ run
    simp [refuse, signature.error.Error.new]
local macro "set_checks " alg:ident err:ident coreId:ident pn:ident param:ident spec:ident pEq:ident n:term:max : command => do
  let shape := Lean.mkIdent (pEq.getId.getPrefix ++ `shape)
  let kg := Lean.mkIdent (coreId.getId ++ `keygen_seeds)
  let sign := Lean.mkIdent (coreId.getId ++ `sign_internal)
  let verify := Lean.mkIdent (coreId.getId ++ `verify_internal)
  let context := Lean.mkIdent (coreId.getId ++ `sign)
  `(section
    theorem $alg : Algorithms $coreId $spec := by
      rw [←$pEq:term]
      apply shake_kat_algorithms _ _ $pn (by decide) (by decide) (by rw [$shape:term]; decide) rfl rfl rfl
      · funext a b c sk pk
        change $kg:ident a b c sk pk = _
        unfold $kg:ident
        simp only [$param:term,bind_ok]
      · intro m sk r dest
        change $sign:ident m sk r dest = _
        unfold $sign:ident
        simp only [$param:term, bind_ok]
      · funext m sig pk
        change $verify:ident m sig pk = _
        unfold $verify:ident
        simp [$param:term]
    theorem $err : ContextErrors $coreId (UScalar.val $n) := by
      apply shake_context_errors (N:=$n) $coreId _ rfl rfl _ $pn
      intro m ctx sk r dest
      change $context:ident m ctx sk r dest = _
      unfold $context:ident
      simp only [$param:term, bind_ok]
    end)

set_checks shake_128s_algorithms shake_128s_errors params.Shake128s.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU87856ArrayU816
  _root_.slhdsa.shake_128s.pn slh_dsa.slhdsa.sets.shake_128s.params.PARAMS
  Spec.shake_128s _root_.slhdsa.shake_128s.hP 16#usize

set_checks shake_128f_algorithms shake_128f_errors params.Shake128f.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU817088ArrayU816
  _root_.slhdsa.shake_128f.pn slh_dsa.slhdsa.sets.shake_128f.params.PARAMS
  Spec.shake_128f _root_.slhdsa.shake_128f.hP 16#usize

set_checks shake_192s_algorithms shake_192s_errors params.Shake192s.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU816224ArrayU824
  _root_.slhdsa.shake_192s.pn slh_dsa.slhdsa.sets.shake_192s.params.PARAMS
  Spec.shake_192s _root_.slhdsa.shake_192s.hP 24#usize

set_checks shake_192f_algorithms shake_192f_errors params.Shake192f.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU835664ArrayU824
  _root_.slhdsa.shake_192f.pn slh_dsa.slhdsa.sets.shake_192f.params.PARAMS
  Spec.shake_192f _root_.slhdsa.shake_192f.hP 24#usize

set_checks shake_256s_algorithms shake_256s_errors params.Shake256s.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU829792ArrayU832
  _root_.slhdsa.shake_256s.pn slh_dsa.slhdsa.sets.shake_256s.params.PARAMS
  Spec.shake_256s _root_.slhdsa.shake_256s.hP 32#usize

set_checks shake_256f_algorithms shake_256f_errors params.Shake256f.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU849856ArrayU832
  _root_.slhdsa.shake_256f.pn slh_dsa.slhdsa.sets.shake_256f.params.PARAMS
  Spec.shake_256f _root_.slhdsa.shake_256f.hP 32#usize
end slh_dsa.Kat
