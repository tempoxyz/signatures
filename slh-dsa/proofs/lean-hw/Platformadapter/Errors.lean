import Facade.Sign
open Aeneas Aeneas.Std Result
open slh_dsa

namespace slh_dsa.Kat

def ContextErrors {P Sk Vk Sig Rand} (C : params.Core P (Std.Array U8 Sk) (Std.Array U8 Vk) (Std.Array U8 Sig) Rand)
    (n : Nat) : Prop :=
  ∀ (sk : signing_key.SigningKey P (Std.Array U8 Sk) (Std.Array U8 Vk) (Std.Array U8 Sig) Rand) (m ctx : Slice U8),
    (∀ r, ctx.length>255 → signing_key.SigningKey.try_sign_with_context C sk m ctx r=ok (.Err ())) ∧
    (∀ r : Slice U8, ctx.length≤255 → r.length≠n →
      signing_key.SigningKey.try_sign_with_context C sk m ctx (some r)=ok (.Err ()))

theorem context_errors {P N Sk Vk Sig Rand}
    (C : params.Core P (Std.Array U8 Sk) (Std.Array U8 Vk) (Std.Array U8 Sig) Rand) (p : _root_.slhdsa.params.Params)
    (skBuf : C.SigningKeyStorageInst.BufferInst=ArrayU8N.Insts.Slh_dsaParamsBuffer Sk)
    (sigBuf : C.SignatureStorageInst.BufferInst=ArrayU8N.Insts.Slh_dsaParamsBuffer Sig)
    (dispatch : ∀ m ctx sk r dest, C.sign m ctx sk r dest=
      _root_.slhdsa.adapter.sign_into (N := N) ⟨{}⟩ p m ctx sk r dest)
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
        (_root_.slhdsa.adapter_sign_into_bad_len (vsp := ⟨{}⟩) p hp joined.deref ctx sk (some r) sig
          (fun h => bad (h.2 r (by simp))))
      exact refused ▸ run
    simp [refuse, signature.error.Error.new]
end slh_dsa.Kat
