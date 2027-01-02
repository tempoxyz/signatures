import Release.Sign

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
namespace SlhSignRelease
open Direct

theorem bind_witness {α β : Type} {a : Result α} {f : α → Result β} {b : β}
    (h : Std.bind a f = ok b) : ∃ x, a = ok x ∧ f x = ok b := by
  cases a with
  | ret x => exact ⟨x, rfl, by rwa [bind_ok] at h⟩
  | vis _ _ => rw [bind_vis] at h; exact False.elim (vis_not_ok h)
  | div => rw [bind_div] at h; exact False.elim (div_not_ok h)

theorem finish_randomizer (k : Key) (s : Suite) (r : Node) (md : Array U8 21#usize)
    (tree : U64) (leaf : U32) (sig : Sig)
    (h : finishSign k s r md tree leaf = ok sig) : sig.randomizer = r := by
  unfold finishSign at h
  obtain ⟨_,_,h⟩ := bind_witness h
  obtain ⟨_,_,h⟩ := bind_witness h
  obtain ⟨_,_,h⟩ := bind_witness h
  rw [← Result.ok_injective h]

/-- The first 16 bytes of any returned signature agree with the public
specification, for both deterministic and randomized inputs. -/
theorem sign_randomizer_refines_fips205 (k : Key) (m ctx : Slice U8) (opt : Option Node)
    (sig : Sig) (h : slh_dsa_gate_b.sign k m ctx (opt.map Array.to_slice) = ok (.Ok sig)) :
    (Spec.Fips205.sign shake_128s (encodeSk (secret k)) (bytes m) (bytes ctx)
      (Split.bytes (opt.getD k.verifying_key.pk_seed))).map (List.take 16) =
        some ((signatureBytes sig).take 16) := by
  by_cases hc : 255 < ctx.val.length
  · rw [sign_context_too_long k m ctx _ hc] at h
    cases Result.ok_injective h
  obtain ⟨s,r,md,tree,leaf,_,_,_,_,_,_,_,call,spec⟩ := sign_prefix k m ctx opt (by omega)
  rw [call] at h
  obtain ⟨out,ho,e⟩ := bind_witness h
  cases Result.ok_injective e
  have er := finish_randomizer k s r md tree leaf sig ho
  rw [spec, Option.map_some, signatureBytes, er, List.append_assoc,
    List.take_left' (node_length r), List.take_left' (node_length r)]

end SlhSignRelease
