import Release.Fors
import Release.ForsSign
import Release.Randomizer

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
namespace SlhSignRelease
open Direct
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

abbrev ForestSig := slh_dsa.fors.ForsSignature
abbrev HtSig := slh_dsa.hypertree.HypertreeSig
noncomputable abbrev htCall := slh_dsa.hypertree.HypertreeParams.ht_sign.default

/-- Successful reduction of Algorithm 19 through the call of Algorithm 17.
The remaining Rust and FIPS hypertree computations have identical inputs. -/
theorem through_fors (k : Key) (s : Suite) (hs : Prepared s (secret k).pkSeed) (r : Node)
    (md : Array U8 21#usize) (tree : U64) (leaf : U32) :
    ∃ (fs : ForestSig) (pk : Node),
      finishSign k s r md tree leaf =
        Std.bind (htCall s pk k.sk_seed tree leaf) (fun ht => ok ⟨r,fs,ht⟩) ∧
      specSuffix k (Split.bytes md) tree.val leaf.val = forsBytes fs ++
        htSign shake_128s (Split.bytes pk) (secret k).skSeed (secret k).pkSeed tree.val leaf.val := by
  obtain ⟨fs,hf,ef⟩ := fors_sign_refines_fips205 s k.sk_seed _ hs (forsStart tree leaf) rfl md
  obtain ⟨pk,hp,ep⟩ := fors_pk_from_sig_refines s _ hs fs md tree leaf
  have ea : Address.tree (forsStart tree leaf) = ⟨0,tree.val,FORS_TREE,leaf.val,0,0⟩ := by
    simp [Address.tree,forsStart,FORS_TREE]
  rw [ea] at ef
  refine ⟨fs,pk,?_,?_⟩
  · rw [finishSign,hf,bind_ok,hp,bind_ok]
  · unfold specSuffix
    rw [ep,ef]
    rfl

/-- No component laws: both computations reach Algorithm 12, with the
same R, serialized FORS signature, recovered FORS public key and indices. -/
theorem sign_to_hypertree (k : Key) (m ctx : Slice U8) (opt : Option Node)
    (hc : ctx.val.length ≤ 255) :
    ∃ (s : Suite) (r : Node) (fs : ForestSig) (pk : Node) (tree : U64) (leaf : U32),
      Prepared s (secret k).pkSeed ∧ tree.val < 2^54 ∧ leaf.val < 2^9 ∧
      slh_dsa_gate_b.sign k m ctx (opt.map Array.to_slice) =
        Std.bind (Std.bind (htCall s pk k.sk_seed tree leaf) (fun ht => ok (⟨r,fs,ht⟩ : Sig)))
          (fun sig => ok (.Ok sig)) ∧
      Spec.Fips205.sign shake_128s (encodeSk (secret k)) (bytes m) (bytes ctx)
        (Split.bytes (opt.getD k.verifying_key.pk_seed)) =
        some (Split.bytes r ++ forsBytes fs ++
          htSign shake_128s (Split.bytes pk) (secret k).skSeed (secret k).pkSeed tree.val leaf.val) := by
  obtain ⟨s,r,md,tree,leaf,hs,_,_,_,_,bt,bl,h,es⟩ := sign_prefix k m ctx opt hc
  obtain ⟨fs,pk,hf,ef⟩ := through_fors k s hs r md tree leaf
  rw [hf] at h
  rw [ef, ← List.append_assoc] at es
  exact ⟨s,r,fs,pk,tree,leaf,hs,bt,bl,h,es⟩

theorem fors_length (fs : ForestSig) : (forsBytes fs).length = 2912 := by
  unfold forsBytes
  rw [flat_length _ _ 208, Array.property]
  · rfl
  · intro x
    rw [List.length_append, node_length, flat_length _ _ 16 node_length, Array.property]; rfl

theorem take_prefix (r : Node) (fs : ForestSig) (tail : Bytes) :
    (Split.bytes r ++ forsBytes fs ++ tail).take 2928 = Split.bytes r ++ forsBytes fs := by
  have h : (Split.bytes r ++ forsBytes fs).length = 2928 := by
    rw [List.length_append,node_length,fors_length]
  exact List.take_left' h

/-- The entire 2,928-byte R || SIG_FORS prefix of every returned Gate B signature. -/
theorem sign_prefix_refines_fips205 (k : Key) (m ctx : Slice U8) (opt : Option Node)
    (sig : Sig) (h : slh_dsa_gate_b.sign k m ctx (opt.map Array.to_slice) = ok (.Ok sig)) :
    (Spec.Fips205.sign shake_128s (encodeSk (secret k)) (bytes m) (bytes ctx)
      (Split.bytes (opt.getD k.verifying_key.pk_seed))).map (List.take 2928) =
        some ((signatureBytes sig).take 2928) := by
  by_cases hc : 255 < ctx.val.length
  · rw [sign_context_too_long k m ctx _ hc] at h
    cases Result.ok_injective h
  obtain ⟨s,r,fs,pk,tree,leaf,_,_,_,call,spec⟩ := sign_to_hypertree k m ctx opt (by omega)
  rw [call] at h
  obtain ⟨out,ho,e⟩ := bind_witness h
  cases Result.ok_injective e
  obtain ⟨ht,_,eq⟩ := bind_witness ho
  rw [← Result.ok_injective eq,spec,Option.map_some,signatureBytes,take_prefix,take_prefix]

end SlhSignRelease
