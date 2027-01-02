import Release.T
import Release.Digest

open Aeneas Aeneas.Std Result slh_dsa_gate_a Spec.Keccak Spec.Fips205
open slh_dsa_gate_a.slh_dsa.hashes.shake
open slh_dsa_gate_a.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
namespace SlhRelease
open Direct Sponge Lanes
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

theorem load_seed (seed : Node) :
    ∃ ws, load seed.to_slice (Array.repeat 4#usize 0#u64).to_slice = ok ws ∧
      Array.from_slice (Array.repeat 4#usize 0#u64) ws = seedWords (seed.val.map Wire.byte) := by
  have h : seed.to_slice.val.length = 16 := by simp
  obtain ⟨ws, hw, es, _⟩ := load_absorb_refines_fips205 seed.to_slice zeroSeed State.zero 0
    (.inl h) (by decide) (.inr (by simp [zeroSeed, Slice.from_val]))
  have e := seed_words_loaded seed.to_slice h ws hw es
  simp only [Wire.bytes, Array.val_to_slice] at e
  have he : (Array.repeat 4#usize 0#u64).to_slice = zeroSeed := by
    apply Slice.ext
    simp [Array.repeat, zeroSeed, Slice.from_val]
  refine ⟨ws, by rw [he,hw], ?_⟩
  apply Std.Array.ext
  rw [Array.from_slice_val _ _ (by simp [e]), e]

def highBit := U64.wrapping_shl 128#u64 (IScalar.hcast .U32 56#i32)

theorem prepare_template (seed : Bytes) (hs : seed.length = 16)
    (dst : Slice U64) (back : Slice U64 → Buffer) (src : Slice U64)
    (hd : Mono.array_index_mut_range_to emptyState ⟨2#usize⟩ = ok (dst,back))
    (hr : Mono.array_index_range_to (seedWords seed) ⟨2#usize⟩ = ok src)
    (hc : Mono.slice_copy_from_slice dst src = ok src)
    (he : (state (back src), 8 * (2#usize).val) = absorb 136 seed)
    (n i : Usize) (h : (n = 2#usize ∧ i = 8#usize) ∨ (n = 4#usize ∧ i = 10#usize)) :
    ∃ (f : U64 → Buffer) (w : U64) (g : U64 → Buffer),
      Array.index_usize (back src) i = ok 0#u64 ∧
      Array.index_mut_usize (back src) i = ok (0#u64,f) ∧
      Array.index_usize (f 31#u64) 16#usize = ok w ∧
      Array.index_mut_usize (f 31#u64) 16#usize = ok (w,g) ∧
      template (seedWords seed) 2#usize n = ok (g (w ^^^ highBit)) := by
  have hi : i.val < 17 := by rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have hadd : (Usize.wrapping_add 2#usize ADRS).wrapping_add n = i := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> apply UScalar.eq_of_val_eq <;>
      simp [ADRS, UScalar.size_def] <;> rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  have hsub : Usize.wrapping_sub RATE 1#usize = 16#usize := by
    apply UScalar.eq_of_val_eq; simp [RATE, UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  obtain ⟨v,f,w,g,hv,hf,hw,hg,_⟩ := pad_words (back src) i hi
  have vz : v = 0#u64 := by
    obtain ⟨_, hv', ev⟩ := success (Array.index_usize_spec (back src) i (by simp; omega))
    rw [hv] at hv'
    rw [Result.ok_injective hv', ev]
    apply UScalar.eq_of_val_eq
    change ((back src).val[i.val]'(by simp; omega) |>.bv).toNat = 0
    rw [← lane _ _ (by omega)]
    have es : state (back src) = (absorb 136 seed).1 := congrArg Prod.fst he
    obtain ⟨x,y,eq⟩ := seedShape seed hs.le
    rw [es, eq]
    rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
  subst v
  change Array.index_usize (f 31#u64) 16#usize = ok w at hw
  change Array.index_mut_usize (f 31#u64) 16#usize = ok (w,g) at hg
  refine ⟨f,w,g,hv,hf,hw,hg,?_⟩
  rw [template, default_state, bind_ok, hd, bind_pair, hr, bind_ok, hc, bind_ok]
  simp only [lift, bind_ok, hadd, hsub]
  rw [hf, bind_pair, hw, bind_ok, hg, bind_ok]
  rfl

def Prepared (s : Suite) (seed : Bytes) : Prop :=
  seed.length = 16 ∧ s.pk_seed = seedWords seed ∧
  template (seedWords seed) 2#usize 2#usize = ok s.template_f ∧
  template (seedWords seed) 2#usize 4#usize = ok s.template_h

theorem new_from_pk_seed_refines (seed : Node) :
    ∃ s : Suite, new_from_pk_seed seed = ok s ∧ Prepared s (seed.val.map Wire.byte) := by
  have hs : (seed.val.map Wire.byte).length = 16 := by simp
  obtain ⟨ws, hw, ew⟩ := load_seed seed
  obtain ⟨dst,back,src,hd,hr,hc,he⟩ := seed_copy _ hs
  obtain ⟨f,w,g,hv,hf,hx,hg,ht⟩ :=
    prepare_template _ hs dst back src hd hr hc he 2#usize 8#usize (.inl ⟨rfl,rfl⟩)
  obtain ⟨f',w',g',hv',hf',hx',hg',ht'⟩ :=
    prepare_template _ hs dst back src hd hr hc he 4#usize 10#usize (.inr ⟨rfl,rfl⟩)
  have hsub : Usize.wrapping_sub RATE 1#usize = 16#usize := by
    apply UScalar.eq_of_val_eq; simp [RATE, UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  have addF : (Usize.wrapping_mul 2#usize 2#usize).wrapping_add ADRS = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [ADRS, UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  have addH : (Usize.wrapping_mul 3#usize 2#usize).wrapping_add ADRS = 10#usize := by
    apply UScalar.eq_of_val_eq; simp [ADRS, UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  refine ⟨⟨(),(),seedWords _,⟨⟨(),()⟩⟩,g (w ^^^ highBit),g' (w' ^^^ highBit)⟩,
    ?_, hs, rfl, ht, ht'⟩
  rw [new_from_pk_seed, slh_dsa.verifying_key.PkSeed.Insts.CoreConvertAsRefSliceU8.as_ref,
    Mono.ha_as_slice, bind_ok, lift, Array.to_slice_mut,
    bind_pair, hw, bind_ok, node_words, bind_ok, default_state, bind_ok]
  rw (occs := .pos [1]) [hd]
  rw [bind_pair]
  dsimp only
  rw [ew, hr, bind_ok, hc, bind_ok]
  simp only [lift, bind_ok, addF, addH, hsub, new_portable]
  erw [hv, bind_ok, hf, bind_pair, hx, bind_ok, hg, bind_pair, hd, bind_pair, hc, bind_ok, hv', bind_ok,
    hf', bind_pair, hx', bind_ok, hg', bind_ok]
  rfl

end SlhRelease

namespace SlhRelease
open Direct

/-- Both verifier T calls starting from any 16-byte public seed. -/
theorem t_refines_fips205 (seed : Node) (fr : slh_dsa.address.ForsRoots)
    (wp : slh_dsa.address.WotsPk) (roots : Array Node 14#usize) (chains : Array Node 35#usize) :
    ∃ (s : Suite) (u v : Node), new_from_pk_seed seed = ok s ∧
      t s fr roots = ok u ∧ t_1 s wp chains = ok v ∧
      u.val.map Wire.byte = T shake_128s (seed.val.map Wire.byte) (Address.fors fr)
        ((roots.val.flatMap Array.val).map Wire.byte) ∧
      v.val.map Wire.byte = T shake_128s (seed.val.map Wire.byte) (Address.wots wp)
        ((chains.val.flatMap Array.val).map Wire.byte) := by
  obtain ⟨s,hs,hl,hk,_⟩ := new_from_pk_seed_refines seed
  obtain ⟨u,hu,eu⟩ := fors_t_refines s fr roots _ hl hk
  obtain ⟨v,hv,ev⟩ := wots_t_refines s wp chains _ hl hk
  exact ⟨s,u,v,hs,hu,hv,eu,ev⟩

end SlhRelease
