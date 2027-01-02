import Release.Parts


open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205 SlhSignRelease.Sponge
open slh_dsa_gate_b.keccak.backends.soft slh_dsa_gate_b.slh_dsa.hashes.shake
open slh_dsa_gate_b.slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open direct.closure.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425
namespace SlhSignRelease.Direct
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

/-- Common continuation of the two direct T closures. Specialization uses
definitional equality with the generated bodies, including their loop calls. -/
def directBody {α : Type} (s : Suite) (addr : Result (Slice U8)) (m : Parts)
    (a : Node) (ret : Node → α) : Result α := do
  let state ← (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result Buffer)
  let (dst, back) ← Mono.array_index_mut_range_to state ⟨2#usize⟩
  let src ← Mono.array_index_range_to s.pk_seed ⟨2#usize⟩
  let seed ← Mono.slice_copy_from_slice dst src
  let ab ← addr
  let (cs, _) ← core.slice.Slice.as_chunks 8#usize ab
  let it ← core.slice.Slice.iter cs
  let (mid, k) ← call_once_loop0 it keccak_p (back seed) 2#usize
  let parts ← Mono.identity m
  let (u, p) ← call_once_loop1 keccak_p mid k parts.iter parts.f
  let x ← Array.index_usize u p
  let y ← lift (x ^^^ 31#u64)
  let (_, put) ← Array.index_mut_usize u p
  let z ← lift (U64.wrapping_shl 128#u64 (IScalar.hcast .U32 56#i32))
  let i ← lift (Usize.wrapping_sub RATE 1#usize)
  let v := put y
  let w ← Array.index_usize v i
  let w' ← lift (w ^^^ z)
  let (_, put') ← Array.index_mut_usize v i
  let last ← keccak_p (put' w')
  let ws ← Mono.array_index_range_to last ⟨2#usize⟩
  let (buf, finish) ← Mono.ha_as_mut_slice a
  let out ← store ws buf
  ok (ret (finish out))

theorem direct_body_refines {α : Type} (s : Suite) (addr : Result (Slice U8)) (m : Slice Node)
    (a : Node) (ret : Node → α) (seed : Bytes) (adrs : Adrs)
    (hs : seed.length = 16) (hk : s.pk_seed = seedWords seed)
    (ha : ∃ ab, addr = ok ab ∧ Wire.bytes ab = adrs.bytes) :
    ∃ out : Node, directBody s addr (parts m 0) a ret = ok (ret out) ∧
      out.val.map Wire.byte = T shake_128s seed adrs ((m.val.flatMap Array.val).map Wire.byte) := by
  obtain ⟨ab, rfl, ha⟩ := ha
  have al : ab.val.length = 32 := by
    simpa [Wire.bytes, Adrs.bytes, Spec.Fips205.toByte] using congrArg List.length ha
  obtain ⟨dst,back,src,hd,hsrc,hcp,hs0⟩ := seed_copy seed hs
  obtain ⟨cs,r,mid,k,b,q,hc,hm,hb,_,_,hq,eq⟩ :=
    t_words_refines ab m (back src) 2#usize (by decide) al
  rw [hs0, ha] at eq
  have es : (state b, 8*q.val) =
      absorb 136 (seed ++ adrs.bytes ++ (m.val.flatMap Array.val).map Wire.byte) := by
    rw [← eq]; simp only [absorb, List.foldl_append]
  obtain ⟨v,f,w,g,hv,hf,hw,hg,hperm⟩ := pad_words b q hq
  rw [es] at hperm
  have hsub : Usize.wrapping_sub RATE 1#usize = 16#usize := by
    apply UScalar.eq_of_val_eq; simp [RATE, UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  obtain ⟨out,ho,eo⟩ := store_node seed adrs ((m.val.flatMap Array.val).map Wire.byte) a
  refine ⟨Array.from_slice a out, ?_, eo⟩
  rw [directBody, default_state, bind_ok, hd, bind_pair, hk, hsrc, bind_ok, hcp,
    bind_ok, bind_ok, hc, bind_pair,
    core.slice.Slice.iter, bind_ok, hm, bind_pair,
    Mono.identity, bind_ok]
  dsimp only [parts]
  rw [hb, bind_pair, hv, bind_ok, lift, bind_ok, hf, bind_pair]
  simp only [lift, bind_ok, hsub]
  rw [hw, bind_ok, hg, bind_pair, hperm, bind_ok, first_words, bind_ok,
    Mono.ha_as_mut_slice, Array.to_slice_mut, bind_pair, ho, bind_ok]

end SlhSignRelease.Direct
