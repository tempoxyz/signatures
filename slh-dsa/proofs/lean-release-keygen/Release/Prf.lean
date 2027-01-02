import Release.PrfBlock

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake SlhKeygenRelease.Sponge
open slh_dsa_gate_b.slh_dsa.hashes.shake.Many_2UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0WotsPrfclosureUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0WotsPrfclosureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhKeygenRelease.Batch
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open Direct

theorem lane_count (s : Slice Node) (i : Usize) (hi : i.val < s.val.length) :
    core.cmp.impls.OrdUsize.min (Usize.wrapping_sub s.len i)
      typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE = 1#usize := by
  have v : (Usize.wrapping_sub s.len i).val = s.val.length - i.val := by
    have hl : s.len.val = s.val.length := by simp [Slice.len]
    have hb : s.len.val < UScalar.size .Usize := by rw [UScalar.size_def]; exact s.len.hBounds
    rw [Usize.wrapping_sub_val_eq,
      show s.len.val + (UScalar.size .Usize - i.val) = s.len.val - i.val + UScalar.size .Usize by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), hl]
  unfold typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE core.cmp.impls.OrdUsize.min
  simp
  intro h
  apply UScalar.eq_of_val_eq
  simp at v ⊢
  omega

def prfValue (seed : Bytes) (base : PrfAddr) (idx : Job) (i : Nat) : Bytes :=
  PRF shake_128s seed (idx.sk.val.map Wire.byte) (stamp (Address.prfView base) idx.first.val i)

theorem prf_step (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 2#usize = ok t) (b : Rows)
    (h : Frame (state t) 6 b) (idx : Job) (ft : PrfAddr) (s : Slice Node) (d : Two)
    (i : Usize) (hi : i.val < 280) (hl : i.val < s.val.length) :
    ∃ (a : PrfAddr) (block : Rows) (dig : Two) (j : Usize) (out : Node),
      run_6_loop0.body idx.atFn idx.sk 2#usize 2#usize ft s b d i =
        ok (.cont (a,s.set i out,block,dig,j)) ∧
      j.val = i.val + 1 ∧ Address.prfView a = stamp (Address.prfView ft) idx.first.val i.val ∧
      Frame (state t) 6 block ∧ out.val.map Wire.byte = prfValue seed ft idx i.val := by
  obtain ⟨a,block,hb,ea,eb,hd⟩ := leaf_block seed hs t ht b h idx ft s i hi hl
  obtain ⟨out,ho,eo⟩ := write_node seed (Address.prfView a) (idx.sk.val.map Wire.byte) s i hl
  obtain ⟨j,hj,ej⟩ := Wire.wrapping_add_ok i 1#usize (by scalar_tac)
  let dig := firstColumns (finalize 136 31 (absorb 136
    (seed ++ (Address.prfView a).bytes ++ idx.sk.val.map Wire.byte)))
  refine ⟨a,block,dig,j,out,?_,ej,ea,eb,?_⟩
  · have e : i < s.len := by change i.val < s.len.val; simpa [Slice.len] using hl
    simp only [run_6_loop0.body, e, ↓reduceIte, lift, bind_ok, lane_count s i hl,
      Mono.range_into_iter, hj]
    erw [hb,bind_pair,hd,bind_ok,ho,bind_ok]
  · rw [eo,ea]; rfl

def Mapped (seed : Bytes) (base : PrfAddr) (idx : Job) (src dst : Slice Node) :=
  dst.val.length = src.val.length ∧ ∀ j (_hi : j < src.val.length) (hj : j < dst.val.length),
    dst.val[j].val.map Wire.byte = prfValue seed base idx j

theorem prf_loop (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 2#usize = ok t)
    (idx : Job) (base : PrfAddr) (src : Slice Node) (h : src.val.length ≤ 280) (d : Two) :
    ∃ out, run_6_loop0 idx.atFn base idx.sk 2#usize src 2#usize (rateColumns (state t)) d 0#usize = ok out ∧
      Mapped seed base idx src out := by
  let inv (i : Usize) (s : Slice Node) := s.val.length = src.val.length ∧
    ∀ j (hj : j < s.val.length) (hj' : j < src.val.length),
      if j < i.val then s.val[j].val.map Wire.byte = prfValue seed base idx j
      else s.val[j] = src.val[j]
  have go (n : Nat) (i : Usize) (ft : PrfAddr) (s : Slice Node) (b : Rows) (dig : Two)
      (hi : i.val + n = src.val.length) (hf : ∀ k, stamp (Address.prfView ft) idx.first.val k =
        stamp (Address.prfView base) idx.first.val k) (hb : Frame (state t) 6 b) (hv : inv i s) :
      ∃ out, run_6_loop0 idx.atFn ft idx.sk 2#usize s 2#usize b dig i = ok out ∧ Mapped seed base idx src out := by
    obtain ⟨hl,he⟩ := hv
    induction n generalizing i ft s b dig with
    | zero =>
      have done : run_6_loop0.body idx.atFn idx.sk 2#usize 2#usize ft s b dig i = ok (.done s) := by
        have e : ¬ i < s.len := by change ¬i.val < s.len.val; simp [Slice.len]; omega
        simp only [run_6_loop0.body, e, ↓reduceIte]
      refine ⟨s, ?_, hl, ?_⟩
      · unfold run_6_loop0; rw [loop.eq_1]; dsimp only; rw [done,bind_ok]
      · intro j hj hj'
        simpa only [show j < i.val by omega, ↓reduceIte] using he j hj' hj
    | succ n ih =>
      obtain ⟨a,block,dig',k,x,body,ek,ea,eb,ex⟩ :=
        prf_step seed hs t ht b hb idx ft s dig i (by omega) (by omega)
      have en : inv k (s.set i x) := by
        refine ⟨by simp [hl],?_⟩
        intro j hj hj'
        simp only [Slice.set_val_eq]
        have e := he j (by omega) hj'
        by_cases eq : j = i.val
        · subst j
          rw [ite_eq_left (by omega), List.getElem_set_self, ex]
          simp only [prfValue, hf]
        · rw [List.getElem_set_ne (by omega)]
          split_ifs at e ⊢ <;> first | exact e | omega
      obtain ⟨out,ho,eo⟩ := ih k a (s.set i x) block dig' (by omega)
        (fun p => by rw [ea]; exact hf p) eb en.1 en.2
      refine ⟨out,?_,eo⟩
      unfold run_6_loop0 at ho ⊢
      rw [loop.eq_1]; dsimp only; rw [body,bind_ok]; exact ho
  exact go src.val.length 0#usize base src _ d (by simp) (fun _ => rfl)
    (frame_init _ _) (by simp [inv])

theorem clone_prf (ft : PrfAddr) : slh_dsa.address.WotsPrf.Insts.CoreCloneClone.clone ft = ok ft := by
  simp only [slh_dsa.address.WotsPrf.Insts.CoreCloneClone.clone,
    zerocopy.byteorder.U32.Insts.CoreCloneClone.clone, zerocopy.byteorder.U64.Insts.CoreCloneClone.clone, bind_ok]

end SlhKeygenRelease.Batch

namespace SlhKeygenRelease
open Batch Direct
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- All 280 slots of an eight-key WOTS batch use the secret seed and the indexed PRF address. -/
theorem prf_sk_many_refines (s : Suite) (seed : Bytes) (hs : Prepared s seed)
    (base : PrfAddr) (idx : Job) (src : Slice Node) (h : src.val.length ≤ 280) :
    ∃ out, prf_sk_many s idx.sk base idx.atFn src = ok out ∧ Mapped seed base idx src out := by
  obtain ⟨hl,hk,ht,_⟩ := hs
  obtain ⟨out,ho,eo⟩ := prf_loop seed hl s.template_f ht idx base src h (firstColumns State.zero)
  let job : Many_2 := ⟨base, s.pk_seed, false, (idx.atFn,idx.sk,2#usize), src⟩
  have run : run_6 job = ok {job with out := out} := by
    unfold run_6
    change Std.bind (ok 2#usize) _ = _
    dsimp only [job]
    erw [bind_ok, hk,ht,bind_ok,splat_refines,bind_ok,initial_digest,bind_ok,ho,bind_ok]
  have soft : Many_2.Insts.KeccakBackendsBackendClosure.call_once_2 job = ok {job with out := out} := by
    unfold Many_2.Insts.KeccakBackendsBackendClosure.call_once_2 typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
    change Std.bind (run_6 job) _ = _
    rw [run,bind_ok]
  have backend : keccak.Keccak.with_backend_2 s.keccak job = ok {job with out := out} := by
    rw [prf_sk_many_portable]
    rw [soft,bind_ok]
  refine ⟨out,?_,eo⟩
  erw [prf_sk_many,node_words,bind_ok,clone_prf,bind_ok,backend,bind_ok]

end SlhKeygenRelease
