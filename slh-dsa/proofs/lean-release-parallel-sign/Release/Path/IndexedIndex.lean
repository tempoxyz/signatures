import Release.Path.Site

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.wots.WotsParams.wots_pk_gen_indexed
namespace SlhSignRelease.Path.Indexed.Batch
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

structure Job where
  first : Slice U32
  sk : Direct.Node
  bound : first.val.length = 7

def Job.atFn (job : Job) : closure := (job.first, 35#usize)

def key (first : Slice U32) (i : Nat) := (first.val[i]?.getD 0#u32).val

def stamp (a : Adrs) (first : Slice U32) (i : Nat) : Adrs :=
  {a with keypair := key first (i / 35), word2 := i % 35}

theorem chain_index (i : Usize) (hi : i.val < 245) :
    ∃ j : U32, slh_dsa.wots.chain i = ok j ∧ j.val = i.val := by
  unfold slh_dsa.wots.chain Mono.try_u32 core.num.tryFromUScalar
  rw [ite_eq_left (by scalar_tac), bind_ok, Mono.result_expect]
  refine ⟨_, rfl, ?_⟩
  change (i.bv.setWidth 32).toNat = i.val
  rw [BitVec.toNat_setWidth, UScalar.bv_toNat, Nat.mod_eq_of_lt (by omega)]

theorem coords (first : Slice U32) (hf : first.val.length = 7) (i : Usize) (hi : i.val < 245) :
    ∃ (d r : Usize) (j k : U32),
      (i / 35#usize : Result Usize) = ok d ∧ Slice.index_usize first d = ok j ∧
      (i % 35#usize : Result Usize) = ok r ∧ slh_dsa.wots.chain r = ok k ∧
      j.val = key first (i.val / 35) ∧ k.val = i.val % 35 := by
  have hd : ∃ d : Usize, (i / 35#usize : Result Usize) = ok d ∧ d.val = i.val / 35 := by
    change ∃ d, UScalar.div i 35#usize = ok d ∧ _
    unfold UScalar.div
    rw [ite_eq_left (by simp; rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide)]
    exact ⟨_, rfl, BitVec.toNat_udiv⟩
  have hr : ∃ r : Usize, (i % 35#usize : Result Usize) = ok r ∧ r.val = i.val % 35 := by
    change ∃ r, UScalar.rem i 35#usize = ok r ∧ _
    unfold UScalar.rem
    rw [ite_eq_left (by simp)]
    exact ⟨_, rfl, BitVec.toNat_umod⟩
  obtain ⟨d,ed,vd⟩ := hd
  obtain ⟨r,er,vr⟩ := hr
  obtain ⟨j,ej,vj⟩ := Sponge.success (Slice.index_usize_spec first d (by simp [Slice.length];omega))
  obtain ⟨k,ek,vk⟩ := chain_index r (by omega)
  refine ⟨d,r,j,k,ed,ej,er,ek,?_,vk.trans vr⟩
  simp only [key, ← vd, List.getElem?_eq_getElem (show d.val < first.val.length by omega), Option.getD_some, vj]

theorem select_prf (idx : Job) (ft : PrfAddr) (i : Usize) (hi : i.val < 245) :
    ∃ a, closure.Insts.CoreOpsFunctionFnPairMutWotsPrfUsize.call idx.atFn (ft,i) = ok a ∧
      Address.prfView a = stamp (Address.prfView ft) idx.first i.val := by
  obtain ⟨d,r,j,k,ed,ej,er,ek,hj,hk⟩ := coords idx.first idx.bound i hi
  unfold closure.Insts.CoreOpsFunctionFnPairMutWotsPrfUsize.call Job.atFn
  change ∃ a, Std.bind (i / 35#usize : Result Usize) _ = ok a ∧ _
  rw [ed,bind_ok,ej,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok,
    er,bind_ok,ek,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok]
  refine ⟨_,rfl,?_⟩
  simp only [Address.prfView, stamp, hj, hk]

theorem select_chain (idx : Job) (ft : slh_dsa.address.WotsHash) (i : Usize) (hi : i.val < 245) :
    ∃ a, closure_2.Insts.CoreOpsFunctionFnPairMutWotsHashUsize.call idx.atFn (ft,i) = ok a ∧
      SlhSignRelease.Wots.view a = stamp (SlhSignRelease.Wots.view ft) idx.first i.val := by
  obtain ⟨d,r,j,k,ed,ej,er,ek,hj,hk⟩ := coords idx.first idx.bound i hi
  unfold closure_2.Insts.CoreOpsFunctionFnPairMutWotsHashUsize.call Job.atFn
  change ∃ a, Std.bind (i / 35#usize : Result Usize) _ = ok a ∧ _
  rw [ed,bind_ok,ej,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok,
    er,bind_ok,ek,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok]
  refine ⟨_,rfl,?_⟩
  simp only [SlhSignRelease.Wots.view, stamp, hj, hk]

end SlhSignRelease.Path.Indexed.Batch
