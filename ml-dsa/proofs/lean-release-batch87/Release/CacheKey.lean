import Release.CacheT1
import Release.BoxMatrix

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.sampling.parallel ml_dsa.algebra ml_dsa.verifying
open ml_dsa.sampling.parallel.expand_matrix.CoSched_1.Insts.KeccakBackendsBackendClosure
open module_lattice.algebra
namespace MlRelease.Cache
open Wire DecodeStrict
set_option maxHeartbeats 950000
set_option maxRecDepth 4200

def view (a : NttMatrix) := (a.val.map fun row => vectorView row.inner).toArray

theorem expand (rho enc : Slice U8) (m : Matrix.Ref)
    (h : expandA mlDsa87 (bytes rho) = some m) :
    ∃ b tr, ml_dsa.sampling.expand_a_and_hash_tr rho enc = ok (b,tr) ∧
      wire tr = Spec.Keccak.shake256 (bytes enc) 64 ∧
      (∀ row ∈ b.val, CanonicalVec row.inner) ∧ view b = m := by
  let a : NttMatrix := Array.repeat 8#usize ⟨Array.repeat 7#usize (Array.repeat 256#usize 0#u32)⟩
  obtain ⟨s,t,tr,last,hs,ht,hr,er⟩ := Matrix.tr_refines enc
  obtain ⟨b,hb,cb,eb⟩ := BoxMatrix.rows_refines rho m h a
  let f : expand_matrix.CoSched_1 := ⟨rho,enc,a,Array.repeat 64#usize 0#u8⟩
  have soft : call_once_2 f = ok ({f with matrix := b},{f with tr := tr}) := by
    rw [call_once_2,BoxMatrix.matrix_nonces_eq,bind_ok,
      ite_eq_left (by unfold typenum.uint.UInt_11.Insts.TypenumMarker_traitsUnsigned.USIZE; decide)]
    simp [f,hs,ht,hr,Mono.into,Mono.MonoFrom.fromVal,
      core.iter.adapters.flatten.FlatMap_1.Insts.CoreIterTraitsCollectIntoIterator.into_iter,hb]
  have init : NttMatrixUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0UInt_29UInt_30UInt_11UTermB1B1B1.from_fn () = ok a := by
    unfold NttMatrixUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0UInt_29UInt_30UInt_11UTermB1B1B1.from_fn
    rw [hybrid_array.from_fn.Array_15MaybeBox_2NttVectorBaseFieldUInt_29UInt_30UInt_11UTermB1B1B1UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0.from_fn,bind_ok]; rfl
  refine ⟨b,tr,?_,er,cb,eb⟩
  rw [ml_dsa.sampling.expand_a_and_hash_tr,init,bind_ok,expand_a_and_hash_tr_1,expand_matrix_1,
    new_portable,bind_ok]
  simp only [keccak.Keccak.with_backend_4,avx512_get,avx2_get,bind_ok,Bool.false_eq_true,↓reduceIte]
  erw [soft]
  simp [f,Mono.into,Mono.MonoFrom.fromVal]

theorem key_refines (key : Array U8 2592#usize) (pk : PublicKey)
    (hp : decodePk mlDsa87 (wire key) = some pk) (hr : pk.rho = (wire key).take 32)
    (m : Matrix.Ref) (ha : expandA mlDsa87 pk.rho = some m) :
    ∃ vk, VerifyingKeyMlDsa87.decode key = ok vk ∧
      wire vk.precomputed_values.inner.tr = Spec.Keccak.shake256 (wire key) 64 ∧
      (∀ row ∈ vk.precomputed_values.inner.A_hat.val, CanonicalVec row.inner) ∧
      view vk.precomputed_values.inner.A_hat = m ∧
      ∀ j hj, Ready pk j (entry vk.precomputed_values.inner.t1_2d_hat j hj) := by
  obtain ⟨rho,t1,hk,er,et⟩ := split_vk87 key
  have e : bytes rho.to_slice = pk.rho := by rw [bytes,Array.val_to_slice,hr];exact er
  obtain ⟨v,hv,ev⟩ := decode key pk hp t1 et
  obtain ⟨a,tr,he,etr,ca,ea⟩ := expand rho.to_slice key.to_slice m (by rw [e];exact ha)
  obtain ⟨b,hb,eb,ebt,ep⟩ := precompute_refines pk v ev a tr
  have ek : bytes key.to_slice = wire key := by rw [bytes,Array.val_to_slice];rfl
  rw [ek] at etr
  refine ⟨⟨rho,⟨v⟩,⟨b⟩⟩,?_,?_,?_,?_,ep⟩
  · rw [VerifyingKeyMlDsa87.decode,hk,Sponge.bind_pair,hv,bind_ok,Mono.ha_as_slice,bind_ok,
      Mono.ha_as_slice,bind_ok,he,Sponge.bind_pair,ha_clone_u8_ok,bind_ok,VerifyingKeyMlDsa87.new,
      hb,bind_ok,module_lattice.maybe_box.MaybeBoxVectorBaseFieldUInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0UInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0.new,
      bind_ok,module_lattice.maybe_box.MaybeBox_1PrecomputedValuesMlDsa87.new,bind_ok]
  · rw [ebt];exact etr
  · rw [eb];exact ca
  · rw [eb];exact ea

end MlRelease.Cache
