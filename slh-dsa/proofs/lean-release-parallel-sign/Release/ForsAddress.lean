import Release.Columns
import Release.Address

open slh_dsa_gate_b.slh_dsa.hashes.shake.HashSuiteShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake SlhSignRelease.Sponge
open slh_dsa_gate_b.slh_dsa.hashes.shake.ManyUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0ForsTreeclosureUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0ForsTreeclosure_2ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Batch
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

abbrev Tree := slh_dsa.address.ForsTree
abbrev Indices := Array U16 14#usize

def treeView (a : Tree) : Adrs :=
  ⟨a.layer_adrs.val.val, a.tree_adrs_high.val.val * 2^64 + a.tree_adrs_low.val.val,
   a.type_const.val.val, a.key_pair_adrs.val.val, a.tree_height.val.val, a.tree_index.val.val⟩

theorem tree_bytes (a : Tree) :
    ∃ ab, MutForsTree.Insts.CoreConvertAsRefSliceU8.as_ref a = ok ab ∧
      Wire.bytes ab = (treeView a).bytes := by
  unfold MutForsTree.Insts.CoreConvertAsRefSliceU8.as_ref ReleaseAdapters.address
  refine ⟨_, rfl, ?_⟩
  simp only [Wire.bytes, Slice.from_val, List.map_append, Address.be32_bytes, Address.be64_bytes,
    treeView, Adrs.bytes, Address.tree_bytes a.tree_adrs_high.val.val a.tree_adrs_low.val.val
      a.tree_adrs_low.val.bv.isLt, List.append_assoc]

def leaf (idx : Indices) (i : Nat) := i * 4096 + (idx.val[i]?.getD 0#u16).val

theorem leaf_index (idx : Indices) (i : Usize) (hi : i.val < 14) :
    ∃ x : U32,
      slh_dsa.fors.ForsParams.fors_pk_from_sig.closure.Insts.CoreOpsFunctionFnTupleUsize.call idx i =
        ok x ∧ x.val = leaf idx i.val := by
  let j : U32 := UScalar.cast .U32 i
  have ej : j.val = i.val := by
    change (i.bv.setWidth 32).toNat = i.val
    rw [BitVec.toNat_setWidth, UScalar.bv_toNat, Nat.mod_eq_of_lt (by omega)]
  have h : slh_dsa.fors.index i = ok j := by
    rw [slh_dsa.fors.index, Mono.try_u32, core.num.tryFromUScalar,
      ite_eq_left (by scalar_tac), bind_ok, Mono.result_expect]
  have hl : i.val < idx.val.length := by simp; omega
  let y := core.convert.num.FromU32U16.from idx.val[i.val]
  have ey : y.val = idx.val[i.val].val := core.convert.num.FromU32U16.from_val_eq _
  have hy : y.val < 65536 := by rw [ey]; exact idx.val[i.val].bv.isLt
  let u : U32 := U32.wrapping_shl j 12#u32
  have eu : u.val = i.val * 4096 := by
    change (j.bv <<< 12).toNat = _
    rw [BitVec.toNat_shiftLeft, UScalar.bv_toNat, ej, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by change i.val * 4096 < 2^32; omega)]
  refine ⟨U32.wrapping_add u y,?_,?_⟩
  · rw [slh_dsa.fors.ForsParams.fors_pk_from_sig.closure.Insts.CoreOpsFunctionFnTupleUsize.call,
      h, bind_ok, lift, bind_ok, Mono.ha_index_usize, read_element _ _ hi, bind_ok, lift, bind_ok]
    unfold typenum.uint.UInt_13.Insts.TypenumMarker_traitsUnsigned.U32
    rfl
  · rw [U32.wrapping_add_val_eq, UScalar.size_def, Nat.mod_eq_of_lt (by scalar_tac), eu, ey,
      leaf, List.getElem?_eq_getElem hl]; rfl

theorem select_leaf (idx : Indices) (ft : Tree) (i : Usize) (hi : i.val < 14) :
    ∃ a : Tree,
      slh_dsa.fors.ForsParams.fors_pk_from_sig.closure_2.Insts.CoreOpsFunctionFnPairMutForsTreeUsize.call
        idx (ft,i) = ok a ∧
      treeView a = { treeView ft with word3 := leaf idx i.val } := by
  obtain ⟨x,hx,ex⟩ := leaf_index idx i hi
  refine ⟨{ ft with tree_index := ⟨x⟩ },?_,?_⟩
  · unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.closure_2.Insts.CoreOpsFunctionFnPairMutForsTreeUsize.call
    change Std.bind (slh_dsa.fors.ForsParams.fors_pk_from_sig.closure.Insts.CoreOpsFunctionFnTupleUsize.call idx i) _ = _
    rw [hx]
    rw [bind_ok, zerocopy.byteorder.U32BigEndian.set, bind_ok]
  · rw [← ex]; rfl

end SlhSignRelease.Batch
