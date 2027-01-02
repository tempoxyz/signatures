import Release.Roots

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205 ReleaseAdapters
namespace SlhSignRelease.Address
def wots (a : slh_dsa.address.WotsPk) : Adrs :=
  ⟨a.layer_adrs.val.val, a.tree_adrs_high.val.val * 2^64 + a.tree_adrs_low.val.val,
   a.type_const.val.val, a.key_pair_adrs.val.val, a.padding.val.val / 2^32, a.padding.val.val % 2^32⟩

def hashTree (a : slh_dsa.address.HashTree) : Adrs :=
  ⟨a.layer_adrs.val.val, a.tree_adrs_high.val.val * 2^64 + a.tree_adrs_low.val.val,
   a.type_const.val.val, a.padding.val.val, a.tree_height.val.val, a.tree_index.val.val⟩

theorem wots_bytes (a : slh_dsa.address.WotsPk) :
    ∃ ab, slh_dsa.address.WotsPk.Insts.CoreConvertAsRefSliceU8.as_ref a = ok ab ∧
      Wire.bytes ab = (wots a).bytes := by
  unfold slh_dsa.address.WotsPk.Insts.CoreConvertAsRefSliceU8.as_ref
    zerocopy.IntoBytes.as_bytes_4.default address
  refine ⟨_, rfl, ?_⟩
  simp only [Wire.bytes, Slice.from_val, List.map_append, be32_bytes, be64_bytes, wots, Adrs.bytes,
    tree_bytes a.tree_adrs_high.val.val a.tree_adrs_low.val.val a.tree_adrs_low.val.bv.isLt, padding_bytes a.padding.val.val, List.append_assoc]

theorem hashTree_address_bytes (a : slh_dsa.address.HashTree) :
    ∃ ab, slh_dsa.address.HashTree.Insts.CoreConvertAsRefSliceU8.as_ref a = ok ab ∧
      Wire.bytes ab = (hashTree a).bytes := by
  unfold slh_dsa.address.HashTree.Insts.CoreConvertAsRefSliceU8.as_ref
    zerocopy.IntoBytes.as_bytes_1.default address
  refine ⟨_, rfl, ?_⟩
  simp only [Wire.bytes, Slice.from_val, List.map_append, be32_bytes, be64_bytes, hashTree, Adrs.bytes,
    tree_bytes a.tree_adrs_high.val.val a.tree_adrs_low.val.val a.tree_adrs_low.val.bv.isLt, List.append_assoc]

end SlhSignRelease.Address
