import Release.Address

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205 ReleaseAdapters
namespace SlhSignRelease.Address
def fors (a : slh_dsa.address.ForsRoots) : Adrs :=
  ⟨a.layer_adrs.val.val, a.tree_adrs_high.val.val * 2^64 + a.tree_adrs_low.val.val,
   a.type_const.val.val, a.key_pair_adrs.val.val, a.padding.val.val / 2^32, a.padding.val.val % 2^32⟩

theorem fors_bytes (a : slh_dsa.address.ForsRoots) :
    ∃ ab, slh_dsa.address.ForsRoots.Insts.CoreConvertAsRefSliceU8.as_ref a = ok ab ∧
      Wire.bytes ab = (fors a).bytes := by
  unfold slh_dsa.address.ForsRoots.Insts.CoreConvertAsRefSliceU8.as_ref
    zerocopy.IntoBytes.as_bytes.default address
  refine ⟨_, rfl, ?_⟩
  simp only [Wire.bytes, Slice.from_val, List.map_append, be32_bytes, be64_bytes, fors, Adrs.bytes,
    tree_bytes a.tree_adrs_high.val.val a.tree_adrs_low.val.val a.tree_adrs_low.val.bv.isLt, padding_bytes a.padding.val.val, List.append_assoc]

end SlhSignRelease.Address
