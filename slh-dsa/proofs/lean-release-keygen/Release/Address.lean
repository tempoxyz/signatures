import Release.Wire
import Release.Funs

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205 ReleaseAdapters
namespace SlhKeygenRelease.Address
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem be32_bytes (x : zerocopy.byteorder.U32) :
    (be32 x).map Wire.byte = toByte x.val.val 4 := by
  simp [be32, core.num.U32.to_be_bytes, BitVec.toBEBytes, BitVec.toLEBytes, Wire.byte,
    toByte, List.range_succ]
  repeat' apply And.intro
  all_goals
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    simp only [UInt8.toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.reducePow, UScalar.bv_toNat]
    omega

theorem be64_bytes (x : zerocopy.byteorder.U64) :
    (be64 x).map Wire.byte = toByte x.val.val 8 := by
  simp [be64, core.num.U64.to_be_bytes, BitVec.toBEBytes, BitVec.toLEBytes, Wire.byte,
    toByte, List.range_succ]
  repeat' apply And.intro
  all_goals
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    simp only [UInt8.toNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.reducePow, UScalar.bv_toNat]
    omega

theorem tree_bytes (x y : Nat) (h : y < 2^64) :
    toByte (x * 2^64 + y) 12 = toByte x 4 ++ toByte y 8 := by
  simp [toByte, List.range_succ, Nat.shiftRight_eq_div_pow]
  repeat' apply And.intro
  all_goals congr 1; omega

theorem padding_bytes (x : Nat) :
    toByte x 8 = toByte (x / 2^32) 4 ++ toByte (x % 2^32) 4 := by
  simp [toByte, List.range_succ, Nat.shiftRight_eq_div_pow]
  repeat' apply And.intro
  all_goals congr 1; omega

def wots (a : slh_dsa.address.WotsPk) : Adrs :=
  ⟨a.layer_adrs.val.val, a.tree_adrs_high.val.val * 2^64 + a.tree_adrs_low.val.val,
   a.type_const.val.val, a.key_pair_adrs.val.val, a.padding.val.val / 2^32, a.padding.val.val % 2^32⟩

def tree (a : slh_dsa.address.HashTree) : Adrs :=
  ⟨a.layer_adrs.val.val, a.tree_adrs_high.val.val * 2^64 + a.tree_adrs_low.val.val,
   a.type_const.val.val, a.padding.val.val, a.tree_height.val.val, a.tree_index.val.val⟩

theorem wots_bytes (a : slh_dsa.address.WotsPk) :
    ∃ ab, slh_dsa.address.WotsPk.Insts.CoreConvertAsRefSliceU8.as_ref a = ok ab ∧
      Wire.bytes ab = (wots a).bytes := by
  unfold slh_dsa.address.WotsPk.Insts.CoreConvertAsRefSliceU8.as_ref
    zerocopy.IntoBytes.as_bytes_1.default address
  refine ⟨_, rfl, ?_⟩
  simp only [Wire.bytes, Slice.from_val, List.map_append, be32_bytes, be64_bytes, wots, Adrs.bytes,
    tree_bytes a.tree_adrs_high.val.val a.tree_adrs_low.val.val a.tree_adrs_low.val.bv.isLt, padding_bytes a.padding.val.val, List.append_assoc]

theorem tree_address_bytes (a : slh_dsa.address.HashTree) :
    ∃ ab, MutHashTree.Insts.CoreConvertAsRefSliceU8.as_ref a = ok ab ∧
      Wire.bytes ab = (tree a).bytes := by
  unfold MutHashTree.Insts.CoreConvertAsRefSliceU8.as_ref address
  refine ⟨_, rfl, ?_⟩
  simp only [Wire.bytes, Slice.from_val, List.map_append, be32_bytes, be64_bytes, tree, Adrs.bytes,
    tree_bytes a.tree_adrs_high.val.val a.tree_adrs_low.val.val a.tree_adrs_low.val.bv.isLt, List.append_assoc]

def hashView (a : slh_dsa.address.WotsHash) : Adrs :=
  ⟨a.layer_adrs.val.val, a.tree_adrs_high.val.val * 2^64 + a.tree_adrs_low.val.val,
   a.type_const.val.val, a.key_pair_adrs.val.val, a.chain_adrs.val.val, a.hash_adrs.val.val⟩

theorem hash_bytes (a : slh_dsa.address.WotsHash) :
    ∃ ab, slh_dsa.address.WotsHash.Insts.CoreConvertAsRefSliceU8.as_ref a = ok ab ∧
      Wire.bytes ab = (hashView a).bytes := by
  unfold slh_dsa.address.WotsHash.Insts.CoreConvertAsRefSliceU8.as_ref
    zerocopy.IntoBytes.as_bytes.default ReleaseAdapters.address
  refine ⟨_,rfl,?_⟩
  simp only [Wire.bytes, Slice.from_val, List.map_append, be32_bytes,
    be64_bytes, hashView, Adrs.bytes, tree_bytes
      a.tree_adrs_high.val.val a.tree_adrs_low.val.val a.tree_adrs_low.val.bv.isLt, List.append_assoc]

def prfView (a : slh_dsa.address.WotsPrf) : Adrs :=
  ⟨a.layer_adrs.val.val, a.tree_adrs_high.val.val * 2^64 + a.tree_adrs_low.val.val,
   a.type_const.val.val, a.key_pair_adrs.val.val, a.chain_adrs.val.val, a.hash_adrs.val.val⟩

theorem prf_bytes (a : slh_dsa.address.WotsPrf) :
    ∃ ab, MutWotsPrf.Insts.CoreConvertAsRefSliceU8.as_ref a = ok ab ∧
      Wire.bytes ab = (prfView a).bytes := by
  unfold MutWotsPrf.Insts.CoreConvertAsRefSliceU8.as_ref
    ReleaseAdapters.address
  refine ⟨_,rfl,?_⟩
  simp only [Wire.bytes, Slice.from_val, List.map_append, be32_bytes,
    be64_bytes, prfView, Adrs.bytes, tree_bytes
      a.tree_adrs_high.val.val a.tree_adrs_low.val.val a.tree_adrs_low.val.bv.isLt, List.append_assoc]

end SlhKeygenRelease.Address
