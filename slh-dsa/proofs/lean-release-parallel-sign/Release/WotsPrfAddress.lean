import Release.Fors
import Release.WotsDispatch

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205 ReleaseAdapters
namespace SlhSignRelease.Address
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

end SlhSignRelease.Address

namespace SlhSignRelease.PrfBatch
open Direct

abbrev PrfAddr := slh_dsa.address.WotsPrf

def stamp (a : Adrs) (i : Nat) : Adrs := {a with word2 := i}

theorem select_prf (ft : PrfAddr) (i : Usize) (hi : i.val < 35) :
    ∃ b : PrfAddr,
      slh_dsa.wots.WotsParams.wots_sign.closure_1.Insts.CoreOpsFunctionFnPairMutWotsPrfUsize.call
        () (ft,i) = ok b ∧ Address.prfView b = stamp (Address.prfView ft) i.val := by
  refine ⟨{ft with chain_adrs := ⟨UScalar.cast .U32 i⟩},?_,?_⟩
  · unfold slh_dsa.wots.WotsParams.wots_sign.closure_1.Insts.CoreOpsFunctionFnPairMutWotsPrfUsize.call
    change Std.bind (slh_dsa.wots.chain i) _ = _
    rw [slh_dsa.wots.chain,Mono.try_u32,core.num.tryFromUScalar,
      ite_eq_left (by scalar_tac),bind_ok,Mono.result_expect,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok]
  · have e : (UScalar.cast .U32 i).val = i.val := by
      change (i.bv.setWidth 32).toNat = _
      rw [BitVec.toNat_setWidth,UScalar.bv_toNat,Nat.mod_eq_of_lt (by omega)]
    simp only [Address.prfView,stamp,e]

end SlhSignRelease.PrfBatch
