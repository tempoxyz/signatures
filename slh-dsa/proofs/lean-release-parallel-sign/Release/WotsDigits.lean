import Release.Base
open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
namespace SlhSignRelease.Digits
open Sponge
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem wots_digits (x : Slice U8) (hx : x.val.length = 16) :
    ∃ a : Array U16 32#usize, slh_dsa.util.base_2b_1 x = ok a ∧
      a.val.map UScalar.val = base2b (Wire.bytes x) 4 32 := by
  have hz : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result (Array U16 32#usize)) = ok (Array.repeat 32#usize 0#u16) := by
    simp [slh_dsa_gate_b.Aeneas.Std.Mono.ha_default,Mono.ha_default,Mono.MonoDefault.default]
  rw [slh_dsa.util.base_2b_1, hz, bind_ok, Mono.range_into_iter, bind_ok]
  unfold typenum.uint.UInt_20.Insts.TypenumMarker_traitsUnsigned.USIZE
  have hb : slh_dsa.util.base_2b_1_loop0.body x =
      body (N := 32#usize) 4#usize 4#u8 x := by
    unfold slh_dsa.util.base_2b_1_loop0.body slh_dsa.util.base_2b_1_loop0_loop0
      slh_dsa.util.base_2b_1_loop0_loop0.body
      typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.USIZE
      typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.U8
    rfl
  unfold slh_dsa.util.base_2b_1_loop0
  rw [hb]
  exact base_refines 32#usize 4#usize 4#u8 (by decide) rfl x (by simp [hx]) _

theorem checksum_digits (x : Slice U8) (hx : x.val.length = 2) :
    ∃ a : Array U16 3#usize, slh_dsa.util.base_2b_2 x = ok a ∧
      a.val.map UScalar.val = base2b (Wire.bytes x) 4 3 := by
  have hz : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result (Array U16 3#usize)) = ok (Array.repeat 3#usize 0#u16) := by
    simp [slh_dsa_gate_b.Aeneas.Std.Mono.ha_default,Mono.ha_default,Mono.MonoDefault.default]
  rw [slh_dsa.util.base_2b_2, hz, bind_ok, Mono.range_into_iter, bind_ok]
  unfold typenum.uint.UInt_8.Insts.TypenumMarker_traitsUnsigned.USIZE
  have hb : slh_dsa.util.base_2b_2_loop0.body x =
      body (N := 3#usize) 4#usize 4#u8 x := by
    unfold slh_dsa.util.base_2b_2_loop0.body slh_dsa.util.base_2b_2_loop0_loop0
      slh_dsa.util.base_2b_2_loop0_loop0.body
      typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.USIZE
      typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.U8
    rfl
  unfold slh_dsa.util.base_2b_2_loop0
  rw [hb]
  exact base_refines 3#usize 4#usize 4#u8 (by decide) rfl x (by simp [hx]) _

end SlhSignRelease.Digits
