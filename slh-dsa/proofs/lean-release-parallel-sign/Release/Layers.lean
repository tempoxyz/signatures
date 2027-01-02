import Release.WotsSign
import Release.Xmss
import Release.Prefix

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.xmss.XmssParams
namespace SlhSignRelease.Ht
open Direct Sponge
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

abbrev Word := zerocopy.byteorder.U32
abbrev Long := zerocopy.byteorder.U64
def zero : Word := ⟨0#u32⟩

def addr (j : U32) (tree : U64) : Wots.Address :=
  ⟨⟨j⟩,zero,⟨tree⟩,zero,zero,zero,zero⟩

def mask (t : U64) :=
  t &&& U64.wrapping_sub (U64.wrapping_shl 1#u64 9#u32) 1#u64

def up (t : U64) := U64.wrapping_shr t (UScalar.cast .U32 9#u64)

theorem indices (t : U64) :
    Mono.try_u32 (mask t) = ok (.Ok (UScalar.cast .U32 (mask t))) ∧
    (UScalar.cast .U32 (mask t)).val = t.val % 512 ∧ (up t).val = t.val / 512 := by
  have em : (mask t).val = t.val % 512 := by
    change (t.bv &&& 511#64).toNat = _
    rw [BitVec.toNat_and,UScalar.bv_toNat]
    exact Nat.and_two_pow_sub_one_eq_mod _ 9
  have hb : (mask t).val < 512 := by rw [em];omega
  refine ⟨?_,?_,?_⟩
  · rw [Mono.try_u32,core.num.tryFromUScalar,ite_eq_left (by scalar_tac)]
  · change ((mask t).bv.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth,UScalar.bv_toNat,Nat.mod_eq_of_lt (by omega),em]
  · change (t.bv >>> (9 : Nat)).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,UScalar.bv_toNat]

abbrev Layer := slh_dsa.xmss.XmssSig

def location (j : U32) (t : U64) := {Adrs.zero with layer := j.val, tree := t.val}

theorem addr_view (j : U32) (t : U64) : Wots.view (addr j t) = location j t := by
  simp [Wots.view,addr,location,zero,Adrs.zero]

def locKey (j : U32) (t : U64) (i : U32) := {addr j t with key_pair_adrs := ⟨i⟩}

theorem wots_view (j : U32) (t : U64) (i : U32) :
    Wots.view (locKey j t i) = wotsLeafAdrs (location j t) i.val := by
  simp [Wots.view,locKey,addr,location,zero,Adrs.zero,wotsLeafAdrs,Adrs.setTypeAndClear,WOTS_HASH]

/-- The exact remaining byte equation for the generated authentication path. -/
def AuthPath (s : Suite) (sk : Node) (pk : Bytes) : Prop :=
  ∀ (j : U32) (t : U64) (i : U32), j.val < 7 → i.val < 512 →
    ∃ auth, xmss_auth_path.default s sk i (locKey j t i) = ok auth ∧
      auth.val.flatMap Split.bytes = xmssAuth shake_128s (Split.bytes sk) i.val pk (location j t)

theorem sign_layer (s : Suite) (sk : Node) (pk : Bytes) (hs : Prepared s pk)
    (paths : AuthPath s sk pk) (m : Node) (j : U32) (t : U64) (i : U32)
    (hj : j.val < 7) (hi : i.val < 512) :
    ∃ sig, xmss_sign.default s m sk i (addr j t) = ok sig ∧
      xmssBytes sig = xmssSign shake_128s (Split.bytes m) (Split.bytes sk) i.val pk (location j t) := by
  obtain ⟨w,hw,ew⟩ := wots_sign_refines_fips205 s pk hs m sk (locKey j t i)
  obtain ⟨a,ha,ea⟩ := paths j t i hj hi
  refine ⟨⟨w,a⟩,?_,?_⟩
  · erw [xmss_sign.default,Wots.clone_address,bind_ok,zerocopy.byteorder.U32BigEndian.set,
      bind_ok,hw,bind_ok,ha,bind_ok]
  · rw [wots_view] at ew
    simp only [xmssBytes,xmssSign,ew,ea]

def written (v : HtSig) (n : Nat) := (v.val.take n).flatMap xmssBytes

theorem set_slot (v : HtSig) (j : U32) (hj : j.val < 7) (sig : Layer) :
    let w := v.set (UScalar.cast .Usize j) sig
    written w (j.val+1) = written v j.val ++ xmssBytes sig ∧
    Mono.ha_index_usize w (UScalar.cast .Usize j) = ok sig := by
  intro w
  constructor
  · have h : j.val < w.val.length := by simp;omega
    rw [written,List.take_succ_eq_append_getElem h,List.flatMap_append,List.flatMap_singleton]
    simp only [w,Array.set_val_eq,Fors.index_cast,List.getElem_set_self,List.take_set_of_le le_rfl,written]
  · rw [Fors.read w j hj,Fors.get_set,ite_eq_left rfl]

abbrev State := Bytes × Bytes × Nat × Nat

def progress (pk : Bytes) (v : HtSig) (j : U32) (t : U64) (i : U32) (m : Node)
    (sig : Layer) : State :=
  (written v j.val ++ xmssBytes sig,
    xmssPkFromSig shake_128s i.val (xmssBytes sig) (Split.bytes m) pk (location j t),
    t.val / 512, t.val % 512)

theorem step_spec (sk m : Node) (pk : Bytes) (v : HtSig) (j : U32) (t : U64) (i : U32)
    (sig : Layer) (he : xmssBytes sig =
      xmssSign shake_128s (Split.bytes m) (Split.bytes sk) i.val pk (location j t)) :
    htStep shake_128s (Split.bytes sk) pk (written v j.val, Split.bytes m, t.val, i.val) j.val =
      progress pk v j t i m sig := by
  simp only [progress,he,htStep,Nat.shiftRight_eq_div_pow,location]
  rfl

end SlhSignRelease.Ht
