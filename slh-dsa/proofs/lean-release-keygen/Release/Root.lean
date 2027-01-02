import Release.Tree
import Release.Address

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
open slh_dsa_gate_b.slh_dsa.xmss.XmssParams
namespace SlhKeygenRelease
abbrev Block := Array U8 16#usize
open Aeneas.Std.Mono
open slh_dsa.signing_key.SigningKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

def bytes (a : Block) := a.val.map Wire.byte

def keyBytes (k : slh_dsa.signing_key.SigningKey) : Bytes × Bytes :=
  let v := k.verifying_key
  (encodeSk ⟨bytes k.sk_seed, bytes k.sk_prf, bytes v.pk_seed, bytes v.pk_root⟩,
   encodePk ⟨bytes v.pk_seed, bytes v.pk_root⟩)

def topAddress : slh_dsa.address.WotsHash :=
  ⟨⟨6#u32⟩, ⟨0#u32⟩, ⟨0#u64⟩, ⟨0#u32⟩, ⟨0#u32⟩, ⟨0#u32⟩, ⟨0#u32⟩⟩

theorem top_address_eq : Address.hashView topAddress = Tree.top := by rfl

theorem batch_height : slh_dsa.xmss.BATCH_HEIGHT = ok 3#u32 := by
  unfold slh_dsa.xmss.BATCH_HEIGHT slh_dsa.wots.KEYS Mono.usize_trailing_zeros
  have he (v : BitVec System.Platform.numBits) (hv : v.toNat = 8) : v.ctz.toNat = 3 := by
    have hu : v = BitVec.ofNat System.Platform.numBits 8 := by
      simpa [hv] using (BitVec.ofNat_toNat System.Platform.numBits v).symm
    rw [hu]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide +kernel
  apply congrArg Result.ok
  apply UScalar.eq_of_val_eq
  change ((8#usize).bv.ctz.setWidth 32).toNat = 3
  rw [BitVec.toNat_setWidth,he (Usize.bv 8#usize) rfl]

theorem xmss_root_dispatch (ht : slh_dsa.hashes.shake.Shake) (sk : Block) :
    xmss_node.default ht sk 0#u32 9#u32 topAddress =
      xmss_node_bottom_up.default ht sk 0#u32 9#u32 topAddress := by
  rw [xmss_node.default, batch_height, bind_ok]
  rfl

private theorem cloneListLen_id {T : Type} :
    ∀ (xs : List T), cloneListLen (fun x => ok x) xs = ok ⟨xs, rfl⟩
  | [] => rfl
  | x :: xs => by simp [cloneListLen, cloneListLen_id xs]

private theorem clone_input (a : Block) :
    ha_clone_from_slice (N := 16#usize) (Array.to_slice a) = ok a := by
  unfold ha_clone_from_slice
  change (do let r ← cloneListLen (fun x : U8 => ok x) (Array.to_slice a).val
             if h : r.val.length = (16#usize).val then ok (Array.from r.val h)
             else fail Error.panic) = ok a
  rw [cloneListLen_id, bind_ok]
  simp [Array.to_slice, a.property]

/-- Algorithm 18 through the bottom-up XMSS call, including all three
    fixed-size input conversions and the returned key fields. -/
theorem keygen_eq_bottom_up (sk prf pk : Block) :
    keygen sk prf pk = (do
      let ht ← new_from_pk_seed pk
      let root ← xmss_node_bottom_up.default ht sk 0#u32 9#u32 topAddress
      ok ⟨sk, prf, ⟨pk, root⟩⟩) := by
  unfold keygen slh_keygen_internal slh_dsa.signing_key.SkSeed.Insts.CoreConvertFromSharedSliceU8.from
    slh_dsa.signing_key.SkPrf.Insts.CoreConvertFromSharedSliceU8.from
    slh_dsa.verifying_key.PkSeed.Insts.CoreConvertFromSharedSliceU8.from
  simp only [lift, bind_ok, clone_input]
  unfold from_seed_parts typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.U32
    typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.U32
  have hd : slh_dsa.address.WotsHash.Insts.CoreDefaultDefault.default =
      ok { topAddress with layer_adrs := ⟨0#u32⟩ } := by
    unfold slh_dsa.address.WotsHash.Insts.CoreDefaultDefault.default
    rw [U32.Insts.CoreConvertIntoU32BigEndian.into, bind_ok, U64.Insts.CoreConvertIntoU64BigEndian.into, bind_ok]
    rfl
  rw [hd, bind_ok, lift, bind_ok, zerocopy.byteorder.U32BigEndian.set, bind_ok]
  simp only [← xmss_root_dispatch]
  rfl

end SlhKeygenRelease

namespace SlhKeygenRelease
/-- The three arbitrary seed parts are unchanged, regardless of the
    contents of the computed root. -/
theorem keygen_of_root (sk prf pk root : Block) (ht : slh_dsa.hashes.shake.Shake)
    (hs : new_from_pk_seed pk = ok ht)
    (hr : xmss_node_bottom_up.default ht sk 0#u32 9#u32 topAddress = ok root) :
    keygen sk prf pk = ok ⟨sk, prf, ⟨pk, root⟩⟩ := by
  rw [keygen_eq_bottom_up, hs, bind_ok, hr, bind_ok]

theorem keygen_of_tree (sk prf pk root : Block) (ht : slh_dsa.hashes.shake.Shake)
    (hs : new_from_pk_seed pk = ok ht)
    (hr : xmss_node_bottom_up.default ht sk 0#u32 9#u32 topAddress = ok root)
    (he : bytes root = Tree.root (bytes sk) (bytes pk)) :
    (do let k ← keygen sk prf pk; ok (keyBytes k)) =
      ok (keyGenInternal shake_128s (bytes sk) (bytes prf) (bytes pk)) := by
  rw [keygen_of_root sk prf pk root ht hs hr, bind_ok, ← Tree.encode_eq]
  simp only [keyBytes, encodeSk, encodePk, he]

end SlhKeygenRelease

#print axioms SlhKeygenRelease.cloneListLen_id
#print axioms SlhKeygenRelease.clone_input
