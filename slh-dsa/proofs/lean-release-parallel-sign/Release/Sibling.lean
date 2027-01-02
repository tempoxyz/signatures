import Release.ForsAddress
import Release.WordFold

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake SlhSignRelease.Sponge
namespace SlhSignRelease.Batch
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
open Aeneas.Std.Mono Direct
theorem cloneListLen_id {T : Type} :
    ∀ (xs : List T), cloneListLen (fun x => ok x) xs = ok ⟨xs, rfl⟩
  | [] => rfl
  | x :: xs => by simp [cloneListLen, cloneListLen_id xs]

theorem ha_clone_u8 {N : Usize} (a : Array U8 N) :
    ha_clone a = ok a := by
  unfold ha_clone
  change (do let r ← cloneListLen (fun x : U8 => ok x) a.val
             ok (Array.from r.val (r.property.trans a.property))) = ok a
  rw [cloneListLen_id]
  simp

abbrev Forest := slh_dsa.fors.ForsSignature

def parent (idx : Indices) (level : U32) (i : Nat) := leaf idx i / 2^(level.val+1)

def pair (idx : Indices) (level : U32) (fs : Forest) (i : Nat) (hi : i < 14)
    (hl : level.val < 12) (x : Node) : Node × Node :=
  let t := fs.val[i]'(by simp; omega)
  let y := t.auth.val[level.val]'(by simp; omega)
  if (idx.val[i]'(by simp; omega)).val / 2^level.val % 2 = 0 then (x,y) else (y,x)

theorem select_pair (idx : Indices) (level : U32) (fs : Forest) (ft : Tree)
    (i : Usize) (hi : i.val < 14) (hl : level.val < 12) (x : Node) :
    ∃ a : Tree, slh_dsa.fors.ForsParams.fors_pk_from_sig.closure_3.Insts.CoreOpsFunctionFnTupleMutForsTreeUsizeSharedArrayU816.call
      (idx,level,fs,idx) (ft,i,x) = ok (pair idx level fs i.val hi hl x, a) ∧
      treeView a = { treeView ft with word3 := parent idx level i.val } := by
  obtain ⟨v,hv,ev⟩ := leaf_index idx i hi
  let j := U32.wrapping_add level 1#u32
  let k := U32.wrapping_shr v j
  have ej : j.val = level.val + 1 := by
    rw [show j = _ from rfl, U32.wrapping_add_val_eq, UScalar.size_def, Nat.mod_eq_of_lt (by scalar_tac)]
    rfl
  have ek : k.val = parent idx level i.val := by
    change (v.bv >>> (j.val % 32)).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by omega), ej, Nat.shiftRight_eq_div_pow,
      UScalar.bv_toNat, ev]; rfl
  let u := UScalar.cast .Usize level
  have eu : u.val = level.val := by
    simp only [u, UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt]; change level.val < _; scalar_tac
  have il : u.val < (12#usize).val := by simp; omega
  let z := idx.val[i.val]'(by simp; omega)
  have bit : (U16.wrapping_shr z level &&& 1#u16) = 0#u16 ↔ z.val / 2^level.val % 2 = 0 := by
    have e : (U16.wrapping_shr z level &&& 1#u16).val = z.val / 2^level.val % 2 := by
      change ((z.bv >>> (level.val % 16)) &&& 1#16).toNat = _
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by omega),
        Nat.shiftRight_eq_div_pow, UScalar.bv_toNat]
      exact Nat.and_two_pow_sub_one_eq_mod _ 1
    rw [← e]
    exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq h⟩
  refine ⟨{ft with tree_index := ⟨k⟩},?_,by rw [← ek]; rfl⟩
  unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.closure_3.Insts.CoreOpsFunctionFnTupleMutForsTreeUsizeSharedArrayU816.call
  change Std.bind (slh_dsa.fors.ForsParams.fors_pk_from_sig.closure.Insts.CoreOpsFunctionFnTupleUsize.call idx i) _ = _
  erw [hv,bind_ok,lift,bind_ok,lift,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok,
    Mono.ha_index_usize,read_element fs i hi,bind_ok,lift,bind_ok,Mono.ha_index_usize,read_element _ u il,bind_ok,
    ha_clone_u8,bind_ok,Mono.ha_index_usize,read_element idx i hi,bind_ok]
  simp only [lift, bind_ok, ha_clone_u8]
  unfold pair
  unfold z at bit
  simp only [bit, eu]
  split <;> rfl

end SlhSignRelease.Batch
