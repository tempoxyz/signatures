import Release.Prf
import Release.PairBlock

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
namespace SlhKeygenRelease.Batch
open Aeneas.Std.Mono Direct
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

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

abbrev TreeAddr := slh_dsa.address.HashTree

def joined (p : Node × Node) := p.1.val.map Wire.byte ++ p.2.val.map Wire.byte

structure Parents (n : Usize) where
  first : U32
  nodes : Array Node n
  bound : first.val < 512
  size : n.val ≤ 64

variable {N : Usize}

def Parents.atFn (p : Parents N) := (p.first, p.nodes)

def pair (p : Parents N) (i : Nat) (hi : i < N.val / 2) : Node × Node :=
  (p.nodes.val[2*i]'(by rw [p.nodes.property]; omega),
   p.nodes.val[2*i+1]'(by rw [p.nodes.property]; omega))

def select (p : Parents N) (ft : TreeAddr) (i : Usize) : Result ((Node × Node) × TreeAddr) := do
  let r ← Mono.try_u32 i
  let j ← Mono.result_expect r (toStr "i < 32")
  let k ← lift (U32.wrapping_add p.first j)
  let u ← zerocopy.byteorder.U32BigEndian.set ft.tree_index k
  let l ← lift (Usize.wrapping_mul 2#usize i)
  let a ← Array.index_usize p.nodes l
  let x ← Mono.ha_clone a
  let l' ← lift (Usize.wrapping_mul 2#usize i)
  let r' ← lift (Usize.wrapping_add l' 1#usize)
  let b ← Array.index_usize p.nodes r'
  let y ← Mono.ha_clone b
  ok ((x,y), {ft with tree_index := u})

theorem select_pair (p : Parents N) (ft : TreeAddr) (i : Usize) (hi : i.val < N.val / 2) :
    ∃ a, select p ft i = ok (pair p i.val hi, a) ∧
      Address.tree a = { Address.tree ft with word3 := p.first.val + i.val } := by
  have hn := p.size
  have hf := p.bound
  obtain ⟨l,el,vl⟩ := Wire.wrapping_mul_ok 2#usize i (by scalar_tac)
  obtain ⟨r,er,vr⟩ := Wire.wrapping_add_ok l 1#usize (by scalar_tac)
  simp at vl vr
  have ec : (UScalar.cast .U32 i).val = i.val := by
    change (i.bv.setWidth 32).toNat = i.val
    rw [BitVec.toNat_setWidth,UScalar.bv_toNat,Nat.mod_eq_of_lt (by omega)]
  have ek : (p.first.wrapping_add (UScalar.cast .U32 i)).val = p.first.val + i.val := by
    rw [U32.wrapping_add_val_eq, ec, Nat.mod_eq_of_lt (by rw [UScalar.size_def]; scalar_tac)]
  unfold select
  rw [Mono.try_u32,core.num.tryFromUScalar,ite_eq_left (by scalar_tac),bind_ok,Mono.result_expect,
    bind_ok,lift,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok,el,lift,bind_ok,
    read_element p.nodes l (by omega),bind_ok,ha_clone_u8,bind_ok,bind_ok,er,lift,bind_ok,
    read_element p.nodes r (by omega),bind_ok,ha_clone_u8,bind_ok]
  refine ⟨{ft with tree_index := ⟨p.first.wrapping_add (UScalar.cast .U32 i)⟩},?_,?_⟩
  · simp only [pair, vl, vr]
  · simp only [Address.tree, ek]

theorem clone_tree (ft : TreeAddr) : slh_dsa.address.HashTree.Insts.CoreCloneClone.clone ft = ok ft := by
  simp only [slh_dsa.address.HashTree.Insts.CoreCloneClone.clone,
    zerocopy.byteorder.U32.Insts.CoreCloneClone.clone, zerocopy.byteorder.U64.Insts.CoreCloneClone.clone, bind_ok]

end SlhKeygenRelease.Batch
