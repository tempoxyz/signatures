import Release.Inputs
import Release.Parents

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
namespace SlhSignRelease
open Direct Batch
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem fixed_chunk {α : Type} (xs : List α) (f : α → Bytes) (n : Nat)
    (h : ∀ a, (f a).length = n) (i : Nat) (hi : i < xs.length) :
    ((xs.flatMap f).drop (i*n)).take n = f xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero => simp only [Nat.zero_mul,List.drop_zero,List.getElem_cons_zero]
              rw [← h a, List.take_left]
    | succ i =>
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (h a), List.getElem_cons_succ]
      exact ih _ (by simpa using hi)

def climbStep (seed : Bytes) (a : Adrs) (idx : Nat) (auth : Bytes) (st : Bytes × Nat)
    (j : Nat) : Bytes × Nat :=
  if idx / 2^j % 2 = 0 then
    (H shake_128s seed {a with word2 := j+1,word3 := st.2 / 2}
      (st.1 ++ block shake_128s auth j),st.2 / 2)
  else
    (H shake_128s seed {a with word2 := j+1,word3 := (st.2-1) / 2}
      (block shake_128s auth j ++ st.1),(st.2-1) / 2)

theorem climb_fold (seed : Bytes) (a : Adrs) (idx ti : Nat) (auth node : Bytes) (n : Nat) :
    climb shake_128s node idx ti auth n seed a =
      ((List.range n).foldl (climbStep seed a idx auth) (node,ti)).1 := by
  unfold climb
  have e : (fun (st : Bytes × Nat) (j : Nat) =>
      let (node,ti) := st
      if idx / 2^j % 2 = 0 then
        (H shake_128s seed {a with word2 := j+1,word3 := ti/2}
          (node ++ block shake_128s auth j),ti/2)
      else (H shake_128s seed {a with word2 := j+1,word3 := (ti-1)/2}
          (block shake_128s auth j ++ node),(ti-1)/2)) = climbStep seed a idx auth := by
    funext st j; cases st; rfl
  rw [e]

theorem tree_parity (idx ti j : Nat) (h : 2^(j+1) ∣ ti-idx) (hle : idx ≤ ti) :
    ti / 2^j % 2 = idx / 2^j % 2 := by
  obtain ⟨k,hk⟩ := h
  have et : ti = idx + k * 2 * 2^j := by
    rw [Nat.pow_succ, Nat.mul_comm _ k, ← Nat.mul_assoc, Nat.mul_right_comm] at hk
    omega
  rw [et,Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_right]

theorem climb_succ (seed : Bytes) (a : Adrs) (idx ti : Nat) (auth node : Bytes)
    (j : Nat) (h : 2^(j+1) ∣ ti-idx) (hle : idx ≤ ti) :
    (List.range (j+1)).foldl (climbStep seed a idx auth) (node,ti) =
      (H shake_128s seed {a with word2 := j+1,word3 := ti/2^(j+1)}
        (let cur := climb shake_128s node idx ti auth j seed a
         if idx/2^j % 2 = 0 then cur ++ block shake_128s auth j else block shake_128s auth j ++ cur),
       ti/2^(j+1)) := by
  have pos (k : Nat) (hk : k ≤ j) :
      ((List.range k).foldl (climbStep seed a idx auth) (node,ti)).2 = ti / 2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append,List.foldl_cons,List.foldl_nil,climbStep,
        ih (by omega),Nat.pow_succ,← Nat.div_div_eq_div_mul]
      have hp := tree_parity idx ti k (dvd_trans (Nat.pow_dvd_pow _ (by omega : k+1 ≤ j+1)) h) hle
      split <;> dsimp only; omega
  rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,climbStep,pos j le_rfl,
    climb_fold, Nat.pow_succ,← Nat.div_div_eq_div_mul]
  have hp := tree_parity idx ti j h hle
  have odd (x : Nat) (hx : x % 2 ≠ 0) : (x-1)/2 = x/2 := by omega
  split
  · rfl
  · rename_i hn; rw [odd _ (hp.trans_ne hn)]

namespace Recovery

abbrev Roots := Array Node 14#usize

def path (t : slh_dsa.fors.ForsMTSig) := t.auth.val.flatMap Split.bytes

def nodeAt (seed : Bytes) (a : Adrs) (t : slh_dsa.fors.ForsMTSig) (i digit n : Nat) :=
  let ti := i*4096 + digit
  let node := F shake_128s seed {a with word2 := 0, word3 := ti} (Split.bytes t.sk)
  climb shake_128s node digit ti (path t) n seed a

def Nodes (seed : Bytes) (base : Tree) (fs : Forest) (idx : Indices) (n : Nat) (roots : Roots) :=
  ∀ i (hi : i < 14), Split.bytes (roots.val[i]'(by simp;omega)) =
    nodeAt seed (treeView base) (fs.val[i]'(by simp;omega)) i (idx.val[i]'(by simp;omega)).val n

theorem step_node (seed : Bytes) (base : Tree) (fs : Forest) (idx : Indices) (j : U32)
    (hj : j.val < 12) (roots : Roots) (hn : Nodes seed base fs idx j.val roots)
    (i : Nat) (hi : i < 14) :
    hValue seed {base with tree_height := ⟨U32.wrapping_add j 1#u32⟩} idx j fs i
      (roots.val[i]'(by simp;omega)) =
      nodeAt seed (treeView base) (fs.val[i]'(by simp;omega)) i (idx.val[i]'(by simp;omega)).val
        (j.val+1) := by
  let t := fs.val[i]'(by simp;omega)
  let digit := (idx.val[i]'(by simp;omega)).val
  have dvd : 2^(j.val+1) ∣ i * 4096 + digit - digit := by
    rw [Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (show j.val+1 ≤ 12 by omega)) _
  have block_eq : block shake_128s (path t) j.val =
      Split.bytes (t.auth.val[j.val]'(by simp;omega)) := by
    exact fixed_chunk _ _ 16 node_length j.val (by simp;omega)
  have ej : (U32.wrapping_add j 1#u32).val = j.val + 1 := by
    rw [U32.wrapping_add_val_eq,UScalar.size_def,Nat.mod_eq_of_lt (by scalar_tac)]; rfl
  unfold nodeAt
  dsimp only
  erw [climb_fold,climb_succ _ _ _ _ _ _ _ dvd (by omega),block_eq, hValue,dite_eq_left ⟨hi,hj⟩]
  have ev := hn i hi
  unfold nodeAt at ev
  dsimp only at ev
  dsimp only
  rw [← ev]
  simp only [pair, joined, treeView, parent, leaf, ej,
    List.getElem?_eq_getElem (by simp;omega : i < idx.val.length)]
  split <;> rfl

end Recovery
end SlhSignRelease
