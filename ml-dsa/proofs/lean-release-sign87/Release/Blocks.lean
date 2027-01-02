import Release.Block

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open module_lattice.montgomery Spec.Ntt
namespace MlRelease87.Transform
open Wire DecodeStrict

set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

theorem zeta_lt (i : Nat) (hi : i < 256) : zetas[i]! < q := by
  obtain ⟨_,_,h⟩ := Twiddle.powers_refines
  exact (h i hi).1 ▸ (h i hi).2

def index (inv : Bool) (k : Nat) := if inv then k+1 else k-1

def Room (inv : Bool) (k count : Nat) : Prop :=
  if inv then count ≤ k ∧ k < 256 else 1 ≤ k ∧ k+count ≤ 256

def after (inv : Bool) (k count : Nat) := if inv then k-count else k+count

def blocks (inv : Bool) (len count k : Nat) (xs : List Nat) :=
  if inv then invNttLayerBlocks len count (index inv k) xs
  else nttLayerBlocks len count (index inv k) xs

private theorem bump_ok (inv : Bool) (k : Usize) (rem : Nat) (h : Room inv k.val (rem+1)) :
    k.val < 256 ∧ Room inv (bump inv k).val rem ∧
    index inv (bump inv k).val = k.val ∧ after inv (bump inv k).val rem = after inv k.val (rem+1) := by
  cases inv <;> simp only [Room,bump,index,after,Bool.false_eq_true,↓reduceIte] at h ⊢
  · obtain ⟨j,hj,ej⟩ := wrapping_add_ok k 1#usize (by scalar_tac)
    change j.val = k.val + 1 at ej
    rw [hj,ej];omega
  · have e : (Usize.wrapping_sub k 1#usize).val = k.val-1 :=
      wrapping_sub_val k 1#usize (by scalar_tac)
    rw [e];omega

private theorem blocks_step (inv : Bool) (k : Usize) (len rem : Nat) (xs us vs : List I32)
    (h : Room inv k.val (rem+1))
    (hp : (us.map valQ,vs.map valQ) = pair inv k.val ((xs.take len).map valQ)
        (((xs.drop len).take len).map valQ)) :
    blocks inv len (rem+1) k.val (xs.map valQ) =
      let tail := blocks inv len rem (bump inv k).val ((xs.drop (2*len)).map valQ)
      ((us ++ vs).map valQ ++ tail.1,tail.2) := by
  have e := (bump_ok inv k rem h).2.2.1
  have ek : 1 ≤ k.val := by cases inv <;> simp [Room] at h <;> omega
  unfold blocks
  rw [e]
  cases inv <;> simp only [pair,Bool.false_eq_true,↓reduceIte] at hp ⊢
  · simp only [nttLayerBlocks,index,Bool.false_eq_true,↓reduceIte,Nat.sub_add_cancel ek,
      List.splitAt_eq,List.map_drop,List.drop_drop,two_mul,List.map_append]
    simp only [List.map_take,List.map_drop] at hp
    rw [← hp]
  · simp only [invNttLayerBlocks,index,↓reduceIte,Nat.add_sub_cancel,
      List.splitAt_eq,List.map_drop,List.drop_drop,two_mul,List.map_append]
    simp only [List.map_take,List.map_drop] at hp
    rw [← hp]

private theorem rewind (s : Slice I32) (i w : Nat) (hi : i+w ≤ s.val.length)
    (t : Chunks) (ys : List I32) (ht : t.slice.val = s.val.take (i+w) ++ ys) :
    i+w ≤ t.slice.val.length ∧ t.slice.val.take i = s.val.take i ∧
    t.slice.val.drop (i+w) = ys := by
  have e : (s.val.take (i+w)).length = i+w := by simp [hi]
  rw [ht]
  refine ⟨by rw [List.length_append,e];omega,?_,?_⟩
  · rw [List.take_append_of_le_length (by omega),List.take_take,Nat.min_eq_left (by omega)]
  · exact List.drop_left' e

theorem blocks_refines (inv : Bool) (len : Usize) (tab : Zetas) (ht : Valid tab)
    (B : Int) (hB : B ≤ 10*8380417) (rem : Nat) (k n : Usize) (hn : n.val = rem)
    (hk : Room inv k.val rem) (c : Chunks) (ec : c.chunk_size = 2*len.val)
    (back : Chunks → Chunks) (xs : List I32) (ex : c.slice.val.drop c.i = xs)
    (sz : c.i + rem*c.chunk_size = c.slice.val.length) (bx : Within B xs) :
    ∃ j t ys, blockLoop inv len back tab k 8380417#i32 c n = ok (j,back t) ∧
      j.val = after inv k.val rem ∧ t.slice.val = c.slice.val.take c.i ++ ys ∧
      ys.length = rem*c.chunk_size ∧ Within (bounds inv B) ys ∧
      (ys.map valQ,index inv j.val) = blocks inv len.val rem k.val (xs.map valQ) := by
  induction rem generalizing k n c back xs with
  | zero =>
    have e : c.i = c.slice.val.length := by simpa using sz
    refine ⟨k,c,[],?_,by simp [after],by simp [e],by simp,by simp [Within],?_⟩
    · unfold blockLoop
      rw [loop.eq_1];dsimp only
      simp [blockStep,Mono.take_chunks_next_mut,core.iter.adapters.take.IteratorTake.next_mut,hn]
    · cases inv <;> rfl
  | succ rem ih =>
    rw [Nat.succ_mul] at sz
    have le : c.i+c.chunk_size ≤ c.slice.val.length := by omega
    obtain ⟨lk,rk,_,ak⟩ := bump_ok _ _ _ hk
    obtain ⟨f,n',us,vs,step,en,lu,lv,bu,bv,ep,ef⟩ :=
      block_refines inv len tab ht back k lk (zeta_lt _ lk) c n (by omega) ec xs ex le B hB bx
    let c' := {c with i := c.i+c.chunk_size}
    obtain ⟨j,t,ys,he,ej,et,ly,by',ey⟩ := ih (bump inv k) n' (by omega) rk c' ec (back ∘ f)
      (xs.drop (2*len.val)) (by simp only [c',← List.drop_drop,ex,ec])
      (by dsimp only [c'];omega) (fun x hx => bx _ (List.mem_of_mem_drop hx))
    obtain ⟨lt,ea,eb⟩ := rewind c.slice c.i c.chunk_size le t ys et
    refine ⟨j,f t,us++vs++ys,?_,ej.trans ak,?_,?_,?_,?_⟩
    · unfold blockLoop at he ⊢
      rw [loop.eq_1];dsimp only;rw [step,bind_ok];exact he
    · rw [ef t lt,ea,eb,List.append_assoc]
    · rw [List.length_append,List.length_append,lu,lv,ly,Nat.succ_mul]
      dsimp only [c'];omega
    · simp only [Within,List.mem_append,or_imp,forall_and]
      exact ⟨⟨bu,bv⟩,by'⟩
    · rw [blocks_step inv k _ rem xs us vs hk ep,← ey,List.map_append]

end MlRelease87.Transform
