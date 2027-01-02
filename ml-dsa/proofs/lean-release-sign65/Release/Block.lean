import Release.Layer

open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a
open module_lattice.montgomery
namespace MlRelease65.Transform
open DecodeStrict Sponge
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500

def Valid (tab : Zetas) : Prop :=
  ∀ j (hj : j < 256), Twiddle.Lane j (Wide.get tab.zetas j hj) (Wide.get tab.zetas_qinv j hj)

private theorem one_chunk (c : Chunks) (n : Usize) (hn : 0 < n.val)
    (le : c.i+c.chunk_size ≤ c.slice.val.length) :
    ∃ block k put, Mono.take_chunks_next_mut ⟨c,n⟩ =
        ok (some block,⟨{c with i := c.i+c.chunk_size},k⟩,put) ∧
      k.val = n.val-1 ∧ block.val = (c.slice.val.drop c.i).take c.chunk_size ∧
      ∀ (t : Taken) (s : Slice I32), s.val.length = c.chunk_size →
        c.i+c.chunk_size ≤ t.iter.slice.val.length →
        (put t (some s)).iter.slice.val = t.iter.slice.val.take c.i ++ s.val ++
          t.iter.slice.val.drop (c.i+c.chunk_size) := by
  obtain ⟨k,hk,ek,_⟩ := success (Usize.sub_spec (x := n) (y := 1#usize) hn)
  have step : c.i+c.chunk_size ≤ c.slice.length := le
  unfold Mono.take_chunks_next_mut core.iter.adapters.take.IteratorTake.next_mut
  simp only [show n.val ≠ 0 by omega,↓reduceIte,hk,bind_ok,
    core.slice.iter.IteratorChunksExactMut.next,step]
  refine ⟨_,k,_,rfl,ek,?_,?_⟩
  · simp
  · intro t s h l
    simp [Slice.length,h,l]

private theorem iterate (inv : Bool) (f : Back) (t : Taken) (z m : I32) (it : Zip) :
    ((if inv then ntt_inverse_layer_loop0_loop0 else ntt_layer_loop0_loop0)
      f (fun z3 => let ⟨im2,_⟩ := z3; im2) (fun z3 => let ⟨_,im2⟩ := z3; im2)
      8380417#i32 t z m it) = inner inv f (·.fst) (·.snd) t z m it := by
  cases inv <;> rfl

theorem block_refines (inv : Bool) (len : Usize) (tab : Zetas) (ht : Valid tab)
    (back : Chunks → Chunks) (k : Usize) (hk : k.val < 256)
    (hw : Spec.Ntt.zetas[k.val]! < Spec.Ntt.q)
    (c : Chunks) (n : Usize) (hn : 0 < n.val) (ec : c.chunk_size = 2*len.val)
    (xs : List I32) (ex : c.slice.val.drop c.i = xs) (le : c.i+c.chunk_size ≤ c.slice.val.length)
    (B : Int) (hB : B ≤ 10*8380417) (bx : Within B xs) :
    ∃ f n' us vs, blockStep inv len tab 8380417#i32 back k c n =
        ok (.cont (back ∘ f,bump inv k,{c with i := c.i+c.chunk_size},n')) ∧
      n'.val = n.val-1 ∧ us.length = len.val ∧ vs.length = len.val ∧
      Within (bounds inv B) us ∧ Within (bounds inv B) vs ∧
      (us.map valQ,vs.map valQ) = pair inv k.val ((xs.take len.val).map valQ)
        (((xs.drop len.val).take len.val).map valQ) ∧
      ∀ future : Chunks, c.i+c.chunk_size ≤ future.slice.val.length →
        (f future).slice.val = future.slice.val.take c.i ++ (us ++ vs) ++
          future.slice.val.drop (c.i+c.chunk_size) := by
  obtain ⟨block,n',put,hnxt,en,eb,restore⟩ := one_chunk c n hn le
  have bl : block.val.length = 2*len.val := by rw [eb,List.length_take,List.length_drop];omega
  obtain ⟨⟨⟨lo,hi⟩,join⟩,hs,ll,lh,el,eh,ej⟩ :=
    success (core.slice.Slice.split_at_mut.spec block len (by simp [Slice.length,bl];omega))
  simp only [Slice.length] at ll lh ej
  have lo_eq : lo.val = xs.take len.val := by
    rw [el,eb,ex,List.take_take,Nat.min_eq_left (by omega)]
  have hi_eq : hi.val = (xs.drop len.val).take len.val := by
    rw [eh,eb,ex,List.drop_take,show c.chunk_size - len.val = len.val by omega]
  let t : Taken := ⟨{c with i := c.i+c.chunk_size},n'⟩
  let g : Back := fun s t1 => (put t1 (some s)).iter
  obtain ⟨it,f',g',h',l,r,us,vs,hinner,ef,eg,eh',eu,ev,lu,lv,bu,bv,ep⟩ :=
    inner_refines inv k.val _ _ (ht _ hk) hw B hB g (·.fst) (·.snd) t lo hi 0 lo.val hi.val
      rfl rfl (by omega)
      (by intro x hx; rw [lo_eq] at hx; exact bx _ (List.mem_of_mem_take hx))
      (by intro x hx; rw [hi_eq] at hx; exact bx _ (List.mem_of_mem_drop (List.mem_of_mem_take hx)))
  simp only [List.take_zero,List.nil_append] at eu ev
  have ejoin := (ej l.slice r.slice (by rw [eu,lu,ll]) (by rw [ev,lv,lh])).1
  rw [eu,ev] at ejoin
  let f := f' (join (l.slice,r.slice))
  refine ⟨f,n',us,vs,?_,en,by omega,by omega,bu,bv,by rw [lo_eq,hi_eq] at ep;exact ep,?_⟩
  · rw [blockStep,hnxt,bind_ok]
    dsimp only
    apply bind_step (array_index_ok tab.zetas k hk)
    apply bind_step (array_index_ok tab.zetas_qinv k hk)
    simp only [lift,bind_ok]
    apply bind_step hs
    simp [core.slice.Slice.iter_mut,Mono.iter_zip_mut,
      core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter_3,iterate]
    apply bind_step hinner
    simp [eg,eh',f,t,Function.comp_def]
  · intro future hf
    unfold f
    rw [ef]
    have e := restore {t with iter := future} (join (l.slice,r.slice))
      (by rw [ejoin,List.length_append];omega) hf
    rw [ejoin] at e; exact e

end MlRelease65.Transform
