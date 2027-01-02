import Release.Butterfly

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open module_lattice.montgomery
namespace MlRelease65.Transform

set_option maxHeartbeats 1500000
set_option maxRecDepth 4500

abbrev Chunks := core.slice.iter.ChunksExactMut I32
abbrev Taken := core.iter.adapters.take.Take Chunks
abbrev Zip := core.iter.adapters.zip.Zip Iter Iter
abbrev Back := Slice I32 → Taken → Chunks

noncomputable def inner (inv : Bool) (f : Back) (g h : Zip → Iter) (t : Taken) (z m : I32) (it : Zip) :=
  if inv then ntt_inverse_layer_loop0_loop0 f g h 8380417#i32 t z m it
  else ntt_layer_loop0_loop0 f g h 8380417#i32 t z m it

private def atEnd (f : Back) (g h : Zip → Iter) (t : Taken) (it : Zip) :=
  (t.iter,t.n,it,fun s (c : Chunks) => f s {t with iter := c},
    fun j : Zip => g {it with fst := j.fst},fun j : Zip => h {it with snd := j.snd})

private theorem end_inner (inv : Bool) (f : Back) (g h : Zip → Iter) (t : Taken) (z m : I32)
    (lo hi : Slice I32) (i : Nat) (hl : lo.val.drop i = []) :
    inner inv f g h t z m ⟨⟨lo,i⟩,⟨hi,i⟩⟩ =
      ok (atEnd f g h t ⟨⟨lo,i⟩,⟨hi,i⟩⟩) := by
  let it : Zip := ⟨⟨lo,i⟩,⟨hi,i⟩⟩
  have he : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_4 it =
      ok (none,it,fun t _ => t,fun t _ => t) := by
    simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_4,it,next_none _ _ hl]
  change inner inv f g h t z m it = _
  cases inv with
  | false =>
    simp only [inner,Bool.false_eq_true,↓reduceIte,ntt_layer_loop0_loop0]
    rw [loop.eq_1];dsimp only
    rw [ntt_layer_loop0_loop0.body,he,bind_ok];simp [atEnd,it]
  | true =>
    simp only [inner,↓reduceIte,ntt_inverse_layer_loop0_loop0]
    rw [loop.eq_1];dsimp only
    rw [ntt_inverse_layer_loop0_loop0.body,he,bind_ok];simp [atEnd,it]

def write (it : Iter) (i : Nat) (x : I32) : Iter := {it with slice := it.slice.setAtNat i x}

private theorem step_inner (inv : Bool) (f : Back) (g h : Zip → Iter) (t : Taken) (z m : I32)
    (lo hi : Slice I32) (i : Nat) (a b x y : I32) (xs ys : List I32)
    (hl : lo.val.drop i = a::xs) (hr : hi.val.drop i = b::ys) (hop : op inv z m a b = ok (x,y)) :
    inner inv f g h t z m ⟨⟨lo,i⟩,⟨hi,i⟩⟩ =
      inner inv (fun s t' => f s {t with iter := t'.iter})
        (fun j => g ⟨write j.fst i x,⟨hi,i⟩⟩) (fun j => h ⟨⟨lo,i⟩,write j.snd i y⟩)
        t z m ⟨⟨lo,i+1⟩,⟨hi,i+1⟩⟩ := by
  have hn : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_4
      ⟨⟨lo,i⟩,⟨hi,i⟩⟩ = ok (some (a,b),⟨⟨lo,i+1⟩,⟨hi,i+1⟩⟩,
        fun j p => {j with fst := match p with | none => j.fst | some w => write j.fst i w.1},
        fun j p => {j with snd := match p with | none => j.snd | some w => write j.snd i w.2}) := by
    simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_4,
      next_some _ _ _ _ hl,next_some _ _ _ _ hr]
    constructor <;> funext j p <;> cases p <;> rfl
  cases inv with
  | false =>
    simp only [op,Bool.false_eq_true,↓reduceIte] at hop
    obtain ⟨u,hu,e⟩ := DecodeStrict.bind_eq_ok hop
    simp only [Mono.i32_sub_wrapping,Mono.i32_add_wrapping,bind_ok] at e
    have e := Prod.mk.inj (Result.ok_injective e)
    simp only [inner,Bool.false_eq_true,↓reduceIte,ntt_layer_loop0_loop0]
    rw [loop.eq_1];dsimp only
    rw [ntt_layer_loop0_loop0.body,hn,bind_ok]
    simp [hu,Mono.i32_sub_wrapping,Mono.i32_add_wrapping,← e.1,← e.2]
  | true =>
    simp only [op,↓reduceIte,Mono.i32_add_wrapping,Mono.i32_sub_wrapping,bind_ok] at hop
    obtain ⟨u,hu,e⟩ := DecodeStrict.bind_eq_ok hop
    obtain ⟨v,hv,ev⟩ := DecodeStrict.bind_eq_ok e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective ev)
    simp only [inner,↓reduceIte,ntt_inverse_layer_loop0_loop0]
    rw [loop.eq_1];dsimp only
    rw [ntt_inverse_layer_loop0_loop0.body,hn,bind_ok]
    simp [hu,hv,Mono.i32_sub_wrapping,Mono.i32_add_wrapping]

/-- Both extracted zip traversals, including the delayed updates of
the two mutable slices and the callback restoring the complete block. -/
theorem inner_refines (inv : Bool) (j : Nat) (z m : I32) (hz : Twiddle.Lane j z m)
    (hw : Spec.Ntt.zetas[j]! < Spec.Ntt.q) (B : Int) (hB : B ≤ 10*8380417)
    (f : Back) (g h : Zip → Iter) (t : Taken) (lo hi : Slice I32)
    (i : Nat) (xs ys : List I32) (hl : lo.val.drop i = xs) (hr : hi.val.drop i = ys)
    (len : xs.length = ys.length) (bx : Within B xs) (by' : Within B ys) :
    ∃ it f' g' h', ∃ l r : Iter, ∃ us vs : List I32,
      inner inv f g h t z m ⟨⟨lo,i⟩,⟨hi,i⟩⟩ = ok (t.iter,t.n,it,f',g',h') ∧
      (∀ s c, f' s c = f s {t with iter := c}) ∧
      g' it = g ⟨l,⟨hi,i⟩⟩ ∧ h' it = h ⟨⟨lo,i⟩,r⟩ ∧
      l.slice.val = lo.val.take i ++ us ∧ r.slice.val = hi.val.take i ++ vs ∧
      us.length = xs.length ∧ vs.length = ys.length ∧
      Within (bounds inv B) us ∧ Within (bounds inv B) vs ∧
      (us.map valQ,vs.map valQ) = pair inv j (xs.map valQ) (ys.map valQ) := by
  induction xs generalizing i ys f g h with
  | nil =>
    obtain rfl : ys = [] := List.eq_nil_of_length_eq_zero len.symm
    refine ⟨_,_,_,_,⟨lo,i⟩,⟨hi,i⟩,[],[],end_inner inv f g h t z m lo hi i hl,
      fun _ _ => rfl,rfl,rfl,?_,?_,rfl,rfl,by simp [Within],by simp [Within],?_⟩
    · simpa [hl] using (List.take_append_drop i lo.val).symm
    · simpa [hr] using (List.take_append_drop i hi.val).symm
    · cases inv <;> rfl
  | cons a xs ih =>
    cases ys with
    | nil => simp at len
    | cons b ys =>
      obtain ⟨x,y,hop,hx,hy,eq⟩ := butterfly inv j z m hz hw B hB a b
        (bx _ (by simp)) (by' _ (by simp))
      rw [step_inner inv f g h t z m lo hi i a b x y xs ys hl hr hop]
      obtain ⟨it,f',g',h',l,r,us,vs,he,ef,eg,eh,el,er,lu,lv,bu,bv,ev⟩ :=
        ih (fun s t' => f s {t with iter := t'.iter})
          (fun j => g ⟨write j.fst i x,⟨hi,i⟩⟩) (fun j => h ⟨⟨lo,i⟩,write j.snd i y⟩)
          (i+1) ys (by rw [← List.drop_drop,hl];rfl) (by rw [← List.drop_drop,hr];rfl)
          (by simpa using len) (fun u hu => bx u (by simp [hu])) (fun u hu => by' u (by simp [hu]))
      refine ⟨it,f',g',h',write l i x,write r i y,x::us,y::vs,he,ef,eg,eh,
        restore _ _ _ _ _ hl _ _ el,restore _ _ _ _ _ hr _ _ er,by simp [lu],by simp [lv],?_,?_,?_⟩
      · simp [Within,hx];exact bu
      · simp [Within,hy];exact bv
      · simp only [List.map_cons,eq,← ev]

end MlRelease65.Transform
