import Release.Inner

open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a
open module_lattice.montgomery
namespace MlRelease87.Transform

set_option maxHeartbeats 1200000
set_option maxRecDepth 4500

def bump (inv : Bool) (k : Usize) :=
  if inv then Usize.wrapping_sub k 1#usize else Usize.wrapping_add k 1#usize

/-- Factor out the half-width and direction shared by the sixteen
specializations of the extracted block loop. -/
noncomputable def blockStep (inv : Bool) (len : Usize) (tab : Zetas) (q : I32)
    (back : Chunks → Chunks) (k : Usize) (cem : Chunks) (i : Usize) :
    Result (ControlFlow ((Chunks → Chunks) × Usize × Chunks × Usize) (Usize × Chunks)) := do
  let (o,t,put) ← Mono.take_chunks_next_mut ⟨cem,i⟩
  match o with
  | none => ok (done (k,back (put t none).iter))
  | some block =>
    let zeta ← Array.index_usize tab.zetas k
    let zeta_qinv ← Array.index_usize tab.zetas_qinv k
    let k1 ← lift (bump inv k)
    let ((lo,hi),join) ← core.slice.Slice.split_at_mut block len
    let (im,restore) ← core.slice.Slice.iter_mut lo
    let (im1,restore1) ← core.slice.Slice.iter_mut hi
    let (z,unzip,unzip1) ← Mono.iter_zip_mut im im1
    let (z1,g,h) ← core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter_3 z
    let (cem1,i1,z2,back1,back2,back3) ←
      (if inv then ntt_inverse_layer_loop0_loop0 else ntt_layer_loop0_loop0)
        (fun s t1 => (put t1 (some s)).iter)
        (fun z3 => let ⟨im2,_⟩ := z3; im2) (fun z3 => let ⟨_,im2⟩ := z3; im2)
        q t zeta zeta_qinv z1
    ok (cont ((fun cem2 =>
      let im2 := back3 z2
      let im3 := back2 z2
      let (_,im4) := unzip1 {z with snd := (h {z1 with snd := im2}).snd}
      let (im5,_) := unzip {z with fst := (g {z1 with fst := im3}).fst}
      let s := restore1 im4
      let s1 := restore im5
      let s2 := join (s1,s)
      let cem3 := back1 s2 cem2
      back cem3), k1,cem1,i1))

noncomputable def blockLoop (inv : Bool) (len : Usize) (back : Chunks → Chunks)
    (tab : Zetas) (k : Usize) (q : I32) (cem : Chunks) (i : Usize) : Result (Usize × Chunks) :=
  loop (fun (f,j,c,n) => blockStep inv len tab q f j c n) (back,k,cem,i)

abbrev Signed := Array I32 256#usize

noncomputable def layer (inv : Bool) (len count : Usize) (f : Signed) (tab : Zetas)
    (k : Usize) : Result (Signed × Usize) := do
  let p ← params
  let (s,put) ← lift (Array.to_slice_mut f)
  let i ← lift (Usize.wrapping_mul 2#usize len)
  let (cem,restore) ← core.slice.Slice.chunks_exact_mut s i
  let (t,untake) ← Mono.iter_take_mut cem count
  let (t1,back1) ← Mono.identity_mut t
  let (k1,back) ← blockLoop inv len (fun c => c) tab k p.q t1.iter t1.n
  let cem1 := untake {t with iter := (back1 {t1 with iter := back}).iter}
  let s1 := restore cem1
  let f1 := put s1
  ok (f1,k1)

theorem forward_0 :
    ntt_layer = layer false 128#usize 1#usize := by rfl

theorem forward_1 :
    ntt_layer_1 = layer false 64#usize 2#usize := by rfl

theorem forward_2 :
    ntt_layer_2 = layer false 32#usize 4#usize := by rfl

theorem forward_3 :
    ntt_layer_3 = layer false 16#usize 8#usize := by rfl

theorem forward_4 :
    ntt_layer_4 = layer false 8#usize 16#usize := by rfl

theorem forward_5 :
    ntt_layer_5 = layer false 4#usize 32#usize := by rfl

theorem forward_6 :
    ntt_layer_6 = layer false 2#usize 64#usize := by rfl

theorem forward_7 :
    ntt_layer_7 = layer false 1#usize 128#usize := by rfl

theorem inverse_0 :
    ntt_inverse_layer = layer true 1#usize 128#usize := by rfl

theorem inverse_1 :
    ntt_inverse_layer_1 = layer true 2#usize 64#usize := by rfl

theorem inverse_2 :
    ntt_inverse_layer_2 = layer true 4#usize 32#usize := by rfl

theorem inverse_3 :
    ntt_inverse_layer_3 = layer true 8#usize 16#usize := by rfl

theorem inverse_4 :
    ntt_inverse_layer_4 = layer true 16#usize 8#usize := by rfl

theorem inverse_5 :
    ntt_inverse_layer_5 = layer true 32#usize 4#usize := by rfl

theorem inverse_6 :
    ntt_inverse_layer_6 = layer true 64#usize 2#usize := by rfl

theorem inverse_7 :
    ntt_inverse_layer_7 = layer true 128#usize 1#usize := by rfl

end MlRelease87.Transform
