import MlReleaseAvx2.Table
import Release.Butterfly

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Ntt
open module_lattice.simd.avx2 ml_dsa.ntt.kernel.avx2
open MlRelease.DecodeStrict

namespace MlReleaseAvx2
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

/-- The modular pair relation used by both the scalar proof and the vector code. -/
def PairAt (inv : Bool) (idx : Nat) (a b x y : Reg) : Prop :=
  ∀ i, i < 8 → MlRelease.Transform.pair inv idx [residue (lane a i)] [residue (lane b i)] =
    ([residue (lane x i)], [residue (lane y i)])

theorem pair_agrees {inv : Bool} {idx : Nat} {a b x y : Reg} (hp : PairAt inv idx a b x y)
    (lt : idx < 256) (B : Int) (hB : B ≤ 10*8380417) (ha : Bounded a B) (hb : Bounded b B) :
    ∃ t, ml_dsa.ntt.kernel.ZETAS = ok t ∧
      ∀ i, i < 8 → ∃ u v, MlRelease.Transform.op inv
        (MlRelease.Wide.get t.zetas idx lt) (MlRelease.Wide.get t.zetas_qinv idx lt)
        (lane a i) (lane b i) = ok (u,v) ∧
        residue u = residue (lane x i) ∧ residue v = residue (lane y i) := by
  obtain ⟨t,ht,_,_,_,et⟩ := MlRelease.Twiddle.zetas_refines
  refine ⟨t,ht,fun i hi => ?_⟩
  obtain ⟨u,v,h,_,_,e⟩ := MlRelease.Transform.butterfly inv idx _ _ (et idx lt) (zeta_lt idx lt)
    B hB _ _ (ha i hi) (hb i hi)
  have eq := (e [] []).symm.trans (hp i hi)
  exact ⟨u,v,h, (List.cons.inj (congrArg Prod.fst eq)).1,
    (List.cons.inj (congrArg Prod.snd eq)).1⟩

abbrev Vectors := Array Reg 8#usize

def Within (a : Vectors) (B : Int) : Prop := ∀ j, j < 8 → Bounded a.val[j]! B

def nextBound (inv : Bool) (B : Int) : Int := if inv then 2*B else B + 8380416

/-- Four vector pairs, i.e. all 32 butterflies of one 64-coefficient tile.
Width is in registers, and the base block number is global to the layer. -/
def Layer (inv : Bool) (width blocks j : Nat) (a b : Vectors) : Prop :=
  ∀ k, k < 4 →
    let lo := 2*width*(k/width) + k%width
    let hi := lo + width
    let blk := j + k/width
    PairAt inv (if inv then 2*blocks-1-blk else blocks+blk)
      a.val[lo]! a.val[hi]! b.val[lo]! b.val[hi]!

private theorem read (a : Vectors) (i : Usize) (hi : i.val < 8) :
    Array.index_usize a i = ok a.val[i.val]! := by
  rw [array_index_ok _ _ hi,getElem!_pos _ _ (by simp; omega)]

private theorem offset (j k : Usize) (hj : j.val < 16) (hk : k.val < 4) :
    (j.wrapping_add k).val = j.val+k.val := by
  rw [Usize.wrapping_add_val_eq,Nat.mod_eq_of_lt (by rw [UScalar.size_def];scalar_tac)]

private theorem out_bound (B : Int) (a b c d e f g h : Reg)
    (ha : Bounded a B) (hb : Bounded b B) (hc : Bounded c B) (hd : Bounded d B)
    (he : Bounded e B) (hf : Bounded f B) (hg : Bounded g B) (hh : Bounded h B) :
    Within (Array.make 8#usize [a,b,c,d,e,f,g,h]) B := by
  intro j hj
  rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf
  · exact hg
  · exact hh

private theorem inverse_pair (h : Features) (a b : Reg) (f : Factor32) (idx : Nat)
    (hw : Twiddles f (fun _ => (q-zetas[idx]!)%q))
    (B : Int) (hB : 2*B < 2^31) (lo : 8380416 ≤ 2*B) (ha : Bounded a B) (hb : Bounded b B) :
    ∃ x y, inverse_butterfly a b f = ok (x,y) ∧ Bounded x (2*B) ∧ Bounded y (2*B) ∧
      PairAt true idx a b x y := by
  obtain ⟨x,y,hxy,bx,by',e⟩ := inverse_butterfly_refines h a b f _ hw B hB ha hb
  exact ⟨x,y,hxy,bx,fun i hi => by have := by' i hi; omega,e⟩

/-- Width 4 vector(s) per half block. -/
theorem ntt_layer_refines (h : Features) (a : Vectors) (blocks j : Usize)
    (hb : blocks.val ≤ 16) (hj : j.val + 1 ≤ blocks.val)
    (B : Int) (hB : B ≤ 10*8380417) (ha : Within a B) :
    ∃ out, ntt_layer a blocks j = ok out ∧ Within out (nextBound false B) ∧
      Layer false 4 blocks.val j.val a out := by
  obtain ⟨f0,hf0,ef0⟩ := zeta_refines h blocks j hb (by omega)
  obtain ⟨x0,x4,p0,b0,b4,e0⟩ :=
    forward_butterfly_refines h _ a.val[4]! _ _ ef0 B hB (ha 0 (by decide))
  obtain ⟨x1,x5,p1,b1,b5,e1⟩ :=
    forward_butterfly_refines h _ a.val[5]! _ _ ef0 B hB (ha 1 (by decide))
  obtain ⟨x2,x6,p2,b2,b6,e2⟩ :=
    forward_butterfly_refines h _ a.val[6]! _ _ ef0 B hB (ha 2 (by decide))
  obtain ⟨x3,x7,p3,b3,b7,e3⟩ :=
    forward_butterfly_refines h _ a.val[7]! _ _ ef0 B hB (ha 3 (by decide))
  refine ⟨Array.make 8#usize [x0,x1,x2,x3,x4,x5,x6,x7],?_,
    out_bound _ _ _ _ _ _ _ _ _ b0 b1 b2 b3 b4 b5 b6 b7,?_⟩
  · simp at p0 p1 p2 p3
    simp [ntt_layer,h.avx2,massert,↓reduceIte,bind_ok,
      read a 0#usize (by decide),read a 1#usize (by decide),
      read a 2#usize (by decide),read a 3#usize (by decide),
      read a 4#usize (by decide),read a 5#usize (by decide),
      read a 6#usize (by decide),read a 7#usize (by decide),
      hf0,p0,p1,p2,p3]
  · intro k hk
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3

/-- Width 2 vector(s) per half block. -/
theorem ntt_layer_1_refines (h : Features) (a : Vectors) (blocks j : Usize)
    (hb : blocks.val ≤ 16) (hj : j.val + 2 ≤ blocks.val)
    (B : Int) (hB : B ≤ 10*8380417) (ha : Within a B) :
    ∃ out, ntt_layer_1 a blocks j = ok out ∧ Within out (nextBound false B) ∧
      Layer false 2 blocks.val j.val a out := by
  obtain ⟨f0,hf0,ef0⟩ := zeta_refines h blocks j hb (by omega)
  have off1 : (j.wrapping_add 1#usize).val = j.val+1 := offset _ _ (by omega) (by decide)
  obtain ⟨f1,hf1,ef1⟩ := zeta_refines h blocks (j.wrapping_add 1#usize) hb (by omega)
  rw [off1] at ef1
  obtain ⟨x0,x2,p0,b0,b2,e0⟩ :=
    forward_butterfly_refines h _ a.val[2]! _ _ ef0 B hB (ha 0 (by decide))
  obtain ⟨x1,x3,p1,b1,b3,e1⟩ :=
    forward_butterfly_refines h _ a.val[3]! _ _ ef0 B hB (ha 1 (by decide))
  obtain ⟨x4,x6,p2,b4,b6,e2⟩ :=
    forward_butterfly_refines h _ a.val[6]! _ _ ef1 B hB (ha 4 (by decide))
  obtain ⟨x5,x7,p3,b5,b7,e3⟩ :=
    forward_butterfly_refines h _ a.val[7]! _ _ ef1 B hB (ha 5 (by decide))
  refine ⟨Array.make 8#usize [x0,x1,x2,x3,x4,x5,x6,x7],?_,
    out_bound _ _ _ _ _ _ _ _ _ b0 b1 b2 b3 b4 b5 b6 b7,?_⟩
  · simp at p0 p1 p2 p3
    simp [ntt_layer_1,h.avx2,massert,↓reduceIte,bind_ok,
      read a 0#usize (by decide),read a 1#usize (by decide),
      read a 2#usize (by decide),read a 3#usize (by decide),
      read a 4#usize (by decide),read a 5#usize (by decide),
      read a 6#usize (by decide),read a 7#usize (by decide),
      lift,hf0,hf1,p0,p1,p2,p3]
  · intro k hk
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3

/-- Width 1 vector(s) per half block. -/
theorem ntt_layer_2_refines (h : Features) (a : Vectors) (blocks j : Usize)
    (hb : blocks.val ≤ 16) (hj : j.val + 4 ≤ blocks.val)
    (B : Int) (hB : B ≤ 10*8380417) (ha : Within a B) :
    ∃ out, ntt_layer_2 a blocks j = ok out ∧ Within out (nextBound false B) ∧
      Layer false 1 blocks.val j.val a out := by
  obtain ⟨f0,hf0,ef0⟩ := zeta_refines h blocks j hb (by omega)
  have off1 : (j.wrapping_add 1#usize).val = j.val+1 := offset _ _ (by omega) (by decide)
  obtain ⟨f1,hf1,ef1⟩ := zeta_refines h blocks (j.wrapping_add 1#usize) hb (by omega)
  rw [off1] at ef1
  have off2 : (j.wrapping_add 2#usize).val = j.val+2 := offset _ _ (by omega) (by decide)
  obtain ⟨f2,hf2,ef2⟩ := zeta_refines h blocks (j.wrapping_add 2#usize) hb (by omega)
  rw [off2] at ef2
  have off3 : (j.wrapping_add 3#usize).val = j.val+3 := offset _ _ (by omega) (by decide)
  obtain ⟨f3,hf3,ef3⟩ := zeta_refines h blocks (j.wrapping_add 3#usize) hb (by omega)
  rw [off3] at ef3
  obtain ⟨x0,x1,p0,b0,b1,e0⟩ :=
    forward_butterfly_refines h _ a.val[1]! _ _ ef0 B hB (ha 0 (by decide))
  obtain ⟨x2,x3,p1,b2,b3,e1⟩ :=
    forward_butterfly_refines h _ a.val[3]! _ _ ef1 B hB (ha 2 (by decide))
  obtain ⟨x4,x5,p2,b4,b5,e2⟩ :=
    forward_butterfly_refines h _ a.val[5]! _ _ ef2 B hB (ha 4 (by decide))
  obtain ⟨x6,x7,p3,b6,b7,e3⟩ :=
    forward_butterfly_refines h _ a.val[7]! _ _ ef3 B hB (ha 6 (by decide))
  refine ⟨Array.make 8#usize [x0,x1,x2,x3,x4,x5,x6,x7],?_,
    out_bound _ _ _ _ _ _ _ _ _ b0 b1 b2 b3 b4 b5 b6 b7,?_⟩
  · simp at p0 p1 p2 p3
    simp [ntt_layer_2,h.avx2,massert,↓reduceIte,bind_ok,
      read a 0#usize (by decide),read a 1#usize (by decide),
      read a 2#usize (by decide),read a 3#usize (by decide),
      read a 4#usize (by decide),read a 5#usize (by decide),
      read a 6#usize (by decide),read a 7#usize (by decide),
      lift,hf0,hf1,hf2,hf3,p0,p1,p2,p3]
  · intro k hk
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3

/-- Width 4 vector(s) per half block. -/
theorem ntt_inverse_layer_2_refines (h : Features) (a : Vectors) (blocks j : Usize)
    (hb : blocks.val ≤ 16) (hj : j.val + 1 ≤ blocks.val)
    (B : Int) (hB : 2*B < 2^31) (lo : 8380416 ≤ 2*B) (ha : Within a B) :
    ∃ out, ntt_inverse_layer_2 a blocks j = ok out ∧ Within out (nextBound true B) ∧
      Layer true 4 blocks.val j.val a out := by
  obtain ⟨f0,hf0,ef0⟩ := inverse_zeta_refines h blocks j hb (by omega)
  obtain ⟨x0,x4,p0,b0,b4,e0⟩ :=
    inverse_pair h _ _ _ _ ef0 B hB lo (ha 0 (by decide)) (ha 4 (by decide))
  obtain ⟨x1,x5,p1,b1,b5,e1⟩ :=
    inverse_pair h _ _ _ _ ef0 B hB lo (ha 1 (by decide)) (ha 5 (by decide))
  obtain ⟨x2,x6,p2,b2,b6,e2⟩ :=
    inverse_pair h _ _ _ _ ef0 B hB lo (ha 2 (by decide)) (ha 6 (by decide))
  obtain ⟨x3,x7,p3,b3,b7,e3⟩ :=
    inverse_pair h _ _ _ _ ef0 B hB lo (ha 3 (by decide)) (ha 7 (by decide))
  refine ⟨Array.make 8#usize [x0,x1,x2,x3,x4,x5,x6,x7],?_,
    out_bound _ _ _ _ _ _ _ _ _ b0 b1 b2 b3 b4 b5 b6 b7,?_⟩
  · simp at p0 p1 p2 p3
    simp [ntt_inverse_layer_2,h.avx2,massert,↓reduceIte,bind_ok,
      read a 0#usize (by decide),read a 1#usize (by decide),
      read a 2#usize (by decide),read a 3#usize (by decide),
      read a 4#usize (by decide),read a 5#usize (by decide),
      read a 6#usize (by decide),read a 7#usize (by decide),
      hf0,p0,p1,p2,p3]
  · intro k hk
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3

/-- Width 2 vector(s) per half block. -/
theorem ntt_inverse_layer_1_refines (h : Features) (a : Vectors) (blocks j : Usize)
    (hb : blocks.val ≤ 16) (hj : j.val + 2 ≤ blocks.val)
    (B : Int) (hB : 2*B < 2^31) (lo : 8380416 ≤ 2*B) (ha : Within a B) :
    ∃ out, ntt_inverse_layer_1 a blocks j = ok out ∧ Within out (nextBound true B) ∧
      Layer true 2 blocks.val j.val a out := by
  obtain ⟨f0,hf0,ef0⟩ := inverse_zeta_refines h blocks j hb (by omega)
  have off1 : (j.wrapping_add 1#usize).val = j.val+1 := offset _ _ (by omega) (by decide)
  obtain ⟨f1,hf1,ef1⟩ := inverse_zeta_refines h blocks (j.wrapping_add 1#usize) hb (by omega)
  rw [off1] at ef1
  obtain ⟨x0,x2,p0,b0,b2,e0⟩ :=
    inverse_pair h _ _ _ _ ef0 B hB lo (ha 0 (by decide)) (ha 2 (by decide))
  obtain ⟨x1,x3,p1,b1,b3,e1⟩ :=
    inverse_pair h _ _ _ _ ef0 B hB lo (ha 1 (by decide)) (ha 3 (by decide))
  obtain ⟨x4,x6,p2,b4,b6,e2⟩ :=
    inverse_pair h _ _ _ _ ef1 B hB lo (ha 4 (by decide)) (ha 6 (by decide))
  obtain ⟨x5,x7,p3,b5,b7,e3⟩ :=
    inverse_pair h _ _ _ _ ef1 B hB lo (ha 5 (by decide)) (ha 7 (by decide))
  refine ⟨Array.make 8#usize [x0,x1,x2,x3,x4,x5,x6,x7],?_,
    out_bound _ _ _ _ _ _ _ _ _ b0 b1 b2 b3 b4 b5 b6 b7,?_⟩
  · simp at p0 p1 p2 p3
    simp [ntt_inverse_layer_1,h.avx2,massert,↓reduceIte,bind_ok,
      read a 0#usize (by decide),read a 1#usize (by decide),
      read a 2#usize (by decide),read a 3#usize (by decide),
      read a 4#usize (by decide),read a 5#usize (by decide),
      read a 6#usize (by decide),read a 7#usize (by decide),
      lift,hf0,hf1,p0,p1,p2,p3]
  · intro k hk
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3

/-- Width 1 vector(s) per half block. -/
theorem ntt_inverse_layer_refines (h : Features) (a : Vectors) (blocks j : Usize)
    (hb : blocks.val ≤ 16) (hj : j.val + 4 ≤ blocks.val)
    (B : Int) (hB : 2*B < 2^31) (lo : 8380416 ≤ 2*B) (ha : Within a B) :
    ∃ out, ntt_inverse_layer a blocks j = ok out ∧ Within out (nextBound true B) ∧
      Layer true 1 blocks.val j.val a out := by
  obtain ⟨f0,hf0,ef0⟩ := inverse_zeta_refines h blocks j hb (by omega)
  have off1 : (j.wrapping_add 1#usize).val = j.val+1 := offset _ _ (by omega) (by decide)
  obtain ⟨f1,hf1,ef1⟩ := inverse_zeta_refines h blocks (j.wrapping_add 1#usize) hb (by omega)
  rw [off1] at ef1
  have off2 : (j.wrapping_add 2#usize).val = j.val+2 := offset _ _ (by omega) (by decide)
  obtain ⟨f2,hf2,ef2⟩ := inverse_zeta_refines h blocks (j.wrapping_add 2#usize) hb (by omega)
  rw [off2] at ef2
  have off3 : (j.wrapping_add 3#usize).val = j.val+3 := offset _ _ (by omega) (by decide)
  obtain ⟨f3,hf3,ef3⟩ := inverse_zeta_refines h blocks (j.wrapping_add 3#usize) hb (by omega)
  rw [off3] at ef3
  obtain ⟨x0,x1,p0,b0,b1,e0⟩ :=
    inverse_pair h _ _ _ _ ef0 B hB lo (ha 0 (by decide)) (ha 1 (by decide))
  obtain ⟨x2,x3,p1,b2,b3,e1⟩ :=
    inverse_pair h _ _ _ _ ef1 B hB lo (ha 2 (by decide)) (ha 3 (by decide))
  obtain ⟨x4,x5,p2,b4,b5,e2⟩ :=
    inverse_pair h _ _ _ _ ef2 B hB lo (ha 4 (by decide)) (ha 5 (by decide))
  obtain ⟨x6,x7,p3,b6,b7,e3⟩ :=
    inverse_pair h _ _ _ _ ef3 B hB lo (ha 6 (by decide)) (ha 7 (by decide))
  refine ⟨Array.make 8#usize [x0,x1,x2,x3,x4,x5,x6,x7],?_,
    out_bound _ _ _ _ _ _ _ _ _ b0 b1 b2 b3 b4 b5 b6 b7,?_⟩
  · simp at p0 p1 p2 p3
    simp [ntt_inverse_layer,h.avx2,massert,↓reduceIte,bind_ok,
      read a 0#usize (by decide),read a 1#usize (by decide),
      read a 2#usize (by decide),read a 3#usize (by decide),
      read a 4#usize (by decide),read a 5#usize (by decide),
      read a 6#usize (by decide),read a 7#usize (by decide),
      lift,hf0,hf1,hf2,hf3,p0,p1,p2,p3]
  · intro k hk
    rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl|rfl
    · exact e0
    · exact e1
    · exact e2
    · exact e3

end MlReleaseAvx2
