import Release.Blocks

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open module_lattice.montgomery Spec.Ntt
namespace MlRelease87.Transform
open Wire Montgomery

set_option maxHeartbeats 1300000
set_option maxRecDepth 4000

def specLayer (inv : Bool) := if inv then invNttLayer else nttLayer

def view (inv : Bool) (a : Signed) (k : Usize) := (a.val.map valQ,index inv k.val)

/-- One complete layer, including the mutable chunk reconstruction
and the schedule's next twiddle index. -/
theorem layer_refines (inv : Bool) (tab : Zetas) (ht : Valid tab)
    (len count k target : Usize) (sz : count.val * (2*len.val) = 256)
    (width : count.val = 256 / (2*len.val)) (hk : Room inv k.val count.val)
    (et : target.val = after inv k.val count.val) (a : Signed)
    (B : Int) (hB : B ≤ 10*8380417) (bx : Within B a.val) :
    ∃ b, layer inv len count a tab k = ok (b,target) ∧ Within (bounds inv B) b.val ∧
      view inv b target = specLayer inv (view inv a k) len.val := by
  have hw : 0 < 2*len.val := Nat.pos_of_ne_zero (fun e => by rw [e,Nat.mul_zero] at sz;omega)
  have hp : 0 < count.val := Nat.pos_of_ne_zero (fun e => by rw [e,Nat.zero_mul] at sz;omega)
  have le : 2*len.val ≤ 256 := by
    calc 2*len.val ≤ count.val*(2*len.val) := Nat.le_mul_of_pos_left _ hp
         _ = 256 := sz
  obtain ⟨w,hw',ew⟩ := wrapping_mul_ok 2#usize len (by scalar_tac)
  change w.val = 2*len.val at ew
  let c : Chunks := ⟨a.to_slice,w.val,0⟩
  obtain ⟨j,t,ys,he,ej,ey,ly,by',eq⟩ := blocks_refines inv len tab ht B hB count.val k count
    rfl hk c ew id a.val (by simp [c]) (by simp [c,ew,sz]) bx
  have e : j = target := UScalar.eq_of_val_eq (ej.trans et.symm)
  subst j
  simp only [c,List.take_zero,List.nil_append,ew,sz] at ey ly
  have ev : (Array.from_slice a t.slice).val = ys :=
    (Array.from_slice_val _ _ (by rw [ey,ly];rfl)).trans ey
  refine ⟨Array.from_slice a t.slice,?_,by rw [ev];exact by',?_⟩
  · simp only [layer,params_ok,bind_ok,lift,hw',Array.to_slice_mut,
      core.slice.Slice.chunks_exact_mut,show 0 < w.val by omega,↓reduceIte,
      Mono.iter_take_mut,Mono.identity_mut]
    apply DecodeStrict.bind_step he; rfl
  · change (List.map valQ _,index inv _) = _
    rw [ev,eq,width]
    cases inv <;> rfl

theorem begin_view (a : Signed) (input : module_lattice.algebra.Polynomial)
    (hc : DecodeStrict.canonicalPoly input)
    (e : a.val.map (·.val) = input.val.map (fun x => (x.val : Int))) :
    Within 8380416 a.val ∧ a.val.map valQ = input.val.map (·.val) := by
  constructor
  · intro x hx
    have h : x.val ∈ a.val.map (·.val) := List.mem_map.mpr ⟨x,hx,rfl⟩
    rw [e] at h
    obtain ⟨y,hy,ey⟩ := List.mem_map.mp h
    have := hc y hy
    unfold Bounded;omega
  · have h := congrArg (List.map (fun x : Int => (x % 8380417).toNat)) e
    simp only [List.map_map,Function.comp_def] at h
    unfold valQ
    rw [h]
    apply List.map_congr_left
    intro y hy
    have := hc y hy
    omega

theorem spec_input (a : module_lattice.algebra.Polynomial) (hc : DecodeStrict.canonicalPoly a) :
    let xs := ((residues a).toList.take Spec.Ntt.n).map (· % q)
    xs ++ List.replicate (Spec.Ntt.n - xs.length) 0 = a.val.map (·.val) := by
  simp [residues,Spec.Ntt.n]
  rw [List.take_of_length_le (by simp)]
  apply List.map_congr_left
  intro x hx
  exact Nat.mod_eq_of_lt (hc x hx)

private theorem norm_lt (inv : Bool) (x : Nat) (hx : x < 8380417) :
    normalize inv x < 8380417 := by
  unfold normalize
  split
  · apply Nat.mod_lt; decide
  · exact hx

theorem end_canonical (inv : Bool) (a : Signed) (out : module_lattice.algebra.Polynomial)
    (e : out.val.map (·.val) = (a.val.map valQ).map (normalize inv)) : DecodeStrict.canonicalPoly out := by
  intro x hx
  have he : x.val ∈ out.val.map (·.val) := List.mem_map.mpr ⟨x,hx,rfl⟩
  rw [e] at he
  obtain ⟨v,hv,ev⟩ := List.mem_map.mp he
  obtain ⟨y,_,ey⟩ := List.mem_map.mp hv
  have h := norm_lt inv v (ey ▸ valQ_lt y)
  exact ev ▸ h

end MlRelease87.Transform
