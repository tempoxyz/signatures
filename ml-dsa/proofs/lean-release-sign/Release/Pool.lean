import Release.MaskRows
import Release.Root

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.sampling ml_dsa.sampling.parallel module_lattice.algebra
open ml_dsa.sampling.MaskPoolUInt_46UInt_47UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_54UInt_16UInt_17UInt_15UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0
namespace MlRelease.Mask
open Wire DecodeStrict Signing KeyMath
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

abbrev Buffer := Array Polynomial 8#usize

theorem refill_refines (rho : Slice U8) (a : Buffer) (start : U16) (h : start.val+8 ≤ 65536) :
    ∃ b, refill_mask rho a start = ok b ∧
      ∀ i (hi : i < b.val.length), Correct (bytes rho) (start.val+i) b.val[i] := by
  obtain ⟨b,hb,lb,g⟩ := serial rho start 8#usize h a.to_slice (by simp)
  refine ⟨Array.from_slice a b,?_,?_⟩
  · simp only [refill_mask,Array.to_slice_mut,lift,bind_ok]
    apply bind_step hb;rfl
  · simp only [Array.from_slice_val a b lb]
    exact g

private theorem clone (p : Polynomial) : Polynomial.Insts.CoreCloneClone.clone p = ok p := by
  have cl (l : List U32) : Mono.cloneListLen (fun x : U32 => ok x) l = ok ⟨l,rfl⟩ := by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [Mono.cloneListLen,bind_ok,ih,bind_ok]
  simp only [Polynomial.Insts.CoreCloneClone.clone,Mono.ha_clone,Mono.MonoClone.clone]
  rw [cl,bind_ok,bind_ok]
  congr 1
  apply (Array.eq_iff _ _).mpr; exact Array.from_val _ _

def Half (rho : Bytes) (k : Nat) (buf : Buffer) (off : Nat) : Prop :=
  ∀ j (hj : j < 4) (hl : off+j < buf.val.length), Correct rho (k+j) buf.val[off+j]

private theorem copy_four (rho : Bytes) (k : Nat) (buf : Buffer)
    (off : Usize) (ho : off.val ≤ 4) (h : Half rho k buf off.val) (d : Vec) :
    ∃ y, next_vector_loop0_loop0 ⟨0#usize,4#usize⟩ buf off d 0#usize = ok y ∧
      CanonicalVec y ∧ vectorView y = expandMask mlDsa44 rho k := by
  have aux : ∃ y, next_vector_loop0_loop0 ⟨0#usize,4#usize⟩ buf off d 0#usize = ok y ∧
      ∀ j hj, Correct rho (k+j) (entry y j hj) := by
    apply rows d (fun i a => next_vector_loop0_loop0 ⟨i,4#usize⟩ buf off a 0#usize)
      (fun j _ p => Correct rho (k+j) p)
    · intro i ei a
      unfold next_vector_loop0_loop0
      rw [loop.eq_1];simp [next_vector_loop0_loop0.body,range_next_ge i 4#usize (by simp [ei])]
    · intro i j hi a hn _
      obtain ⟨t,ht,et⟩ := wrapping_add_ok off i (by scalar_tac)
      have hl : t.val < buf.val.length := by simp;omega
      let p := buf.val[t.val]
      have good : Correct rho (k+i.val) p := by
        simpa only [p,et] using h i.val hi (by omega)
      have zero : Usize.wrapping_add 0#usize i = i := by
        apply UScalar.eq_of_val_eq
        rw [Usize.wrapping_add_val_eq,UScalar.size_def]
        rw [show (0#usize).val = 0 by rfl,Nat.zero_add,Nat.mod_eq_of_lt i.hBounds]
      refine ⟨p,?_,good⟩
      have step : next_vector_loop0_loop0.body buf off 0#usize ⟨i,4#usize⟩ a =
          ok (.cont (⟨j,4#usize⟩,a.set i p)) := by
        rw [next_vector_loop0_loop0.body,hn,Sponge.bind_pair]
        simp only [lift,bind_ok,ht,zero]
        apply bind_step (array_index_ok buf t (by change t.val < 8;omega))
        apply bind_step (clone p)
        apply bind_step (ha_index_mut_ok a i hi);rfl
      unfold next_vector_loop0_loop0
      rw [loop.eq_1];dsimp only;rw [step,bind_ok]
  obtain ⟨y,hy,g⟩ := aux
  refine ⟨y,hy,all_rows (fun i hi => (g i hi).1),?_⟩
  apply _root_.Array.ext
  · simp [vectorView,expandMask];rfl
  intro j hj _
  have jl : j < 4 := by simpa [vectorView] using hj
  rw [← getElem!_pos (vectorView y) j hj,view_at y j jl]
  simp only [expandMask,_root_.Array.getElem_ofFn]
  exact (g j jl).2

/-- At an even attempt the buffer is empty. At an odd attempt exactly
four rows remain. The stored nonce wraps only after the final refill. -/
def Ready (rho : Bytes) (i : Nat) (p : Pool) : Prop :=
  (i%2 = 0 ∧ p.head = p.tail ∧ p.next_nonce.val = (4*i)%65536) ∨
  (i%2 = 1 ∧ p.head = 4#usize ∧ p.tail = 8#usize ∧
    p.next_nonce.val = (4*i+4)%65536 ∧ Half rho (4*i) p.buf 4)

theorem ready_zero (rho : Bytes) : Ready rho 0 emptyPool := .inl ⟨rfl,rfl,rfl⟩

private theorem finish (rho : Slice U8) (p p' : Pool) (d y : Vec)
    (step : next_vector_loop0.body rho 4#usize p d 0#usize = ok (.cont (p',y,4#usize))) :
    next_vector_loop0 p rho d 0#usize 4#usize = ok (y,p') := by
  have stop : next_vector_loop0.body rho 4#usize p' y 4#usize = ok (.done (y,p')) := by
    rw [next_vector_loop0.body,ite_eq_right (by decide)]
  unfold next_vector_loop0
  rw [loop.eq_1];dsimp only;rw [step,bind_ok]
  dsimp only
  rw [loop.eq_1];dsimp only;rw [stop,bind_ok]

private theorem consume (p : Pool) (buf : Buffer) (off last : Usize) (k : U16)
    (d y : Vec) (ho : off.val ≤ 4) (hl : off.val + 4 = last.val)
    (hy : next_vector_loop0_loop0 ⟨0#usize,4#usize⟩ buf off d 0#usize = ok y) :
    let n := core.cmp.impls.OrdUsize.min (Usize.wrapping_sub 8#usize off)
      (Usize.wrapping_sub 4#usize 0#usize)
    (do
      let out ← next_vector_loop0_loop0 ⟨0#usize,n⟩ buf off d 0#usize
      ok (ControlFlow.cont ({p with buf := buf,head := Usize.wrapping_add off n,tail := 8#usize,next_nonce := k},out,Usize.wrapping_add 0#usize n))) =
      ok (ControlFlow.cont (β := Vec × Pool)
        ({p with buf := buf,head := last,tail := 8#usize,next_nonce := k},y,4#usize)) := by
  have n : core.cmp.impls.OrdUsize.min (Usize.wrapping_sub 8#usize off)
      (Usize.wrapping_sub 4#usize 0#usize) = 4#usize := by
    have t := wrapping_sub_val 8#usize off (by change off.val ≤ 8;omega)
    have u := wrapping_sub_val 4#usize 0#usize (by decide)
    change (Usize.wrapping_sub 8#usize off).val = 8-off.val at t
    change (Usize.wrapping_sub 4#usize 0#usize).val = 4 at u
    unfold core.cmp.impls.OrdUsize.min
    split
    · exact UScalar.eq_of_val_eq u
    · rename_i e
      change ¬ (Usize.wrapping_sub 4#usize 0#usize).val < (Usize.wrapping_sub 8#usize off).val at e
      apply UScalar.eq_of_val_eq;change _ = 4;omega
  have add : Usize.wrapping_add off 4#usize = last := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq,show (4#usize).val = 4 by rfl,hl,UScalar.size_def,
      Nat.mod_eq_of_lt last.hBounds]
  have zero : Usize.wrapping_add 0#usize 4#usize = 4#usize := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_add_val_eq,show (0#usize).val = 0 by rfl,Nat.zero_add,UScalar.size_def,
      Nat.mod_eq_of_lt (4#usize).hBounds]
  dsimp only
  rw [n,hy,bind_ok,add,zero]

theorem next_refines (rho : Slice U8) (i : Nat) (_hi : i < 16384) (p : Pool)
    (hp : Ready (bytes rho) i p) :
    ∃ y p', next_vector p rho (nonce i) = ok (y,p') ∧
      Ready (bytes rho) (i+1) p' ∧ CanonicalVec y ∧
      vectorView y = expandMask mlDsa44 (bytes rho) (4*i) := by
  obtain ⟨d,hd⟩ := defaultVec
  rw [next_vector,hd,bind_ok,typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.USIZE]
  rcases hp with ⟨even,empty,en⟩|⟨odd,head,tail,en,h⟩
  · rw [Nat.mod_eq_of_lt (by omega)] at en
    obtain ⟨b,hb,g⟩ := refill_refines rho p.buf p.next_nonce (by omega)
    rw [en] at g
    have first : Half (bytes rho) (4*i) b 0 := by
      intro j hj hl
      simpa only [Nat.zero_add] using g j (by omega)
    have second : Half (bytes rho) (4*(i+1)) b 4 := by
      intro j hj hl
      rw [show 4*(i+1)+j = 4*i+(4+j) by omega]
      exact g _ hl
    obtain ⟨y,hy,cy,ey⟩ := copy_four (bytes rho) (4*i) b 0#usize (by decide) first d
    let k := core.num.U16.wrapping_add p.next_nonce (UScalar.cast .U16 8#usize)
    have ek : k.val = (4*(i+1)+4)%65536 := by
      have cast : UScalar.cast .U16 8#usize = 8#u16 := by
        apply UScalar.eq_of_val_eq
        change (BitVec.setWidth 16 (8#usize).bv).toNat = 8
        rw [BitVec.toNat_setWidth,show (8#usize).bv.toNat = 8 by rfl]
      unfold k;rw [cast]
      change (p.next_nonce.bv + (8#16)).toNat = _
      rw [BitVec.toNat_add,UScalar.bv_toNat,en,show (8#16).toNat = 8 by rfl]
      omega
    refine ⟨y,{p with buf := b,head := 4#usize,tail := 8#usize,next_nonce := k},
      finish rho p _ d y ?_,.inr ⟨by omega,rfl,rfl,ek,second⟩,cy,ey⟩
    rw [next_vector_loop0.body,ite_eq_left (by decide),ite_eq_left empty,hb,bind_ok]
    simp only [lift,bind_ok,Mono.range_into_iter]
    exact consume p b 0#usize 4#usize k d y (by decide) rfl hy
  · obtain ⟨y,hy,cy,ey⟩ := copy_four (bytes rho) (4*i) p.buf 4#usize (by decide) h d
    refine ⟨y,{p with head := 8#usize,tail := 8#usize},finish rho p _ d y ?_,
      .inl ⟨by omega,rfl,by dsimp only;rw [en];congr 1⟩,cy,ey⟩
    rw [next_vector_loop0.body,ite_eq_left (by decide),head,tail,ite_eq_right (by decide)]
    simp only [lift,bind_ok,Mono.range_into_iter]
    exact consume p p.buf 4#usize 8#usize p.next_nonce d y (by decide) rfl hy

end MlRelease.Mask
