import Release.BallStream
import Release.Pointwise

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak Spec.Fips204
open ml_dsa.sampling module_lattice.algebra
namespace MlRelease65.Ball
open Sponge Wire DecodeStrict
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

abbrev Acc := Spec.Ntt.Poly × Nat × XofState

def step (fuel : Nat) : Option Acc → Nat → Option Acc
  | none, _ => none
  | some (c, signs, xof), offset =>
    let i := 207 + offset
    match sampleInBallDraw fuel xof i with
    | none => none
    | some (j, xof') =>
      let val := if signs % 2 = 1 then Spec.Ntt.q - 1 else 1
      some ((c.set! i c[j]!).set! j val,signs / 2,xof')

private theorem no_result (fuel : Nat) (xs : List Nat) : xs.foldl (step fuel) none = none := by
  induction xs with
  | nil => rfl
  | cons a xs ih => exact ih

private def sign (s : U64) : Elem := if s.val % 2 = 1 then 8380416#u32 else 1#u32

private theorem sign_bit (s : U64) :
    ((s &&& 1#u64) != 0#u64) = true ↔ s.val % 2 = 1 := by
  have e : (s &&& 1#u64 : U64).val = s.val % 2 := by
    have h : (s &&& 1#u64 : U64).val = s.val &&& (1#u64).val := BitVec.toNat_and _ _
    rw [h,show (1#u64).val = 2^1-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
  rw [bne_iff_ne]
  constructor
  · intro h
    have h' : (s &&& 1#u64 : U64).val ≠ 0 := fun t => h (UScalar.eq_of_val_eq t)
    omega
  · intro h he
    rw [he,show (0#u64).val = 0 by rfl] at e
    omega

private def move (c : Polynomial) (i j : Usize) (hj : j.val < 256) (s : U64) : Polynomial :=
  (c.set i (c.val[j.val]'(by simp;omega))).set j (sign s)

private theorem move_view (c : Polynomial) (i j : Usize) (hj : j.val < 256) (s : U64) :
    residues (move c i j hj s) =
      ((residues c).set! i.val (residues c)[j.val]!).set! j.val
        (if s.val % 2 = 1 then Spec.Ntt.q - 1 else 1) := by
  have e : (residues c)[j.val]! = (c.val[j.val]'(by simp;omega)).val := by
    rw [getElem!_pos (residues c) _ (by simp [residues,hj])]
    simp [residues]
  rw [e]
  have es : (sign s).val = if s.val % 2 = 1 then Spec.Ntt.q - 1 else 1 := by
    unfold sign; split <;> rfl
  simp [move,residues,List.map_set,es]

private theorem move_canonical (c : Polynomial) (hc : canonicalPoly c) (i j : Usize)
    (hj : j.val < 256) (s : U64) : canonicalPoly (move c i j hj s) := by
  have write (a : Polynomial) (ha : canonicalPoly a) (k : Usize) (v : Elem) (hv : v.val < 8380417) :
      canonicalPoly (a.set k v) := by
    intro x hx
    rw [Array.set_val_eq] at hx
    rcases List.mem_or_eq_of_mem_set hx with h|h
    · exact ha _ h
    · exact h.symm ▸ hv
  apply write _ (write c hc i _ (hc _ (List.getElem_mem _))) j
  unfold sign; split <;> decide

private theorem body (i k : Usize) (hi : i.val < 256)
    (hn : Mono.range_next_usize ⟨i,256#usize⟩ = ok (some i,⟨k,256#usize⟩))
    (c : Polynomial) (s : U64) (r r' : shake.ShakeReader) (b b' : Block) (p p' j : Usize)
    (hj : j.val < 256)
    (hd : sample_in_ball_into_zeroed_loop0_loop0 r b p i = ok (r',b',p',j)) :
    sample_in_ball_into_zeroed_loop0.body ⟨i,256#usize⟩ c r b s p =
      ok (.cont (⟨k,256#usize⟩,move c i j hj s,r',b',s.wrapping_shr 1#u32,p')) := by
  have minus : sample_in_ball_into_zeroed.MINUS_ONE = ok 8380416#u32 := by
    unfold sample_in_ball_into_zeroed.MINUS_ONE ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q
    rw [show (8380417#u32 - 1#u32 : Result U32) = ok 8380416#u32 by rfl,bind_ok]; rfl
  have one : sample_in_ball_into_zeroed.ONE = ok 1#u32 := by
    unfold sample_in_ball_into_zeroed.ONE; rfl
  rw [sample_in_ball_into_zeroed_loop0.body,hn,bind_pair]
  dsimp only
  apply bind_step hd
  apply bind_step (ha_index_ok c j hj)
  apply bind_step (ha_index_mut_ok c i hi)
  simp only [lift,bind_ok,sign_bit,minus,one,move,sign]
  split <;> simp [ha_index_mut_ok (N := 256#usize) _ j hj] <;> rfl

theorem loop_refines (fuel rem off : Nat) (hrem : off+rem = 49)
    (i : Usize) (ei : i.val = 207+off) (c : Polynomial) (hc : canonicalPoly c)
    (r : shake.ShakeReader) (buf : Block) (s : U64) (p : Usize)
    (x : XofState) (h : Matches r buf p x) (z : Acc)
    (hz : (List.range' off rem).foldl (step fuel) (some (residues c,s.val,x)) = some z) :
    ∃ out, sample_in_ball_into_zeroed_loop0 ⟨i,256#usize⟩ c r buf s p = ok out ∧
      canonicalPoly out ∧ residues out = z.1 := by
  induction rem generalizing off i c r buf s p x with
  | zero =>
    have h0 : (residues c,s.val,x) = z := Option.some.inj hz
    refine ⟨c,?_,hc,by rw [← h0]⟩
    unfold sample_in_ball_into_zeroed_loop0
    rw [loop.eq_1]; simp [sample_in_ball_into_zeroed_loop0.body,range_next_ge i 256#usize
      (by change ¬ i.val < 256; omega)]
  | succ rem ih =>
    have hi : i.val < 256 := by omega
    obtain ⟨k,hn,ek⟩ := range_next_lt i 256#usize hi
    rw [List.range'_succ,List.foldl_cons,step,← ei] at hz
    cases hd : sampleInBallDraw fuel x i.val with
    | none =>
      rw [hd] at hz
      exact absurd ((no_result fuel _).symm.trans hz) (by simp)
    | some q =>
      obtain ⟨j,y⟩ := q
      obtain ⟨r',buf',p',b,he,hm,eb,hj⟩ := draw_refines i fuel r buf p x h j y hd
      have hb : b.val < 256 := by omega
      obtain ⟨sh,esh,ev⟩ := u64_shr_ok s 1#u32 (by decide)
      change sh.val = s.val / 2 at ev
      have hstep := body i k hi hn c s r r' buf buf' p p' b hb he
      rw [esh] at hstep
      obtain ⟨out,ho,co,eo⟩ := ih (off+1) (by omega) k (by omega) (move c i b hb s)
        (move_canonical c hc i b hb s) r' buf' sh p' y hm (by
          rw [move_view,eb,ev]
          rw [hd] at hz
          exact hz)
      refine ⟨out,?_,co,eo⟩
      unfold sample_in_ball_into_zeroed_loop0 at ho ⊢
      rw [loop.eq_1]; dsimp only; rw [hstep,bind_ok]; exact ho

end MlRelease65.Ball
