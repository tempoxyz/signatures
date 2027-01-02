import Release.Parallel
import Release.Partial

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake SlhSignRelease.Sponge
open slh_dsa_gate_b.slh_dsa.hashes.shake.ManyUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0ForsTreeclosureUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0ForsTreeclosure_2ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Batch
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

abbrev Rows := Array (Array U64 1#usize) 17#usize
abbrev Two := Array (Array U64 1#usize) 2#usize
abbrev Payload := Array U64 12#usize

theorem rate_get (s : State) (j : Nat) (hj : j < 17) :
    ((rateColumns s).val[j]'(by simp; omega)) = singleton ⟨s.get j⟩ := by
  rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨
    j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem splat_refines (a : Buffer) : splat_2 a = ok (rateColumns (state a)) := by
  unfold splat_2
  apply tabulate
  intro i hi
  have h : i.val < 17 := hi
  have hr := read_element a i (by simp; omega)
  have he : ReleaseAdapters.splat 1#usize (a,i) =
      ok (singleton (a.val[i.val]'(by simp; omega))) := by
    unfold ReleaseAdapters.splat
    apply tabulate
    intro k hk
    rw [hr, bind_ok]
    have ek : k = 0#usize := UScalar.eq_of_val_eq (by change k.val = 0; simp at hk; omega)
    subst k; rfl
  rw [splat.closure_2.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut,
    hybrid_array.from_fn.Array_18U64UInt_4UTermB1.from_fn, he, bind_ok, rate_get _ _ h,
    lane _ _ (by omega)]

theorem initial_digest :
    Mono.array_from_fn_mut 2#usize run.closure_6.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut_1 () =
      ok (firstColumns State.zero) := by
  apply tabulate
  intro i hi
  have hd : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result (Array U64 1#usize)) = ok (singleton 0#u64) := by
    simp [slh_dsa_gate_b.Aeneas.Std.Mono.ha_default,Mono.ha_default, Mono.MonoDefault.default]; rfl
  rw [run.closure_6.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut_1, hd, bind_ok]
  rcases show i.val = 0 ∨ i.val = 1 by simp at hi; omega with h|h
  · obtain rfl : i = 0#usize := UScalar.eq_of_val_eq h; rfl
  · obtain rfl : i = 1#usize := UScalar.eq_of_val_eq h; rfl

theorem digest_words (s : State) :
    Mono.array_from_fn_mut 2#usize run.closure_7.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut
      (firstColumns s, 0#usize) = ok (Array.make 2#usize [⟨s.l0⟩,⟨s.l1⟩]) := by
  apply tabulate
  intro i hi
  unfold run.closure_7.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut
  change Std.bind (Array.index_usize (firstColumns s) i) _ = _
  rw [read_element _ i hi, bind_ok]
  have hr (x : U64) : Mono.ha_index_usize (singleton x) 0#usize = ok x := rfl
  rcases show i.val = 0 ∨ i.val = 1 by simp at hi; omega with h|h
  · obtain rfl : i = 0#usize := UScalar.eq_of_val_eq h
    change Std.bind (Mono.ha_index_usize (singleton (⟨s.l0⟩ : U64)) 0#usize) _ = _
    rw [hr, bind_ok]; rfl
  · obtain rfl : i = 1#usize := UScalar.eq_of_val_eq h
    change Std.bind (Mono.ha_index_usize (singleton (⟨s.l1⟩ : U64)) 0#usize) _ = _
    rw [hr, bind_ok]; rfl

def putBody {N : Usize} (l : Usize) (w : Array U64 N) (r : core.ops.range.Range Usize) (b : Rows) :
    Result (ControlFlow (core.ops.range.Range Usize × Rows) Rows) := do
  let (o,r') ← Mono.range_next_usize r
  match o with
  | none => ok (.done b)
  | some i =>
    let v ← Array.index_usize w i
    let j ← lift (Usize.wrapping_add 2#usize i)
    let (a,f) ← Array.index_mut_usize b j
    let (_,g) ← Mono.ha_index_mut_usize a l
    ok (.cont (r', f (g v)))

def putWords {N : Usize} (r : core.ops.range.Range Usize) (b : Rows) (l : Usize)
    (w : Array U64 N) : Result Rows :=
  loop (fun (it,buf) => putBody l w it buf) (r,b)

/-- Copy a payload into the rate columns, retaining seed, padding and all
other columns. This invariant permits reusing the block across iterations. -/
theorem copy_columns {N : Usize} (a : Rows) (w : Array U64 N) (n : Usize) (hn : n.val ≤ 12) (hw : n.val ≤ N.val) :
    ∃ b : Rows, putWords ⟨0#usize,n⟩ a 0#usize w = ok b ∧
      ∀ j (hj : j < 17), (b.val[j]'(by simp; omega)) =
        if h : 2 ≤ j ∧ j < 2 + n.val then singleton (w.val[j-2]'(by simp; omega))
        else (a.val[j]'(by simp; omega)) := by
  let inv (i : Usize) (b : Rows) := ∀ j (hj : j < 17), (b.val[j]'(by simp; omega)) =
      if h : 2 ≤ j ∧ j < 2 + i.val ∧ j - 2 < N.val then singleton (w.val[j-2]'(by simp; omega))
      else (a.val[j]'(by simp; omega))
  have go (rem : Nat) (i : Usize) (b : Rows) (h : i.val + rem = n.val) (hb : inv i b) :
      ∃ out, putWords ⟨i,n⟩ b 0#usize w = ok out ∧ inv n out := by
    induction rem generalizing b i with
    | zero =>
      have eq : i = n := UScalar.eq_of_val_eq (by omega)
      subst i
      have done : putBody 0#usize w ⟨n,n⟩ b = ok (.done b) := by
        rw [putBody, Wire.range_next_ge _ _ (by simp), bind_ok]; rfl
      refine ⟨b,?_,hb⟩
      unfold putWords
      rw [loop.eq_1]; dsimp only; rw [done, bind_ok]
    | succ rem ih =>
      obtain ⟨k,hk,ek⟩ := Wire.range_next_lt i n (by omega)
      obtain ⟨j,hj,ej⟩ := Wire.wrapping_add_ok 2#usize i (by scalar_tac)
      simp at ej
      have ri := read_element w i (by omega)
      have rj := read_element b j (by simp; omega)
      let x := w.val[i.val]'(by simp; omega)
      let next := b.set j (singleton x)
      have one (v : Array U64 1#usize) :
          ∃ z g, Mono.ha_index_mut_usize v 0#usize = ok (z,g) ∧ g x = singleton x := by
        rw [Mono.ha_index_mut_usize, Array.index_mut_usize, read_element _ _ (by simp), bind_tc_ok]
        refine ⟨_,_,rfl,?_⟩
        · apply Std.Array.ext
          apply List.ext_getElem
          · simp
          intro p hp _
          have ep : p = 0 := by simp at hp; omega
          subst p; simp [singleton, Array.make]
      have body : putBody 0#usize w ⟨i,n⟩ b = ok (.cont (⟨k,n⟩,next)) := by
        obtain ⟨z,g,hg,eg⟩ := one (b.val[j.val]'(by simp; omega))
        rw [putBody, hk, bind_pair]
        dsimp only
        rw [ri, bind_ok, lift, hj, bind_ok, Array.index_mut_usize, rj, bind_tc_ok,
          bind_pair, hg, bind_pair]
        change ok (ControlFlow.cont (_, b.set j (g x))) = _
        rw [eg]
      have hv : inv k next := by
        intro l hl
        simp only [next, Array.set_val_eq]
        by_cases e : l = j.val
        · subst l
          rw [List.getElem_set_self, dite_eq_left (by omega)]
          simp only [x, show j.val - 2 = i.val by omega]
        · rw [List.getElem_set_ne (by omega), hb l hl]
          split_ifs <;> first | rfl | omega
      obtain ⟨out,ho,eo⟩ := ih k next (by omega) hv
      refine ⟨out,?_,eo⟩
      unfold putWords at ho ⊢
      rw [loop.eq_1]; dsimp only; rw [body, bind_ok]; exact ho
  obtain ⟨b,he,hb⟩ := go n.val 0#usize a (by simp) (by
    intro j hj; rw [dite_eq_right (by simp; omega)])
  refine ⟨b,he,?_⟩
  intro j hj
  rw [hb j hj]
  split_ifs <;> first | rfl | omega

end SlhSignRelease.Batch
