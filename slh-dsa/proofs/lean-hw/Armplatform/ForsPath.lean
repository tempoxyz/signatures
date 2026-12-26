import Armplatform.Parents
open Aeneas Aeneas.Std Result
namespace slhdsa.PlatformFors
open PlatformParent.Driver
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- `vals.get_mut(..k)` in bounds: the prefix, and a back function that writes a
prefix of the same length into place. -/
private theorem take_prefix {T : Type} {M : Usize} (a : Array T M) (k : Usize) (h : k.val ≤ M.val) :
    core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) a.to_slice ⟨k⟩
    ⦃ (o : Option (Slice T)) (back : Option (Slice T) → Slice T) =>
      ∃ s, o = some s ∧ s.val = a.val.slice 0 k.val ∧ s.length = k.val ∧
        ∀ s' : Slice T, s'.length = k.val → (a.from_slice (back (some s'))).val = a.val.setSlice! 0 s'.val ⦄ := by
  have fits : k ≤ a.to_slice.length := by simp [Array.to_slice, Slice.length]; scalar_tac
  simp only [core.slice.Slice.get_mut, core.slice.index.SliceIndexRangeToUsizeSlice.get_mut, if_pos fits,
    WP.spec_ok]
  refine ⟨_, rfl, by simp [Array.to_slice], by simp [Slice.length, Array.to_slice]; scalar_tac, ?_⟩
  intro s' hs'
  simp only [hs', _root_.dite_true]
  rw [Array.from_slice_val _ _ (by simp)]
  simp [Array.to_slice]

/-- The accelerated prefix followed by the scalar tail of one FORS path level. The
original caller always starts at zero; `stride` is `log_t + 1`. -/
def path (target : Target) {N} (sig : Slice U8) (pk_seed : Array U8 N) (st256 : Array U32 8#usize) (st512 : Array U64 8#usize) (adrs : address.Adrs)
    (k stride : Usize) (idx : Array U32 35#usize) (vals : Array (Array U8 N) 35#usize)
    (height : U32) (i : Usize) : Result ((Array U32 35#usize) × (Array (Array U8 N) 35#usize)) := do
  if i ≠ 0#usize then fors.fors_pk_from_sig_loop1_loop1 sig pk_seed st256 st512 adrs k stride idx vals height i
  else
    let (o, getBack) ←
      core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeToUsizeSlice (Array U8 N)) vals.to_slice { «end» := k }
    let (vs, expectBack) ← core.option.Option.expect_mut o (toStr "k <= K_MAX")
    let o1 ← lift (U32.checked_add height 1#u32)
    let i1 ← core.option.Option.expect o1 (toStr "FORS height fits in u32")
    let (n, out, ix) ← pathParents target st512 { adrs with word2 := i1 }
      vs idx.to_slice sig (UScalar.ofNatCore (stride.val - 1) (by have := stride.hBounds; omega)) (UScalar.cast .Usize height)
    fors.fors_pk_from_sig_loop1_loop1 sig pk_seed st256 st512 adrs k stride (idx.from_slice ix) (vals.from_slice (getBack (expectBack out))) height n

theorem path_spec (target : Target) {N : Usize} (p : params.Params) (hp : PN p N)
    (sig : Slice U8) (seed : hash.Seed N) (hs : SeedOk seed)
    (adrs : address.Adrs) (k : Usize) (hk : k.val = p.k.val) (stride : Usize)
    (hst : stride.val = p.a.val + 1)
    (vals0 : Array (Array U8 N) 35#usize) (idx0 : Array U32 35#usize)
    (h : U32) (hh : h.val < p.a.val) (hsig : sig.length = p.k.val * (1 + p.a.val) * N.val)
    (idx : Array U32 35#usize) (vals : Array (Array U8 N) 35#usize) (i : Usize) (hi : i.val ≤ k.val)
    (hdone : ∀ t, t < i.val →
      bytes (vals.val[t]!).val = Spec.H (paramsS p) (bytes seed.pk_seed.val)
        { adrsS adrs with word2 := h.val + 1, word3 := (idx0.val[t]!).val / 2 }
        (pairMsg (bytes (vals0.val[t]!).val)
          (Spec.block (paramsS p) (bytes sig.val) (t * (p.a.val + 1) + 1 + h.val)) (idx0.val[t]!).val) ∧
      (idx.val[t]!).val = (idx0.val[t]!).val / 2)
    (hrest : ∀ t, i.val ≤ t → vals.val[t]! = vals0.val[t]! ∧ idx.val[t]! = idx0.val[t]!) :
    path target sig seed.pk_seed seed.state seed.state512 adrs k stride idx vals h i ⦃ r =>
      ∀ t, t < k.val →
        bytes (r.2.val[t]!).val = Spec.H (paramsS p) (bytes seed.pk_seed.val)
          { adrsS adrs with word2 := h.val + 1, word3 := (idx0.val[t]!).val / 2 }
          (pairMsg (bytes (vals0.val[t]!).val)
            (Spec.block (paramsS p) (bytes sig.val) (t * (p.a.val + 1) + 1 + h.val)) (idx0.val[t]!).val) ∧
        (r.1.val[t]!).val = (idx0.val[t]!).val / 2 ⦄ := by
  unfold path
  split
  · exact fors_pk_from_sig_loop1_loop1_spec p hp sig seed hs adrs k hk stride hst vals0 idx0 h hh hsig
      idx vals i hi hdone hrest
  · rename_i start
    have zero : i=0#usize := by exact Classical.byContradiction start
    subst i
    have valsEq : vals=vals0 := by
      apply Aeneas.Std.Array.ext
      apply List.ext_getElem (by simp)
      intro t h h'
      rw [← getElem!_eq _ _ h,← getElem!_eq _ _ h']
      exact (hrest t (by simp)).1
    have idxEq : idx=idx0 := by
      apply Aeneas.Std.Array.ext
      apply List.ext_getElem (by simp)
      intro t h h'
      rw [← getElem!_eq _ _ h,← getElem!_eq _ _ h']
      exact (hrest t (by simp)).2
    subst vals0
    subst idx0
    have ha : p.a.val≤14 := hp.valid.a_le
    have hk35 : k.val≤35 := hk ▸ hp.valid.k_le
    have hcast : (UScalar.cast .Usize h).val=h.val := by scalar_tac
    apply WP.spec_bind (take_prefix vals k (by scalar_tac))
    rintro ⟨o,getBack⟩ ⟨active,ho,sliced,len,restore⟩
    subst ho
    simp only [core.option.Option.expect_mut, bind_ok]
    step as ⟨o1, r1, ho1, hr1⟩
    step as ⟨i1, hi1⟩
    have hval : i1.val = h.val + 1 := by rw [hi1, hr1]
    have acast : (UScalar.ofNatCore (stride.val - 1) (by have := stride.hBounds; omega) : Usize).val = p.a.val := by
      simp [hst]
    have bounds : SigBounds N.val (UScalar.ofNatCore (stride.val - 1) (by have := stride.hBounds; omega) : Usize).val (UScalar.cast .Usize h).val active.length sig := by
      intro t ht
      rw [acast,hcast]
      have endPos := fors_sib_bound p.a.val p.k.val N.val t h.val sig.length (by omega) hh hsig
      unfold siblingStart
      simpa only [Nat.add_one_mul,Nat.mul_comm N.val] using endPos
    apply WP.spec_bind (path_prefix target p hp seed.pk_seed seed.state seed.state512 hs
      {adrs with word2 := i1} active idx.to_slice sig _ _ (by rw [len]; simpa)
      (by scalar_tac) bounds)
    rintro ⟨n,out,ix⟩ ⟨used,post⟩
    obtain ⟨⟨ixlen,indexAt⟩,outlen,atNode⟩ := post
    have readIdx : (Array.from_slice idx ix).val=ix.val :=
      Array.from_slice_val _ _ (by simpa [Slice.length] using ixlen)
    have getActive (t) (ht : t<k.val) : active.val[t]! = vals.val[t]! := by
      rw [sliced]
      exact slice0_getElem! _ _ _ ht (by simp; omega)
    have restoreOut := restore out (by rw [outlen, len])
    have getOut (t) (ht : t<k.val) : (vals.from_slice (getBack (some out))).val[t]! = out.val[t]! := by
      rw [restoreOut,List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega,by change t-0<out.length; omega,by simp; omega⟩]
      rfl
    apply fors_pk_from_sig_loop1_loop1_spec p hp sig seed hs adrs k hk stride hst vals idx h hh hsig
      (Array.from_slice idx ix) (vals.from_slice (getBack (some out))) n (by omega)
    · intro t ht
      have kt : t<k.val := by omega
      have pos := indexAt t (by simp; omega)
      simp only [Array.val_to_slice,Nat.zero_add,Nat.zero_le,true_and,if_pos ht] at pos
      have updated : (nextIndex idx.val[t]!).val=idx.val[t]!.val/2 := by
        change ((idx.val[t]!).bv >>> 1).toNat = (idx.val[t]!).bv.toNat/2
        rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      have row := atNode t (by omega)
      simp only [if_pos ht] at row
      refine ⟨?_,by rw [readIdx,pos,updated]⟩
      rw [getOut t kt]
      have msg : sibling sig N.val p.a.val h.val t = Spec.block (paramsS p) (bytes sig.val) (t*(p.a.val+1)+1+h.val) := by
        unfold Spec.block
        rw [hp.n]
        simp [sibling,siblingStart,bytes,List.slice,List.map_take,List.map_drop,Nat.mul_comm N.val]
      simpa only [nodeBytes,pathParent,pathAddress,treeAddress,adrsS,pathData,Array.val_to_slice,
        getActive t kt,hval,acast,hcast,msg,updated,pairMsg] using row
    · intro t ht
      by_cases valid : t<35
      · have pos := indexAt t (by simpa)
        simp only [Array.val_to_slice,Nat.zero_add,Nat.zero_le,true_and,if_neg (by omega : ¬ t<n.val)] at pos
        refine ⟨?_,by rw [readIdx,pos]⟩
        by_cases kt : t<k.val
        · have row := atNode t (by omega)
          rw [if_neg (by omega),getActive t kt] at row
          rw [getOut t kt,row]
        · rw [restoreOut,List.getElem!_setSlice!_suffix _ _ _ _ (by change 0+out.length≤t; omega)]
      · constructor <;> rw [getElem!_neg _ _ (by simp; omega),getElem!_neg _ _ (by simp; omega)]
end slhdsa.PlatformFors
