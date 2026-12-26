import Wots.Refill
import Chainwide.Load
open Aeneas Aeneas.Std Result ControlFlow
namespace slhdsa.X86.Wots
open WotsRust.core.core_arch.x86.avx512f
open DigestRust.core.core_arch.x86 (little address)
open WotsRust.sha256.x86.avx512

def loadLanes (v : LaneArray) := do
  let p ← WotsRust.core.slice.Slice.as_ptr (Array.to_slice v)
  let q ← WotsRust.core.ptr.const_ptr.RawPtrConstT.cast _root_.core.core_arch.x86.__m512i p
  _mm512_loadu_si512 q

theorem load_lanes_spec (v : LaneArray) :
    loadLanes v ⦃ reg => ∀ j : Fin 16, reg j = v.val[j.val]!.bv ⦄ := by
  let xs := v.val.map (fun x => (⟨x.bv⟩ : U32))
  let mem := v.val.flatMap ChainWideRust.MemoryElement.encode
  have eq : mem = xs.flatMap ChainWideRust.MemoryElement.encode := by
    simp only [mem,xs,List.flatMap_map]; rfl
  obtain ⟨size,words⟩ := Chain.packed_u32 xs
  have length : mem.length = 64 := by rw [eq,size]; simp [xs]
  unfold loadLanes
  simp only [WotsRust.core.slice.Slice.as_ptr,ChainWideRust.core.slice.Slice.as_ptr,
    Array.val_to_slice,WotsRust.core.ptr.const_ptr.RawPtrConstT.cast,
    GatherRust.core.ptr.const_ptr.RawPtrConstT.cast,bind_tc_eq,bind_ok]
  change _mm512_loadu_si512 ⟨mem,0⟩ ⦃ _ ⦄
  simp only [_mm512_loadu_si512,Nat.zero_add,length,le_refl,ite_true,step_simps]
  intro j
  rw [eq,words _ (by simp [xs])]
  simp (disch := simp) only [xs,getElem!_pos,List.getElem_map]

theorem signature_gather (sig : Slice U8) (pos : Nat) (src offsets : Reg) (mask : U16)
    (base : Fin 16 → Nat)
    (ranges : ∀ j, enabled mask j = true → (offsets j).toInt = (base j : Int) ∧ base j+pos+4 ≤ sig.length) :
    _mm512_mask_i32gather_epi32 1#i32 src mask offsets ⟨sig.val,pos⟩ ⦃ out =>
      ∀ j, out j = if enabled mask j then little sig.val (base j+pos) else src j ⦄ := by
  let p : GatherRust.ReadPtr I32 := ⟨sig.val,pos⟩
  have addr (j) (h : enabled mask j = true) : address p 1#i32 offsets j = (base j+pos : Nat) := by
    change (pos : Int) + 1 * (offsets j).toInt = _
    rw [(ranges j h).1]; omega
  have safe (j : Fin 16) (h : mask.bv.getLsbD j.val = true) :
      0 ≤ address p 1#i32 offsets j ∧ address p 1#i32 offsets j+4 ≤ (p.allocation.length : Int) := by
    rw [addr j h]
    have bound := (ranges j h).2
    change _ ∧ _ ≤ (sig.length : Int); omega
  change DigestRust.core.core_arch.x86.avx512f._mm512_mask_i32gather_epi32 _ _ _ _ p ⦃ _ ⦄
  unfold DigestRust.core.core_arch.x86.avx512f._mm512_mask_i32gather_epi32
  rw [if_pos ⟨by decide,safe⟩]
  simp only [step_simps]
  intro j
  by_cases h : enabled mask j = true
  · rw [if_pos h,addr j h,Int.toNat_natCast]; change (if enabled mask j then _ else _) = _; rw [if_pos h]
  · rw [if_neg h]; change (if enabled mask j then _ else _) = _; rw [if_neg h]


theorem signature_words (sig : Slice U8) (src offsets : Reg) (mask : U16) (s2 : Slice Reg)
    (base : Fin 16 → Nat) (size : s2.length ≤ 8)
    (ptr : 4*s2.length ≤ sig.length)
    (safe : ∀ j, enabled mask j = true → (offsets j).toInt = (base j : Int) ∧ base j+4*s2.length ≤ sig.length) :
    recover_loop4_loop1 src ⟨s2, 0⟩ (fun im => im) sig Store.control mask offsets 0#usize ⦃ im back =>
      (back im).slice.length = s2.length ∧
      ∀ k < s2.length, ∀ j : Fin 16, (back im).slice.val[k]! j =
        if enabled mask j then Spec.SHA256.word (bytes sig.val) (base j+4*k)
        else s2.val[k]! j ⦄ := by
  unfold recover_loop4_loop1
  apply loop.spec_decr_nat
    (measure := fun p : core.slice.iter.IterMut Reg × (core.slice.iter.IterMut Reg → core.slice.iter.IterMut Reg) × Usize =>
      s2.length - p.1.i)
    (inv := fun p => p.1.slice = s2 ∧ p.1.i ≤ s2.length ∧ p.2.2.val = 4 * p.1.i ∧
      ∀ fin : core.slice.iter.IterMut Reg, fin.slice.length = s2.length →
        (p.2.1 fin).slice.length = s2.length ∧
        ∀ k < s2.length, ∀ j : Fin 16, (p.2.1 fin).slice.val[k]! j =
          if k < p.1.i then
            if enabled mask j then Spec.SHA256.word (bytes sig.val) (base j + 4 * k)
            else s2.val[k]! j
          else fin.slice.val[k]! j)
  · rintro ⟨it, back, pos⟩ ⟨hs, hi, hpos, hback⟩
    simp only at hs hi hpos hback
    unfold recover_loop4_loop1.body
    step with core.slice.iter.IteratorIterMut.next.spec it as ⟨o, it1, nb, hs1, hnb_none, ho⟩
    cases o with
    | none =>
      obtain ⟨hge, hi1⟩ := ho
      simp only [step_simps, hnb_none]
      have hdone : it.i = s2.length := by rw [hs] at hge; omega
      obtain ⟨hl, hk⟩ := hback it1 (by simp [Slice.length, hs1, hs])
      refine ⟨hl, fun k hkl j => ?_⟩
      simpa only [hdone, if_pos hkl] using hk k hkl j
    | some slot =>
      obtain ⟨hlt, hslot, hi1, hnb_some⟩ := ho
      rw [hs] at hlt hslot
      have hpos_le : pos.val ≤ sig.val.length := by simp only [Slice.length] at ptr hlt; omega
      have hflat : List.flatMap ChainWideRust.MemoryElement.encode sig.val = sig.val := by
        simp [ChainWideRust.MemoryElement.encode]
      simp only [WotsRust.core.slice.Slice.as_ptr, ChainWideRust.core.slice.Slice.as_ptr,
        WotsRust.core.ptr.const_ptr.RawPtrConstT.add, ChainWideRust.core.ptr.const_ptr.RawPtrConstT.add,
        WotsRust.core.ptr.const_ptr.RawPtrConstT.cast, ChainWideRust.core.ptr.const_ptr.RawPtrConstT.cast,
        GatherRust.core.ptr.const_ptr.RawPtrConstT.cast, ChainWideRust.MemoryElement.width, hflat,
        Nat.zero_add, Nat.mul_one, hpos_le, ↓reduceIte, bind_ok]
      have valid : ∀ j, enabled mask j = true → (offsets j).toInt = (base j : Int) ∧ base j + pos.val + 4 ≤ sig.length :=
        fun j e => by obtain ⟨o, b⟩ := safe j e; exact ⟨o, by omega⟩
      step with signature_gather sig pos.val src offsets mask base valid as ⟨loaded, hload⟩
      step with Store.shuffle loaded as ⟨swapped, hswap⟩
      simp only [WotsRust.core.core_arch.x86.avx512f._mm512_mask_mov_epi32,
        ChainVectorRust.core.core_arch.x86.avx512f._mm512_mask_mov_epi32, bind_ok]
      have hpos_fit : pos.val + 4 ≤ Usize.max := by scalar_tac
      step with Usize.add_spec (x := pos) (y := 4#usize) hpos_fit as ⟨pos1, hpos1⟩
      refine ⟨hs1.trans hs, by omega, by omega, ?_, by omega⟩
      intro fin hfin
      have hfin' : ∀ x, (nb fin (some x)).slice.length = s2.length := fun x => by
        rw [hnb_some]; simpa [Slice.length, Slice.setAtNat] using hfin
      obtain ⟨hl, hk⟩ := hback _ (hfin' _)
      refine ⟨hl, fun k hkl j => ?_⟩
      rw [hk k hkl j]
      by_cases hlt_i : k < it.i
      · have hlt1 : k < it1.i := by omega
        simp only [hlt_i, hlt1, ↓reduceIte]
      · rw [if_neg hlt_i, hnb_some]
        by_cases heq_i : k = it.i
        · subst k
          have hlt1 : it.i < it1.i := by omega
          rw [if_pos hlt1]
          have hfin_lt : it.i < fin.slice.val.length := by simp only [Slice.length] at hfin hlt; omega
          simp only [Slice.setAtNat, Slice.from_val, List.getElem!_eq_getElem?_getD]
          rw [List.getElem?_set_self hfin_lt, Option.getD_some]
          by_cases e : enabled mask j = true
          · have e' : mask.bv.getLsbD j.val = true := e
            simp only [enabled, e', ↓reduceIte, hswap, hload, hpos]
            exact Digest.big_after_little _ _ (by rw [← hpos]; exact (valid j e).2)
          · have e' : mask.bv.getLsbD j.val = false := by revert e; unfold enabled; cases mask.bv.getLsbD j.val <;> simp
            simp only [enabled, e', Bool.false_eq_true, ↓reduceIte, hslot, List.getElem!_eq_getElem?_getD]
        · have hlt1 : ¬ k < it1.i := by omega
          rw [if_neg hlt1]
          simp only [Slice.setAtNat, Slice.from_val, List.getElem!_eq_getElem?_getD]
          rw [List.getElem?_set_ne (show it.i ≠ k by omega)]
  · refine ⟨rfl, Nat.zero_le _, by simp, fun fin hfin => ⟨hfin, fun k hkl j => by simp⟩⟩

theorem refill_empty_branch : recover_loop4_loop6 = recover_loop4_loop0 := rfl

theorem gather_empty_branch : recover_loop4_loop7 = recover_loop4_loop1 := rfl

end slhdsa.X86.Wots
