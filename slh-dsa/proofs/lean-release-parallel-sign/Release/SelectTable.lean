import Release.FillTable
open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205 ReleaseAdapters
open SlhSignRelease SlhSignRelease.Direct SlhSignRelease.Sponge SlhSignRelease.Wots
namespace SlhParallel.Chains
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def lookup (g : Grid) (i : Fin 35) : StateT Wots.Chain Result Node := fun it => do
  let (digit, it') ← chainNext it
  match digit with
  | none => fail .panic
  | some d =>
    let row ← Array.index_usize g (Usize.ofNatCore i.val (by scalar_tac))
    let x ← Array.index_usize row (UScalar.cast .Usize d)
    ok (x, it')

def consV {n : Nat} (x : Node) (v : Vector Node n) : Vector Node (n+1) :=
  (#v[x] ++ v).cast (by omega)

theorem select_steps (sk : Node) (seed : Bytes) (a : Wots.Address) (g : Grid)
    (hg : filled sk seed a 15 g) (n : Nat) (f : Fin n → Fin 35) (it : Wots.Chain)
    (hlen : (remaining it).length = n) (hb : ∀ d ∈ remaining it, d.val < 16) :
    ∃ (v : Vector Node n) (tail : Wots.Chain),
      StateT.run (Vector.ofFnM (fun i => lookup g (f i))) it = ok (v,tail) ∧
      ∀ i : Fin n, Split.bytes (v.toList[i.val]'(by simp)) =
        expected sk seed a (f i).val ((remaining it)[i.val]'(by rw [hlen];exact i.isLt)).val := by
  induction n generalizing it with
  | zero =>
    refine ⟨#v[],it,?_,fun i => Fin.elim0 i⟩
    rw [Vector.ofFnM_zero,StateT.run_pure];rfl
  | succ n ih =>
    obtain ⟨x,k,hk,ek⟩ := Wots.next it (by intro e;simp [e] at hlen)
    rw [ek] at hb
    have hx := hb x (by simp)
    have ex : (UScalar.cast .Usize x).val = x.val := by
      change (x.bv.setWidth UScalarTy.Usize.numBits).toNat = _
      rw [BitVec.toNat_setWidth,UScalar.bv_toNat,Nat.mod_eq_of_lt (by scalar_tac)]
    let r := f 0
    let y := atPos g r.val x.val r.isLt hx
    have hd : StateT.run (lookup g (f 0)) it = ok (y,k) := by
      change Std.bind (chainNext it) _ = _
      rw [hk,bind_pair];dsimp only
      erw [read_element _ _ (by simp),bind_ok,read_element _ _ (by simp [ex,hx]),bind_ok]
      simp only [ex, y, atPos, Fors.get, r, Usize.ofNatCore_val_eq]
    obtain ⟨v,tail,hv,ev⟩ := ih (fun i => f i.succ) k (by rw [ek,List.length_cons] at hlen;omega)
      (fun d hm => hb d (List.mem_cons_of_mem _ hm))
    refine ⟨consV y v,tail,?_,?_⟩
    · rw [Vector.ofFnM_succ',StateT.run_bind,hd,bind_tc_ok,StateT.run_bind]
      dsimp only
      rw [hv,bind_tc_ok,StateT.run_pure];rfl
    · intro i
      cases i using Fin.cases with
      | zero =>
        simpa [consV,Vector.toList_cast,ek,y,r] using hg (f 0).val x.val (f 0).isLt hx (by omega)
      | succ j =>
        simpa [consV,Vector.toList_cast,ek] using ev j

theorem select_job (sk : Node) (seed : Bytes) (a : Wots.Address) (g : Grid)
    (hg : filled sk seed a 15 g) (x : Node) :
    ∃ sig, slh_dsa.wots.WotsParams.wots_sign_from_table.default x g = ok sig ∧
      sig.val.flatMap Split.bytes =
        wotsSign shake_128s (Split.bytes x) (Split.bytes sk) seed (Wots.view a) := by
  obtain ⟨ds,cs,start,_,tail,hd,hc,ha,_,_,ed⟩ := wots_starts x
  let it := combined ds cs
  have hl : (remaining it).length = 35 := by simp [it,combined,remaining,pending]
  obtain ⟨start',tail',hs,es⟩ := starts it hl
  rw [ha] at hs
  cases Result.ok_injective hs
  have dig := es.symm.trans ed
  have hb (d : U16) (hm : d ∈ remaining it) : d.val < 16 := by
    have h := List.mem_map_of_mem (f := UScalar.val) hm
    rw [dig,wotsDigits,List.mem_append] at h
    rcases h with h|h <;> exact digit_bound _ _ _ _ h
  obtain ⟨v,k,hv,ev⟩ := select_steps sk seed a g hg 35 id it hl hb
  let sig := Array.from (n := 35#usize) v.toList (by simp)
  have hg' : hybrid_array.from_fn.Array_10ArrayU816UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn
      (it,g) = ok (sig,k,g) := by
    unfold hybrid_array.from_fn.Array_10ArrayU816UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn
    change Std.bind (StateT.run (Vector.ofFnM (fun i => lookup g (id i))) it) _ = _
    rw [hv,bind_ok];rfl
  have hsum : Mono.sum_map_u16_wrapping
      slh_dsa.wots.WotsParams.wots_sign_from_table.closure.Insts.CoreOpsFunctionFnMutTupleSharedU16.call_mut
      ⟨⟨ds.to_slice,0⟩,()⟩ = ok (Wots.sum ds.val) := Wots.sum_refines ds
  refine ⟨sig,?_,?_⟩
  · unfold slh_dsa.wots.WotsParams.wots_sign_from_table.default
    simp only [Mono.ha_as_slice,bind_ok,hd,Mono.ha_iter,core.slice.Slice.iter,Mono.iter_map,hsum,lift]
    erw [hc,bind_ok,bind_ok]
    erw [hg',bind_pair]
  · unfold wotsSign
    apply Fors.flat
    intro i hi
    rw [← dig,getElem!_pos _ _ (by rw [List.length_map,hl];exact hi),List.getElem_map]
    simpa only [sig,Array.from_val,Fors.get,expected,id_eq] using ev ⟨i,hi⟩

end SlhParallel.Chains
