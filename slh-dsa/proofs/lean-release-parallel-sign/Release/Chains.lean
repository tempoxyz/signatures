import Release.WotsDispatch
import Release.Schedule

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake
open slh_dsa_gate_b.slh_dsa.hashes.shake.Chains_2UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closure_3ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Wots
open Direct Sponge Batch Lanes
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def best (m : Option U32) (x : U32) :=
  match m with
  | none => some x
  | some y => some (if x.val < y.val then y else x)

theorem largest (steps : Slice U32) (h : steps.val.length = 35) :
    ∃ w, Mono.max_copied ⟨⟨steps,0⟩⟩ = ok (some w) ∧ w ∈ steps.val ∧ ∀ v ∈ steps.val, v ≤ w := by
  have go (xs : List U32) (y : U32) : ∃ w, xs.foldl best (some y) = some w ∧
      w ∈ y::xs ∧ ∀ v ∈ y::xs, v.val ≤ w.val := by
    induction xs generalizing y with
    | nil => exact ⟨y,rfl,by simp,by simp⟩
    | cons x xs ih =>
      obtain ⟨w,hw,hm,hb⟩ := ih (if x.val < y.val then y else x)
      refine ⟨w,hw,?_,?_⟩
      · simp only [List.mem_cons] at hm ⊢; split at hm <;> grind
      · have hh := hb _ (List.mem_cons_self ..)
        intro v hv
        simp only [List.mem_cons] at hv
        rcases hv with rfl|rfl|hv
        · split at hh <;> omega
        · split at hh <;> omega
        · exact hb _ (by simp [hv])
  unfold Mono.max_copied
  simp only [List.drop_zero]
  cases e : steps.val with
  | nil => simp [e] at h
  | cons x xs =>
    obtain ⟨w,hw,hm,hb⟩ := go xs x
    refine ⟨w,?_,hm,hb⟩
    apply congrArg Result.ok
    rw [List.foldl_cons, ← hw]
    apply congrArg (fun f => xs.foldl f (some x))
    funext o z; cases o <;> rfl

theorem initial :
    (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result (Array slh_dsa.hashes.shake.Lane 1#usize)) = ok (lane 0#usize 0#u32) := by
  simp [slh_dsa_gate_b.Aeneas.Std.Mono.ha_default,Mono.ha_default,Mono.MonoDefault.default]
  rfl

def Results (seed : Bytes) (a : Address) (src : Slice Node) (start steps : Slice U32) (out : Slice Node) :=
  out.val.length = 35 ∧ ∀ i (hi : i < src.val.length) (hd : i < start.val.length) (he : i < steps.val.length) (ho : i < out.val.length),
    Split.bytes out.val[i] = chain shake_128s (Split.bytes src.val[i]) start.val[i].val
      steps.val[i].val seed {view a with word2 := i}

theorem run_chains (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 2#usize = ok t)
    (a : Address) (start steps : Slice U32) (valid : Valid start steps 35)
    (src : Slice Node) (len : src.val.length = 35) :
    let job : Chains_2 := ⟨seedWords seed,a,(),src,start,steps⟩
    ∃ out, run_6 job = ok {job with vals := out} ∧ Results seed a src start steps out := by
  obtain ⟨w,e,m,upper⟩ := largest steps valid.2.1
  have hw : w.val ≤ 15 := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem m
    have s := valid.2.2 i (by rw [valid.1,← valid.2.1];exact hi) hi
    omega
  obtain ⟨out,ho,lo,eo⟩ := schedule seed hs t ht a start steps valid 575 src _ 0#usize w 0#usize
    len (frame_init _ _) hw (by simp) (by simp;omega)
  refine ⟨out,?_,lo,?_⟩
  · dsimp only
    simp only [run_6,ht,bind_ok,splat_refines,initial,core.slice.Slice.iter,Mono.iter_copied,
      e,lift,
      core.option.Option.unwrap_or,ho]
  intro i hi hd ht' hout
  have r := eo i (by omega)
  dsimp only at r
  rw [List.getElem?_eq_getElem hout,Option.getD_some] at r
  have le : steps.val[i].val ≤ w.val := upper _ (List.getElem_mem ht')
  by_cases hp : 0 < steps.val[i].val
  · exact r.1 (by unfold Pending;simp only [show (0#usize).val = 0 by rfl];omega)
  · rw [show steps.val[i].val = 0 by omega]
    exact r.2 (fun h => hp h.1)

end SlhSignRelease.Wots

namespace SlhSignRelease
open Direct Wots
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite

/-- The portable WOTS+ scheduler agrees pointwise with FIPS 205 chain
evaluation, including the digits requiring zero applications of F. -/
theorem chains_refines (s : Suite) (seed : Bytes) (hs : Prepared s seed)
    (a : Wots.Address) (src : Slice Node) (start steps : Slice U32)
    (len : src.val.length = 35) (valid : Valid start steps 35) :
    ∃ out, f_chains_2 s a () src start steps = ok out ∧ Results seed a src start steps out := by
  obtain ⟨hl,hk,ht,_⟩ := hs
  obtain ⟨out,run,eo⟩ := run_chains seed hl s.template_f ht a start steps valid src len
  let job : Chains_2 := ⟨seedWords seed,a,(),src,start,steps⟩
  have soft : Chains_2.Insts.KeccakBackendsBackendClosure.call_once_2 job = ok {job with vals := out} := by
    unfold Chains_2.Insts.KeccakBackendsBackendClosure.call_once_2 typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
    change Std.bind (run_6 job) _ = _
    rw [show run_6 job = ok {job with vals := out} from run,bind_ok]
  have backend : keccak.Keccak.with_backend_19 s.keccak job = ok {job with vals := out} := by
    rw [chains_portable]
    rw [soft,bind_ok]
  refine ⟨out,?_,eo⟩
  erw [f_chains_2,hk,backend,bind_ok]

end SlhSignRelease
