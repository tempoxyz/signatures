import Release.Path.ConsecutiveSchedule

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake
open slh_dsa_gate_b.slh_dsa.hashes.shake.Chains_4UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closure_2ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Path.Consecutive.Wots
open SlhSignRelease.Batch (frame_init splat_refines)
open SlhSignRelease.Wots (Address view)
open Direct Sponge SlhSignRelease.Path.Consecutive.Batch Lanes
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem full_steps (steps : Slice U32) (e : steps.val = List.replicate 280 15#u32) :
    Mono.max_copied ⟨⟨steps,0⟩⟩ = ok (some 15#u32) := by
  unfold Mono.max_copied
  simp only [List.drop_zero, e]
  have go (n : Nat) :
      (List.replicate n 15#u32).foldl (fun best x =>
        match best with
        | none => some x
        | some y => some (if x.val < y.val then y else x)) (some 15#u32) = some 15#u32 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.foldl_cons]; exact ih
  rw [show 280 = 279 + 1 by rfl, List.replicate_succ, List.foldl_cons]
  exact congrArg Result.ok (go 279)

def Results (idx : Job) (seed : Bytes) (a : Address) (src : Slice Node) (start : Slice U32) (out : Slice Node) :=
  out.val.length = 280 ∧ ∀ i (hi : i < src.val.length) (hd : i < start.val.length) (ho : i < out.val.length),
    Split.bytes out.val[i] = chain shake_128s (Split.bytes src.val[i]) start.val[i].val
      (15 - start.val[i].val) seed (stamp (view a) idx.first.val i)

theorem run_chains (idx : Job) (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 2#usize = ok t)
    (a : Address) (start steps : Slice U32) (valid : Valid start steps 280) (es : steps.val = List.replicate 280 15#u32)
    (src : Slice Node) (len : src.val.length = 280) :
    let job : Chains_4 := ⟨seedWords seed,a,idx.atFn,src,start,steps⟩
    ∃ out, run_15 job = ok {job with vals := out} ∧ Results idx seed a src start out := by
  obtain ⟨out,ho,lo,eo⟩ := schedule idx seed hs t ht a start steps valid 4495 src _ 0#usize 15#u32 0#usize
    len (frame_init _ _) (by decide) (by decide) (by decide)
  refine ⟨out,?_,lo,?_⟩
  · dsimp only
    unfold run_15 Job.atFn
    change Std.bind (template (seedWords seed) 2#usize 2#usize) _ = _
    erw [ht,bind_ok,splat_refines,bind_ok,SlhSignRelease.Wots.initial,bind_ok,core.slice.Slice.iter,bind_ok,Mono.iter_copied,
      bind_ok,full_steps steps es,bind_ok,lift,bind_ok,core.option.Option.unwrap_or,ho,bind_ok]
  intro i hi hd hout
  have ht' : i < steps.val.length := by rw [valid.2.1];omega
  have eq := valid.2.2 i hd ht'
  have r := eo i (by omega)
  dsimp only at r
  rw [List.getElem?_eq_getElem hout,Option.getD_some] at r
  rw [show 15 - start.val[i].val = steps.val[i].val by omega]
  exact r.1 (by unfold Pending; simp only [show (0#usize).val = 0 by rfl, show (15#u32).val = 15 by rfl]
                have hv : steps.val[i].val = 15 := by simp only [es, List.getElem_replicate]; rfl
                omega)

end SlhSignRelease.Path.Consecutive.Wots

namespace SlhSignRelease.Path.Consecutive
open Direct SlhSignRelease.Path.Consecutive.Wots
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite

/-- The portable WOTS+ scheduler agrees pointwise with FIPS 205 chain
evaluation, for all eight rows of 35 chains, each with 15 applications of F. -/
theorem chains_refines (idx : Batch.Job) (s : Suite) (seed : Bytes) (hs : Prepared s seed)
    (a : SlhSignRelease.Wots.Address) (src : Slice Node) (start steps : Slice U32)
    (len : src.val.length = 280) (valid : Valid start steps 280) (es : steps.val = List.replicate 280 15#u32) :
    ∃ out, f_chains_4 s a idx.atFn src start steps = ok out ∧ Results idx seed a src start out := by
  obtain ⟨hl,hk,ht,_⟩ := hs
  obtain ⟨out,run,eo⟩ := run_chains idx seed hl s.template_f ht a start steps valid es src len
  let job : Chains_4 := ⟨seedWords seed,a,idx.atFn,src,start,steps⟩
  have soft : Chains_4.Insts.KeccakBackendsBackendClosure.call_once_2 job = ok {job with vals := out} := by
    unfold Chains_4.Insts.KeccakBackendsBackendClosure.call_once_2 typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
    change Std.bind (run_15 job) _ = _
    rw [show run_15 job = ok {job with vals := out} from run,bind_ok]
  have backend : keccak.Keccak.with_backend_27 s.keccak job = ok {job with vals := out} := by
    rw [chains_portable]
    rw [soft,bind_ok]
  refine ⟨out,?_,eo⟩
  erw [f_chains_4,hk,backend,bind_ok]

end SlhSignRelease.Path.Consecutive
