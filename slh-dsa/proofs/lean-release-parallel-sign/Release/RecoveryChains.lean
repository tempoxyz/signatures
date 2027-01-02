import Release.Chains
import Release.XmssDispatch
open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake
open slh_dsa_gate_b.slh_dsa.hashes.shake.Chains_3UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closure_3ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Wots
open Direct Sponge Batch Lanes
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem run_recovery (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 2#usize = ok t)
    (a : Address) (start steps : Slice U32) (valid : Valid start steps 35)
    (src : Slice Node) (len : src.val.length = 35) :
    let job : Chains_3 := ⟨seedWords seed,a,(),src,start,steps⟩
    ∃ out, run_15 job = ok {job with vals := out} ∧ Results seed a src start steps out := by
  obtain ⟨w,e,m,upper⟩ := largest steps valid.2.1
  have hw : w.val ≤ 15 := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem m
    have s := valid.2.2 i (by rw [valid.1,← valid.2.1];exact hi) hi
    omega
  obtain ⟨out,ho,lo,eo⟩ := schedule seed hs t ht a start steps valid 575 src _ 0#usize w 0#usize
    len (frame_init _ _) hw (by simp) (by simp;omega)
  have hv : run_15_loop0 a () src start steps (rateColumns (state t)) (lane 0#usize 0#u32)
      w 0#usize = ok out := ho
  refine ⟨out,?_,lo,?_⟩
  · dsimp only
    simp only [run_15,ht,bind_ok,splat_refines,initial,core.slice.Slice.iter,Mono.iter_copied,
      e,lift,
      core.option.Option.unwrap_or,hv]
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
theorem recovery_chains (s : Suite) (seed : Bytes) (hs : Prepared s seed)
    (a : Wots.Address) (src : Slice Node) (start steps : Slice U32)
    (len : src.val.length = 35) (valid : Valid start steps 35) :
    ∃ out, f_chains_3 s a () src start steps = ok out ∧ Results seed a src start steps out := by
  obtain ⟨hl,hk,ht,_⟩ := hs
  obtain ⟨out,run,eo⟩ := run_recovery seed hl s.template_f ht a start steps valid src len
  let job : Chains_3 := ⟨seedWords seed,a,(),src,start,steps⟩
  have soft : Chains_3.Insts.KeccakBackendsBackendClosure.call_once_2 job = ok {job with vals := out} := by
    unfold Chains_3.Insts.KeccakBackendsBackendClosure.call_once_2 typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
    change Std.bind (run_15 job) _ = _
    rw [show run_15 job = ok {job with vals := out} from run,bind_ok]
  have backend : keccak.Keccak.with_backend_21 s.keccak job = ok {job with vals := out} := by
    rw [verify_chains_portable]
    rw [soft,bind_ok]
  refine ⟨out,?_,eo⟩
  erw [f_chains_3,hk,backend,bind_ok]

end SlhSignRelease
