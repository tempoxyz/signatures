import Release.Hashes
import Release.Nonces
import Release.MatVec
import Release.Fuel

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.signing ml_dsa.signing.ExpandedSigningKeyMlDsa44 ml_dsa.crypto
namespace MlRelease.Signing
open DecodeStrict Wire KeyMath
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

abbrev Pool := ml_dsa.sampling.MaskPool
abbrev Encoded := Array U8 2420#usize

def emptyPool : Pool := ⟨Array.repeat 8#usize (Array.repeat 256#usize 0#u32),
  0#usize,0#usize,0#u16,()⟩

def zeroVec : Vec := Array.repeat 4#usize (Array.repeat 256#usize 0#u32)

private theorem init_pool : ml_dsa.sampling.MaskPoolUInt_46UInt_47UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_54UInt_16UInt_17UInt_15UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.new = ok emptyPool := by
  simp [ml_dsa.sampling.MaskPoolUInt_46UInt_47UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_54UInt_16UInt_17UInt_15UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.new, Mono.ha_default, Mono.MonoDefault.default,
    module_lattice.algebra.Polynomial, module_lattice.algebra.Elem, emptyPool]

private theorem init_vec :
    module_lattice.algebra.Vector.Insts.CoreDefaultDefault.default = ok zeroVec := by
  simp [module_lattice.algebra.Vector.Insts.CoreDefaultDefault.default,
    Mono.ha_default, Mono.MonoDefault.default, module_lattice.algebra.Polynomial,
    module_lattice.algebra.Elem, zeroVec]

/-- Unconditional reduction at the generated root. The remaining computation
is exactly the generated loop, its result check and the generated encoder. -/
theorem sign44_setup (sk : ExpandedSigningKey) (m : Slice U8) (rnd : Seed) :
    ∃ ss mu seed, ShakeState.Insts.CoreDefaultDefault.default = ok ss ∧
      wire mu = Spec.Keccak.shake256 (wire sk.tr ++ bytes m) 64 ∧
      wire seed = Spec.Keccak.shake256 (wire sk.K ++ wire rnd ++ wire mu) 64 ∧
      sign44 sk m rnd = (do
        let sig ← (do
          let r ← try_raw_sign_mu_loop ss (atAttempt 0) sk.s1_hat sk.s2_hat sk.t0_hat
            sk.A_hat mu seed zeroVec (some emptyPool)
          Mono.result_expect r (toStr "Rejection sampling failed to find a valid signature"))
        ml_dsa.SignatureMlDsa44.encode sig) := by
  let parts := (Array.make 1#usize [m]).to_slice
  obtain ⟨mu,hm,em⟩ := mu_refines sk.tr.to_slice parts
  obtain ⟨s,u,v,w,seed,last,hs,hu,hv,hw,hseed,eq⟩ := rho_refines sk.K rnd mu
  refine ⟨s,mu,seed,hs,?_,eq,?_⟩
  · simpa [parts,bytes,wire] using em
  · have l : typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.USIZE ≤ 4#usize := by
      unfold typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.USIZE; exact le_rfl
    rw [sign44,lift,bind_ok,sign_internal,Mono.ha_as_slice,bind_ok,hm,bind_ok,raw_sign_mu,
      try_raw_sign_mu,hs,bind_ok,Mono.ha_as_slice,bind_ok,hu,bind_ok,Mono.ha_as_slice,
      bind_ok,hv,bind_ok,Mono.ha_as_slice,bind_ok,hw,bind_ok,hseed,bind_ok]
    simp only [init_vec,ite_eq_left l,init_pool,bind_ok,nonces_start,
      core.iter.adapters.step_by.StepBy.Insts.CoreIterTraitsCollectIntoIterator.into_iter]
    rfl

end MlRelease.Signing
