import Release.Arithmetic

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open ml_dsa.signing ml_dsa.signing.ExpandedSigningKeyMlDsa44
open core.iter.adapters.step_by.StepBy.Insts.CoreIterTraitsIteratorIterator
namespace MlRelease.Signing
set_option maxHeartbeats 900000

abbrev Iter := core.iter.adapters.step_by.StepBy (core.ops.range.RangeInclusive U16)

def nonce (i : Nat) : U16 := ⟨BitVec.ofNat 16 (4*i)⟩

/-- The terminal iterator has consumed the final complete set of four nonces. -/
def atAttempt (i : Nat) : Iter :=
  ⟨⟨nonce (min i 16383),65532#u16,decide (16384 ≤ i)⟩,4#usize⟩

theorem nonces_start : signing_nonces = ok (atAttempt 0) := by
  unfold signing_nonces typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.U16
    typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.USIZE
  simp only [lift,bind_ok,core.ops.range.RangeInclusive.new]
  rfl

theorem nonce_val (i : Nat) (hi : i < 16384) :
    (nonce i).val = 4*i ∧ (nonce i).val + 3 < 65536 := by
  change (BitVec.ofNat 16 (4*i)).toNat = _ ∧ (BitVec.ofNat 16 (4*i)).toNat + 3 < _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

theorem nonces_next (i : Nat) (hi : i < 16384) :
    next (atAttempt i) = ok (some (nonce i),atAttempt (i+1)) := by
  have e := (nonce_val i hi).1
  have le : ¬ nonce i > 65532#u16 := by
    change ¬ 65532 < (nonce i).val
    omega
  have ne : ¬ 16384 ≤ i := by omega
  simp only [next,atAttempt,Nat.min_eq_left (show i ≤ 16383 by omega),ne,decide_false,
    le,Bool.false_or,Bool.false_eq_true,↓reduceIte,e,show (4#usize).val = 4 by rfl,
    show (65532#u16).val = 65532 by rfl]
  by_cases last : i = 16383
  · subst i; rfl
  · have notLast : ¬ 4*i+4 > 65532 := by omega
    rw [ite_eq_right notLast,Nat.min_eq_left (by omega : i+1 ≤ 16383),
      decide_eq_false (by omega : ¬ 16384 ≤ i+1)]
    rw [show 4*i+4 = 4*(i+1) by omega]; rfl

theorem nonces_end : next (atAttempt 16384) = ok (none,atAttempt 16384) := by rfl

theorem rejection_limit (sk : ExpandedSigningKey) (ss : ml_dsa.crypto.ShakeState)
    (mu seed : Array U8 64#usize) (w : module_lattice.algebra.Vector)
    (p : Option ml_dsa.sampling.MaskPool) :
    try_raw_sign_mu_loop ss (atAttempt 16384) sk.s1_hat sk.s2_hat sk.t0_hat sk.A_hat
      mu seed w p = ok (.Err ()) := by
  have exhausted : try_raw_sign_mu_loop.body ss sk.s1_hat sk.s2_hat sk.t0_hat sk.A_hat
      mu seed (atAttempt 16384) w p = ok (.done (.Err ())) := by
    rw [try_raw_sign_mu_loop.body,nonces_end,bind_ok]
    change Std.bind signature.error.Error.new _ = _
    rw [signature.error.Error.new,signature.error.Error.Insts.CoreDefaultDefault.default,bind_ok]
  unfold try_raw_sign_mu_loop
  rw [loop.eq_1]; dsimp only
  rw [exhausted,bind_ok]

end MlRelease.Signing
