import Avx2Dispatch.Output
import MlReleaseAvx2.Shuffle

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open ml_dsa.ntt.kernel module_lattice.algebra
namespace Avx2Dispatch

/-- These decisions are computed from the extraction, not from the host CPU. -/
theorem ml_features : has_avx2 = ok true ∧ has_avx512 = ok false := by
  exact ⟨by simp [has_avx2,avx2_cpuid.get,avx2_cpuid.init_get],rfl⟩

open ml_dsa.algebra.BaseField.Insts.Module_latticeNttNttFieldUInt_24UInt_25UInt_26UInt_21UInt_22UInt_23UInt_20UInt_9UInt_10UTermB1B0B0B0B0B0B0B0B0

theorem forward_selects (f : Polynomial) (out : NttPolynomial) :
    forward_into f out = avx2.ntt f out := by
  simp only [forward_into,ml_features.1,ml_features.2,bind_ok,Bool.false_eq_true,↓reduceIte,Aeneas.Std.bind_pure]

theorem inverse_row_selects (a b : Slice NttPolynomial) (minus : Option (NttPolynomial × NttPolynomial))
    (out : Polynomial) :
    dot_minus_ntt_inverse a b minus out = (do
      assert_row_bound a b
      avx2.dot_minus_ntt_inverse a b minus out) := by
  cases minus <;> simp only [dot_minus_ntt_inverse,ml_features.1,ml_features.2,bind_ok,
    Bool.false_eq_true,↓reduceIte,Aeneas.Std.bind_pure]

theorem rejection_feature : ml_dsa.sampling.rejection.avx2_cpuid.get = ok true := by
  simp [ml_dsa.sampling.rejection.avx2_cpuid.get,ml_dsa.sampling.rejection.avx2_cpuid.init_get]

/-- AVX2+BMI1+BMI2 are compilation targets. The remaining Keccak AVX-512
decision uses the initialized absent-feature cache interpretation. -/
theorem sponge_features (k : keccak.Keccak) :
    keccak.x86_avx2.InitToken.get k.x86.avx2 = ok true ∧
    keccak.x86_avx512.InitToken.get k.x86.avx512 = ok false := by
  constructor
  · rfl
  · unfold keccak.x86_avx512.InitToken.get keccak.x86_avx512.STORAGE Mono.atomic_u8_new
    rw [bind_ok]
    unfold core.sync.atomic.AtomicU8.load ReleaseAdapters.loadPortable
    rw [bind_ok]
    rfl

open ml_dsa.sampling.parallel.expand_matrix

theorem matrix_selects_four_way (k : keccak.Keccak) (f : CoSched) :
    keccak.Keccak.with_backend k f = (do
      let (cs, cs1) ← CoSched.Insts.KeccakBackendsBackendClosure.call_once_1 f
      ok ({ f with matrix := cs.matrix }, { f with tr := cs1.tr })) := by
  simp only [keccak.Keccak.with_backend,(sponge_features k).1,(sponge_features k).2,
    bind_ok,Bool.false_eq_true,↓reduceIte]

/-- A public verifier result that does not require any transform or sampling premise. -/
theorem verify_overlong (key : Array U8 1312#usize) (msg ctx : Slice U8)
    (sig : Array U8 2420#usize) (hc : 255 < ctx.val.length) :
    verify44 key msg ctx sig = ok (Spec.Fips204.verify Spec.Fips204.mlDsa44
      (key.val.map MlRelease.Wire.byte) (MlRelease.Wire.bytes msg)
      (MlRelease.Wire.bytes ctx) (sig.val.map MlRelease.Wire.byte)) := by
  have h : ctx.len > 255#usize := by change ctx.len.val > 255; simpa [Slice.len] using hc
  rw [verify44, ml_dsa.verifying.VerifyingKeyMlDsa44.verify_encoded_with_context,
    ite_eq_left h, Spec.Fips204.verify, ite_eq_left (by simpa [MlRelease.Wire.bytes] using hc)]

section
variable (available : target_feature_enabled "avx2" = true)
include available
open ml_dsa.algebra ml_dsa.encode ml_dsa.hint

theorem norm_agrees (x : Polynomial) (bound : U32) :
    norm_reaches_public_array x bound = norm_reaches_public_array_inline x bound := by
  simp [norm_reaches_public_array,norm_reaches_public_array.avx2,ml_features.1,ml_features.2,available,massert]

theorem sub_agrees (c : U32) (a : Polynomial) :
    sub_from_coefficients c a = sub_from_coefficients_inline c a := by
  simp [sub_from_coefficients,sub_from_coefficients.avx2,ml_features.1,ml_features.2,available,massert]

theorem unpack_z_agrees (s : Slice U8) (bits : Usize) (b : U32) (out : Polynomial) :
    unpack_z_coeffs s bits b out = unpack_z_coeffs_inline s bits b out := by
  simp [unpack_z_coeffs,unpack_z_coeffs.avx2,ml_features.1,ml_features.2,available,massert]

theorem decode_t1_agrees (s : Slice U8) (out : Polynomial) :
    decode_t1_poly s out = decode_t1_poly_inline s out := by
  simp [decode_t1_poly,decode_t1_poly.avx2,ml_features.1,ml_features.2,available,massert]

theorem use_hint_agrees (hint : Array Bool 256#usize) (r : Polynomial) (out : Slice U8) :
    use_hint_encode_w1_polynomial hint r out = use_hint_encode_w1_inline hint r out := by
  simp [use_hint_encode_w1_polynomial,use_hint_encode_w1_polynomial.avx2,
    ml_features.1,ml_features.2,available,massert]

end
end Avx2Dispatch
