import Release.Portable
open Aeneas Aeneas.Std Result slh_dsa_gate_b
open slh_dsa_gate_b.keccak slh_dsa_gate_b.slh_dsa.hashes.shake

namespace SlhSignRelease

theorem h_portable (k : Keccak) (f : Keccak.with_p1600.Closure_5) :
    Keccak.with_backend_25 k f = (do
      let (s, ht, i, a, a1, _) := f
      let c ←
        Keccak.with_p1600.Closure_5.Insts.KeccakBackendsBackendClosure.call_once_2
          f
      let (_, _, _, _, _, a2) := c
      ok (s, ht, i, a, a1, a2)) := by
  simp only [Keccak.with_backend_25, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem prf_sk_portable (k : Keccak) (f : Keccak.with_p1600.Closure_4) :
    Keccak.with_backend_24 k f = (do
      let (s, addr, i, x, _) := f
      let c ← Keccak.with_p1600.Closure_4.Insts.KeccakBackendsBackendClosure.call_once_2 f
      let (_, _, _, _, out) := c
      ok (s, addr, i, x, out)) := by
  simp only [Keccak.with_backend_24, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem f_portable (k : Keccak) (f : Keccak.with_p1600.Closure_6) :
    Keccak.with_backend_29 k f = (do
      let (s, addr, i, x, _) := f
      let c ← Keccak.with_p1600.Closure_6.Insts.KeccakBackendsBackendClosure.call_once_2 f
      let (_, _, _, _, out) := c
      ok (s, addr, i, x, out)) := by
  simp only [Keccak.with_backend_29, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem single_lane (s : Shake) :
    Shake.Insts.Slh_dsaHashesHashSuite.batch_fors_subtrees s = ok false := by
  simp only [Shake.Insts.Slh_dsaHashesHashSuite.batch_fors_subtrees, Keccak.with_backend_5,
    avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte,
    batch_fors_subtrees.IsParallel.Insts.KeccakBackendsBackendClosure.call_once_2]
  unfold typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE
  rfl

end SlhSignRelease
