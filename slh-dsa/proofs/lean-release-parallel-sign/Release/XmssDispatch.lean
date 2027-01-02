import Release.Portable
open Aeneas Aeneas.Std Result slh_dsa_gate_b
open slh_dsa_gate_b.keccak slh_dsa_gate_b.slh_dsa.hashes.shake

namespace SlhSignRelease

theorem verify_chains_portable (k : Keccak) (f : Chains_3) :
    Keccak.with_backend_21 k f = (do
      let c ←
        Chains_3.Insts.KeccakBackendsBackendClosure.call_once_2
          f
      ok { f with vals := c.vals }) := by
  simp only [Keccak.with_backend_21, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem tree_h_portable (k : Keccak) (f : Keccak.with_p1600.Closure_3) :
    Keccak.with_backend_13 k f = (do
      let (s, ht, i, a, a1, _) := f
      let c ←
        Keccak.with_p1600.Closure_3.Insts.KeccakBackendsBackendClosure.call_once_2
          f
      let (_, _, _, _, _, a2) := c
      ok (s, ht, i, a, a1, a2)) := by
  simp only [Keccak.with_backend_13, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem wots_t_portable (k : Keccak) (f : Keccak.with_p1600.Closure_7) :
    Keccak.with_backend_30 k f = (do
      let (i, s, wp, m, _) := f
      let c ←
        Keccak.with_p1600.Closure_7.Insts.KeccakBackendsBackendClosure.call_once_2
          f
      let (_, _, _, _, a) := c
      ok (i, s, wp, m, a)) := by
  simp only [Keccak.with_backend_30, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

end SlhSignRelease
