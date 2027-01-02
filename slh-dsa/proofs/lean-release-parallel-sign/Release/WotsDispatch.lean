import Release.Portable
open Aeneas Aeneas.Std Result slh_dsa_gate_b
open slh_dsa_gate_b.keccak slh_dsa_gate_b.slh_dsa.hashes.shake

namespace SlhSignRelease

theorem chains_portable (k : Keccak) (f : Chains_2) :
    Keccak.with_backend_19 k f = (do
      let c ←
        Chains_2.Insts.KeccakBackendsBackendClosure.call_once_2
          f
      ok { f with vals := c.vals }) := by
  simp only [Keccak.with_backend_19, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem prf_sk_many_portable (k : Keccak) (f : Many_10) :
    Keccak.with_backend_18 k f = (do
      let m ← Many_10.Insts.KeccakBackendsBackendClosure.call_once_2 f
      ok { f with out := m.out }) := by
  simp only [Keccak.with_backend_18, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

end SlhSignRelease
