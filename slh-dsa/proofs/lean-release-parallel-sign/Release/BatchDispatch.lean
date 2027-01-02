import Release.Portable
open Aeneas Aeneas.Std Result slh_dsa_gate_b
open slh_dsa_gate_b.keccak slh_dsa_gate_b.slh_dsa.hashes.shake

namespace SlhSignRelease

theorem f_many_portable (k : Keccak) (f : Many) :
    Keccak.with_backend k f = (do
      let (c, i) := f.fill_one
      let m ←
        Many.Insts.KeccakBackendsBackendClosure.call_once_2
          { f with fill_one := (c, i) }
      ok { f with out := m.out }) := by
  simp only [Keccak.with_backend, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem h_many_portable (k : Keccak) (f : Many_1) :
    Keccak.with_backend_1 k f = (do
      let (c, i) := f.fill_one
      let (c1, i1, fs, a) := c
      let m ←
        Many_1.Insts.KeccakBackendsBackendClosure.call_once_2
          { f with fill_one := ((c1, i1, fs, a), i) }
      ok { f with out := m.out }) := by
  simp only [Keccak.with_backend_1, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem fors_t_portable (k : Keccak) (f : Keccak.with_p1600.Closure_2) :
    Keccak.with_backend_12 k f = (do
      let (i, s, fr, m, _) := f
      let c ←
        Keccak.with_p1600.Closure_2.Insts.KeccakBackendsBackendClosure.call_once_2
          f
      let (_, _, _, _, a) := c
      ok (i, s, fr, m, a)) := by
  simp only [Keccak.with_backend_12, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

end SlhSignRelease
