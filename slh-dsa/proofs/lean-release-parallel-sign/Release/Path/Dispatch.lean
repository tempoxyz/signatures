import Release.Portable
open Aeneas Aeneas.Std Result slh_dsa_gate_b
open slh_dsa_gate_b.keccak slh_dsa_gate_b.slh_dsa.hashes.shake

namespace SlhSignRelease.Path

theorem lower_portable (k : Keccak) (f : Many_12) :
    Keccak.with_backend_22 k f = (do
      let m ← Many_12.Insts.KeccakBackendsBackendClosure.call_once_2 f
      ok { f with out := m.out }) := by
  simp only [Keccak.with_backend_22, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem upper_portable (k : Keccak) (f : Many_13) :
    Keccak.with_backend_23 k f = (do
      let m ← Many_13.Insts.KeccakBackendsBackendClosure.call_once_2 f
      ok { f with out := m.out }) := by
  simp only [Keccak.with_backend_23, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem triple_portable (k : Keccak) (f : Many_11) :
    Keccak.with_backend_20 k f = (do
      let m ← Many_11.Insts.KeccakBackendsBackendClosure.call_once_2 f
      ok { f with out := m.out }) := by
  simp only [Keccak.with_backend_20, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

namespace Consecutive

theorem prf_sk_many_portable (k : Keccak) (f : Many_14) :
    Keccak.with_backend_26 k f = (do
      let m ← Many_14.Insts.KeccakBackendsBackendClosure.call_once_2 f
      ok { f with out := m.out }) := by
  simp only [Keccak.with_backend_26, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem chains_portable (k : Keccak) (f : Chains_4) :
    Keccak.with_backend_27 k f = (do
      let m ← Chains_4.Insts.KeccakBackendsBackendClosure.call_once_2 f
      ok { f with vals := m.vals }) := by
  simp only [Keccak.with_backend_27, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem t_many_portable (k : Keccak) (f : t_many.TMany1) :
    Keccak.with_backend_28 k f = (do
      let m ← t_many.TMany1.Insts.KeccakBackendsBackendClosure.call_once_2 f
      ok { f with out := m.out }) := by
  simp only [Keccak.with_backend_28, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

end Consecutive

namespace Indexed

theorem prf_sk_many_portable (k : Keccak) (f : Many_5) :
    Keccak.with_backend_8 k f = (do
      let m ← Many_5.Insts.KeccakBackendsBackendClosure.call_once_2 f
      ok { f with out := m.out }) := by
  simp only [Keccak.with_backend_8, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem chains_portable (k : Keccak) (f : Chains_1) :
    Keccak.with_backend_9 k f = (do
      let m ← Chains_1.Insts.KeccakBackendsBackendClosure.call_once_2 f
      ok { f with vals := m.vals }) := by
  simp only [Keccak.with_backend_9, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem t_many_portable (k : Keccak) (f : t_many.TMany) :
    Keccak.with_backend_10 k f = (do
      let m ← t_many.TMany.Insts.KeccakBackendsBackendClosure.call_once_2 f
      ok { f with out := m.out }) := by
  simp only [Keccak.with_backend_10, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

end Indexed

end SlhSignRelease.Path
