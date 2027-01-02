import Release.Funs
open Aeneas Aeneas.Std Result slh_dsa_gate_b
open slh_dsa_gate_b.keccak slh_dsa_gate_b.slh_dsa.hashes.shake

namespace SlhKeygenRelease

theorem avx2_cached : x86_avx2.init_get = ok ((), false) := by
  unfold x86_avx2.init_get x86_avx2.STORAGE Mono.atomic_u8_new
  rw [bind_ok]
  unfold core.sync.atomic.AtomicU8.load ReleaseAdapters.loadPortable
  rw [bind_ok, ite_eq_right (by unfold x86_avx2.UNINIT; decide)]
  rfl

theorem avx512_cached : x86_avx512.init_get = ok ((), false) := by
  unfold x86_avx512.init_get x86_avx512.STORAGE Mono.atomic_u8_new
  rw [bind_ok]
  unfold core.sync.atomic.AtomicU8.load ReleaseAdapters.loadPortable
  rw [bind_ok, ite_eq_right (by unfold x86_avx512.UNINIT; decide)]
  rfl

theorem new_portable : Keccak.new = ok ⟨⟨(), ()⟩⟩ := by
  unfold Keccak.new Keccak.Insts.CoreDefaultDefault.default x86_avx2.init x86_avx512.init
  rw [avx2_cached, avx512_cached, bind_ok]
  change (do let a ← ok (); let b ← ok (); ok (⟨⟨a, b⟩⟩ : Keccak)) = _
  rw [bind_tc_ok, bind_tc_ok]

theorem avx2_get (t : x86_avx2.InitToken) : x86_avx2.InitToken.get t = ok false := by
  unfold x86_avx2.InitToken.get x86_avx2.STORAGE Mono.atomic_u8_new
  rw [bind_ok]
  unfold core.sync.atomic.AtomicU8.load ReleaseAdapters.loadPortable
  rw [bind_ok]
  rfl

theorem avx512_get (t : x86_avx512.InitToken) : x86_avx512.InitToken.get t = ok false := by
  unfold x86_avx512.InitToken.get x86_avx512.STORAGE Mono.atomic_u8_new
  rw [bind_ok]
  unfold core.sync.atomic.AtomicU8.load ReleaseAdapters.loadPortable
  rw [bind_ok]
  rfl

theorem h_many_portable (k : Keccak) (f : Many) :
    Keccak.with_backend k f = (do
      let m ← Many.Insts.KeccakBackendsBackendClosure.call_once_2 f
      ok { f with out := m.out }) := by
  simp only [Keccak.with_backend, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem h_many_top_portable (k : Keccak) (f : Many_1) :
    Keccak.with_backend_1 k f = (do
      let m ← Many_1.Insts.KeccakBackendsBackendClosure.call_once_2 f
      ok { f with out := m.out }) := by
  simp only [Keccak.with_backend_1, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem prf_sk_many_portable (k : Keccak) (f : Many_2) :
    Keccak.with_backend_2 k f = (do
      let m ← Many_2.Insts.KeccakBackendsBackendClosure.call_once_2 f
      ok { f with out := m.out }) := by
  simp only [Keccak.with_backend_2, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem chains_portable (k : Keccak) (f : Chains) :
    Keccak.with_backend_3 k f = (do
      let m ← Chains.Insts.KeccakBackendsBackendClosure.call_once_2 f
      ok { f with vals := m.vals }) := by
  simp only [Keccak.with_backend_3, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem t_many_portable (k : Keccak) (f : t_many.TMany) :
    Keccak.with_backend_4 k f = (do
      let m ← t_many.TMany.Insts.KeccakBackendsBackendClosure.call_once_2 f
      ok { f with out := m.out }) := by
  simp only [Keccak.with_backend_4, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

end SlhKeygenRelease
