import Release.Funs
open Aeneas Aeneas.Std Result slh_dsa_gate_a
open slh_dsa_gate_a.keccak slh_dsa_gate_a.slh_dsa.hashes.shake

namespace SlhRelease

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

theorem f_many_portable (k : Keccak) (f : Many) :
    Keccak.with_backend_1 k f = (do
      let (c, i) := f.fill_one
      let m ←
        Many.Insts.KeccakBackendsBackendClosure.call_once_2
          { f with fill_one := (c, i) }
      ok { f with out := m.out }) := by
  simp only [Keccak.with_backend_1, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem h_many_portable (k : Keccak) (f : Many_1) :
    Keccak.with_backend_2 k f = (do
      let (c, i) := f.fill_one
      let (c1, i1, fs, a) := c
      let m ←
        Many_1.Insts.KeccakBackendsBackendClosure.call_once_2
          { f with fill_one := ((c1, i1, fs, a), i) }
      ok { f with out := m.out }) := by
  simp only [Keccak.with_backend_2, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem absorb_portable (k : Keccak) (f : Keccak.with_p1600.Closure) :
    Keccak.with_backend_3 k f = (do
      let (a, sc, s) := f
      let (c, c1) ←
        Keccak.with_p1600.Closure.Insts.KeccakBackendsBackendClosure.call_once_2
          f
      let (a1, _, _) := c
      let (_, sc1, _) := c1
      ok ((a1, sc, s), (a, sc1, s))) := by
  simp only [Keccak.with_backend_3, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem chains_portable (k : Keccak) (f : Chains) :
    Keccak.with_backend_4 k f = (do
      let c ←
        Chains.Insts.KeccakBackendsBackendClosure.call_once_2
          f
      ok { f with vals := c.vals }) := by
  simp only [Keccak.with_backend_4, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem squeeze_portable (k : Keccak) (f : Keccak.with_p1600.Closure_1) :
    Keccak.with_backend_5 k f = (do
      let (a, sc, s) := f
      let (c, c1, c2) ←
        Keccak.with_p1600.Closure_1.Insts.KeccakBackendsBackendClosure.call_once_2
          f
      let (a1, _, _) := c
      let (_, sc1, _) := c1
      let (_, _, s1) := c2
      ok ((a1, sc, s), (a, sc1, s), (a, sc, s1))) := by
  simp only [Keccak.with_backend_5, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem fors_t_portable (k : Keccak) (f : Keccak.with_p1600.Closure_2) :
    Keccak.with_backend_6 k f = (do
      let (i, s, fr, m, _) := f
      let c ←
        Keccak.with_p1600.Closure_2.Insts.KeccakBackendsBackendClosure.call_once_2
          f
      let (_, _, _, _, a) := c
      ok (i, s, fr, m, a)) := by
  simp only [Keccak.with_backend_6, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem h_portable (k : Keccak) (f : Keccak.with_p1600.Closure_3) :
    Keccak.with_backend_7 k f = (do
      let (s, ht, i, a, a1, _) := f
      let c ←
        Keccak.with_p1600.Closure_3.Insts.KeccakBackendsBackendClosure.call_once_2
          f
      let (_, _, _, _, _, a2) := c
      ok (s, ht, i, a, a1, a2)) := by
  simp only [Keccak.with_backend_7, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

theorem wots_t_portable (k : Keccak) (f : Keccak.with_p1600.Closure_4) :
    Keccak.with_backend_8 k f = (do
      let (i, s, wp, m, _) := f
      let c ←
        Keccak.with_p1600.Closure_4.Insts.KeccakBackendsBackendClosure.call_once_2
          f
      let (_, _, _, _, a) := c
      ok (i, s, wp, m, a)) := by
  simp only [Keccak.with_backend_8, avx512_get, avx2_get, bind_ok, Bool.false_eq_true, ↓reduceIte]

end SlhRelease
