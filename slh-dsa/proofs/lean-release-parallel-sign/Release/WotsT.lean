import Release.XmssAddress
import Release.XmssDispatch
import Release.TreeHash
import Release.Address

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205 SlhSignRelease.Sponge
open slh_dsa_gate_b.keccak.backends.soft slh_dsa_gate_b.slh_dsa.hashes.shake
open slh_dsa_gate_b.slh_dsa.hashes.shake.ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
namespace SlhSignRelease
open Direct
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem wots_t_refines (s : Suite) (addr : slh_dsa.address.WotsPk) (m : Array Node 35#usize)
    (seed : Bytes) (hs : seed.length = 16) (hk : s.pk_seed = seedWords seed) :
    ∃ out : Node, t_1 s addr m = ok out ∧ out.val.map Wire.byte =
      T shake_128s seed (Address.wots addr) ((m.val.flatMap Array.val).map Wire.byte) := by
  let a := Array.repeat 16#usize 0#u8
  let it := parts m.to_slice 0
  let ret (v : Node) : direct.closure_1 := (2#usize, s, addr, it, v)
  obtain ⟨out, ho, eo⟩ := direct_body_refines s _ m.to_slice a ret seed (Address.wots addr)
    hs hk (Address.wots_bytes addr)
  rw [Array.val_to_slice] at eo
  have call : direct.closure_1.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425.call_once
      (ret a) keccak_p = ok (ret out) := ho
  have soft : keccak.Keccak.with_p1600.Closure_7.Insts.KeccakBackendsBackendClosure.call_once_2
      (ret a) = ok (ret out) := by
    unfold keccak.Keccak.with_p1600.Closure_7.Insts.KeccakBackendsBackendClosure.call_once_2
    change Std.bind Backend.Insts.KeccakBackendsBackend.get_p1600 _ = _
    erw [Backend.Insts.KeccakBackendsBackend.get_p1600, bind_ok, call, bind_ok]; rfl
  have backend : keccak.Keccak.with_backend_30 s.keccak (ret a) = ok (ret out) := by
    erw [wots_t_portable, soft]
    change Std.bind (ok (ret out)) _ = _
    erw [bind_ok]; rfl
  have perm : keccak.Keccak.with_p1600_7 s.keccak (ret a) = ok (ret out) := by
    unfold keccak.Keccak.with_p1600_7
    erw [backend]
    change Std.bind (ok (ret out)) _ = _
    erw [bind_ok]; rfl
  have use : keccak.Keccak.with_f1600_7 s.keccak (ret a) = ok (ret out) := by
    unfold keccak.Keccak.with_f1600_7
    erw [perm]
    change Std.bind (ok (ret out)) _ = _
    erw [bind_ok]; rfl
  refine ⟨out, ?_, eo⟩
  erw [t_1, Mono.ha_iter, core.slice.Slice.iter, bind_ok, Mono.iter_map, bind_ok,
    direct_1, node_words, bind_ok, default_node, bind_ok, use, bind_ok]; rfl

end SlhSignRelease
