import MlReleaseAvx2.Steps

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open keccak.backends.x86.times4 Lanes.Insts
namespace MlReleaseAvx2.Keccak
set_option maxHeartbeats 35000000
set_option maxRecDepth 20000
set_option pp.maxSteps 1200

private theorem source (_h : Features) (_sse : target_feature_enabled "sse2" = true) :
    PI_SOURCE = ok (Array.make 24#usize [
      1#usize,10#usize,7#usize,11#usize,17#usize,18#usize,3#usize,5#usize,
      16#usize,8#usize,21#usize,24#usize,4#usize,15#usize,23#usize,19#usize,
      13#usize,12#usize,2#usize,20#usize,14#usize,22#usize,9#usize,6#usize]) := by
  round_steps _h _sse

def constants : Array Reg 24#usize :=
  Array.make 24#usize (Spec.Keccak.rc.map fun c => pack fun _ => c) (by rfl)

theorem constants_spec (_h : Features) (_sse : target_feature_enabled "sse2" = true) :
    KeccakBackendsSoftLaneSize.RC = ok (Array.to_slice constants) := by
  round_steps _h _sse

abbrev States := Fin 4 → Spec.Keccak.State

def registers (s : States) : Array Reg 25#usize := Array.make 25#usize [
  pack (fun k => (s k).l0),
  pack (fun k => (s k).l1),
  pack (fun k => (s k).l2),
  pack (fun k => (s k).l3),
  pack (fun k => (s k).l4),
  pack (fun k => (s k).l5),
  pack (fun k => (s k).l6),
  pack (fun k => (s k).l7),
  pack (fun k => (s k).l8),
  pack (fun k => (s k).l9),
  pack (fun k => (s k).l10),
  pack (fun k => (s k).l11),
  pack (fun k => (s k).l12),
  pack (fun k => (s k).l13),
  pack (fun k => (s k).l14),
  pack (fun k => (s k).l15),
  pack (fun k => (s k).l16),
  pack (fun k => (s k).l17),
  pack (fun k => (s k).l18),
  pack (fun k => (s k).l19),
  pack (fun k => (s k).l20),
  pack (fun k => (s k).l21),
  pack (fun k => (s k).l22),
  pack (fun k => (s k).l23),
  pack (fun k => (s k).l24)]

theorem round_refines (h : Features) (sse : target_feature_enabled "sse2" = true)
    (s : States) (rc : Word) :
    keccak.backends.x86.times4.round (registers s) (pack rc) =
      ok (registers fun k => Spec.Keccak.round (s k) (rc k)) := by
  have pi := source h sse
  round_steps h sse pi

end MlReleaseAvx2.Keccak
