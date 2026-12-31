/-
Execution of the eight-layer forward NTT without final reduction.
The trampoline and body are decoded separately from the reduced instantiation:
register allocation, RIP-relative operands, the loop back edge and the stores differ.
-/
import MldsaAvx512X86.Ntt
import MldsaAvx512X86.DecodesUnred

namespace MldsaAvx512X86
open Janus.Amd64
open Janus.Arm64 (elem ofElems)
open Janus.Arm64.Memory

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1024

private theorem unreduced_eq_layers (f : Nat → BitVec 32) (i : Nat) :
    scalarFwdNtt256Unreduced f i = fwdL7 f i := rfl

/-! ## Expected constant-time observation trace -/

def unredPrologueTrace : List StepObs :=
  [ { rip := baseUnred,          mem := [] },
    { rip := baseUnredPtr,       mem := [] },
    { rip := baseUnredPtr + 7,   mem := [.read (roBase + 784) 8] },
    { rip := baseUnredPtr + 17,  mem := [.read (roBase + 880) 8] },
    { rip := baseUnredPtr + 27,  mem := [.read (roBase + 4) 4] },
    { rip := baseUnredPtr + 37,  mem := [.read (roBase + 60) 4] },
    { rip := baseUnredPtr + 47,  mem := [.read (roBase + 792) 8] },
    { rip := baseUnredPtr + 57,  mem := [.read (roBase + 36) 4] },
    { rip := baseUnredPtr + 67,  mem := [.read (roBase + 864) 8] },
    { rip := baseUnredPtr + 77,  mem := [.read (roBase + 24) 4] },
    { rip := baseUnredPtr + 87,  mem := [] } ]

def unredPass1IterTrace (Pin Pout k : Nat) : List StepObs :=
  [ { rip := baseUnredPtr + 96,  mem := [.read (Pin + 64 * k) 64] },
    { rip := baseUnredPtr + 104, mem := [.read (Pin + 64 * k + 256) 64] },
    { rip := baseUnredPtr + 112, mem := [.read (Pin + 64 * k + 512) 64] },
    { rip := baseUnredPtr + 120, mem := [.read (Pin + 64 * k + 768) 64] },
    { rip := baseUnredPtr + 128, mem := [] }, { rip := baseUnredPtr + 134, mem := [] },
    { rip := baseUnredPtr + 141, mem := [] }, { rip := baseUnredPtr + 147, mem := [] },
    { rip := baseUnredPtr + 154, mem := [] }, { rip := baseUnredPtr + 161, mem := [] },
    { rip := baseUnredPtr + 167, mem := [] }, { rip := baseUnredPtr + 173, mem := [] },
    { rip := baseUnredPtr + 179, mem := [] }, { rip := baseUnredPtr + 185, mem := [] },
    { rip := baseUnredPtr + 191, mem := [] }, { rip := baseUnredPtr + 197, mem := [] },
    { rip := baseUnredPtr + 204, mem := [] }, { rip := baseUnredPtr + 210, mem := [] },
    { rip := baseUnredPtr + 217, mem := [] }, { rip := baseUnredPtr + 224, mem := [] },
    { rip := baseUnredPtr + 230, mem := [] }, { rip := baseUnredPtr + 236, mem := [] },
    { rip := baseUnredPtr + 242, mem := [] }, { rip := baseUnredPtr + 248, mem := [] },
    { rip := baseUnredPtr + 254, mem := [] }, { rip := baseUnredPtr + 260, mem := [] },
    { rip := baseUnredPtr + 267, mem := [] }, { rip := baseUnredPtr + 273, mem := [] },
    { rip := baseUnredPtr + 280, mem := [] }, { rip := baseUnredPtr + 287, mem := [] },
    { rip := baseUnredPtr + 293, mem := [] }, { rip := baseUnredPtr + 299, mem := [] },
    { rip := baseUnredPtr + 305, mem := [] }, { rip := baseUnredPtr + 311, mem := [] },
    { rip := baseUnredPtr + 317, mem := [] }, { rip := baseUnredPtr + 323, mem := [] },
    { rip := baseUnredPtr + 330, mem := [] }, { rip := baseUnredPtr + 336, mem := [] },
    { rip := baseUnredPtr + 343, mem := [] }, { rip := baseUnredPtr + 350, mem := [] },
    { rip := baseUnredPtr + 356, mem := [] }, { rip := baseUnredPtr + 362, mem := [] },
    { rip := baseUnredPtr + 368, mem := [] }, { rip := baseUnredPtr + 374, mem := [] },
    { rip := baseUnredPtr + 380, mem := [.write (Pout + 64 * k) 64] },
    { rip := baseUnredPtr + 388, mem := [.write (Pout + 64 * k + 256) 64] },
    { rip := baseUnredPtr + 396, mem := [.write (Pout + 64 * k + 512) 64] },
    { rip := baseUnredPtr + 404, mem := [.write (Pout + 64 * k + 768) 64] },
    { rip := baseUnredPtr + 412, mem := [] },
    { rip := baseUnredPtr + 416, mem := [] } ]

def unredPass2PrologueTrace : List StepObs :=
  [ { rip := baseUnredPtr + 422, mem := [] },
    { rip := baseUnredPtr + 424, mem := [.read (roBase + 512) 64] },
    { rip := baseUnredPtr + 434, mem := [.read (roBase + 576) 64] },
    { rip := baseUnredPtr + 444, mem := [] },
    { rip := baseUnredPtr + 446, mem := [] } ]

def unredPass2L2L3aTrace (Pout k : Nat) : List StepObs :=
  [ { rip := baseUnredPtr + 448, mem := [.read (Pout + 256 * k) 64] },
    { rip := baseUnredPtr + 455, mem := [.read (Pout + 256 * k + 64) 64] },
    { rip := baseUnredPtr + 463, mem := [.read (Pout + 256 * k + 128) 64] },
    { rip := baseUnredPtr + 471, mem := [.read (roBase + 1008 + 4 * k) 4] },
    { rip := baseUnredPtr + 481, mem := [.read (Pout + 256 * k + 192) 64] },
    { rip := baseUnredPtr + 489, mem := [.read (roBase + 2032 + 4 * k) 4] },
    { rip := baseUnredPtr + 499, mem := [] }, { rip := baseUnredPtr + 505, mem := [] },
    { rip := baseUnredPtr + 512, mem := [] }, { rip := baseUnredPtr + 518, mem := [] },
    { rip := baseUnredPtr + 525, mem := [] }, { rip := baseUnredPtr + 532, mem := [] },
    { rip := baseUnredPtr + 538, mem := [] }, { rip := baseUnredPtr + 544, mem := [] },
    { rip := baseUnredPtr + 550, mem := [] }, { rip := baseUnredPtr + 556, mem := [] },
    { rip := baseUnredPtr + 562, mem := [] }, { rip := baseUnredPtr + 568, mem := [] },
    { rip := baseUnredPtr + 575, mem := [] }, { rip := baseUnredPtr + 581, mem := [] },
    { rip := baseUnredPtr + 588, mem := [] }, { rip := baseUnredPtr + 595, mem := [] },
    { rip := baseUnredPtr + 601, mem := [] }, { rip := baseUnredPtr + 607, mem := [] },
    { rip := baseUnredPtr + 613, mem := [] },
    { rip := baseUnredPtr + 619, mem := [.read (roBase + 2048 + 8 * k) 4] },
    { rip := baseUnredPtr + 630, mem := [] }, { rip := baseUnredPtr + 636, mem := [] },
    { rip := baseUnredPtr + 642, mem := [] }, { rip := baseUnredPtr + 649, mem := [] },
    { rip := baseUnredPtr + 655, mem := [] }, { rip := baseUnredPtr + 662, mem := [] },
    { rip := baseUnredPtr + 669, mem := [.read (roBase + 1024 + 8 * k) 4] },
    { rip := baseUnredPtr + 680, mem := [] }, { rip := baseUnredPtr + 686, mem := [] },
    { rip := baseUnredPtr + 692, mem := [] }, { rip := baseUnredPtr + 698, mem := [] } ]

def unredPass2Short0ATrace (k : Nat) : List StepObs :=
  [ { rip := baseUnredPtr + 704,  mem := [.read (roBase + 3552 + 128 * k) 64] },
    { rip := baseUnredPtr + 714,  mem := [.read (roBase + 4576 + 128 * k) 64] },
    { rip := baseUnredPtr + 724,  mem := [.read (roBase + 5600 + 128 * k) 64] },
    { rip := baseUnredPtr + 734,  mem := [.read (roBase + 6624 + 128 * k) 64] },
    { rip := baseUnredPtr + 744,  mem := [] }, { rip := baseUnredPtr + 751,  mem := [] },
    { rip := baseUnredPtr + 758,  mem := [] }, { rip := baseUnredPtr + 764,  mem := [] },
    { rip := baseUnredPtr + 771,  mem := [] }, { rip := baseUnredPtr + 777,  mem := [] },
    { rip := baseUnredPtr + 784,  mem := [.read (roBase + 3040 + 128 * k) 64] },
    { rip := baseUnredPtr + 794,  mem := [] }, { rip := baseUnredPtr + 801,  mem := [] },
    { rip := baseUnredPtr + 807,  mem := [] }, { rip := baseUnredPtr + 813,  mem := [] },
    { rip := baseUnredPtr + 819,  mem := [] }, { rip := baseUnredPtr + 825,  mem := [] },
    { rip := baseUnredPtr + 832,  mem := [] }, { rip := baseUnredPtr + 839,  mem := [] },
    { rip := baseUnredPtr + 845,  mem := [] }, { rip := baseUnredPtr + 852,  mem := [] },
    { rip := baseUnredPtr + 858,  mem := [] }, { rip := baseUnredPtr + 865,  mem := [] },
    { rip := baseUnredPtr + 872,  mem := [.read (roBase + 4064 + 128 * k) 64] },
    { rip := baseUnredPtr + 882,  mem := [] }, { rip := baseUnredPtr + 888,  mem := [] },
    { rip := baseUnredPtr + 894,  mem := [] }, { rip := baseUnredPtr + 900,  mem := [] } ]

def unredPass2Short0BTrace (k : Nat) : List StepObs :=
  [ { rip := baseUnredPtr + 906,  mem := [] }, { rip := baseUnredPtr + 912,  mem := [] },
    { rip := baseUnredPtr + 918,  mem := [] }, { rip := baseUnredPtr + 924,  mem := [] },
    { rip := baseUnredPtr + 931,  mem := [] }, { rip := baseUnredPtr + 937, mem := [] },
    { rip := baseUnredPtr + 944, mem := [] },
    { rip := baseUnredPtr + 951, mem := [.read (roBase + 5088 + 128 * k) 64] },
    { rip := baseUnredPtr + 961, mem := [] }, { rip := baseUnredPtr + 967, mem := [] },
    { rip := baseUnredPtr + 973, mem := [] }, { rip := baseUnredPtr + 979, mem := [] },
    { rip := baseUnredPtr + 985, mem := [] }, { rip := baseUnredPtr + 992, mem := [] },
    { rip := baseUnredPtr + 998, mem := [] }, { rip := baseUnredPtr + 1005, mem := [] },
    { rip := baseUnredPtr + 1012, mem := [] }, { rip := baseUnredPtr + 1018, mem := [] },
    { rip := baseUnredPtr + 1025, mem := [] },
    { rip := baseUnredPtr + 1032, mem := [.read (roBase + 6112 + 128 * k) 64] },
    { rip := baseUnredPtr + 1042, mem := [] }, { rip := baseUnredPtr + 1048, mem := [] },
    { rip := baseUnredPtr + 1054, mem := [] }, { rip := baseUnredPtr + 1061, mem := [] },
    { rip := baseUnredPtr + 1067, mem := [] }, { rip := baseUnredPtr + 1073, mem := [] },
    { rip := baseUnredPtr + 1079, mem := [] }, { rip := baseUnredPtr + 1085, mem := [] } ]

def unredPass2Short0Trace (k : Nat) : List StepObs :=
  unredPass2Short0ATrace k ++ unredPass2Short0BTrace k

def unredPass2L3bTrace (k : Nat) : List StepObs :=
  [ { rip := baseUnredPtr + 1091, mem := [.read (roBase + 2052 + 8 * k) 4] },
    { rip := baseUnredPtr + 1102, mem := [] }, { rip := baseUnredPtr + 1108, mem := [] },
    { rip := baseUnredPtr + 1115, mem := [] }, { rip := baseUnredPtr + 1121, mem := [] },
    { rip := baseUnredPtr + 1128, mem := [.read (roBase + 1028 + 8 * k) 4] },
    { rip := baseUnredPtr + 1139, mem := [] }, { rip := baseUnredPtr + 1146, mem := [] },
    { rip := baseUnredPtr + 1152, mem := [] }, { rip := baseUnredPtr + 1158, mem := [] },
    { rip := baseUnredPtr + 1164, mem := [] } ]

def unredPass2Short1ATrace (k : Nat) : List StepObs :=
  [ { rip := baseUnredPtr + 1170, mem := [.read (roBase + 3616 + 128 * k) 64] },
    { rip := baseUnredPtr + 1180, mem := [.read (roBase + 4640 + 128 * k) 64] },
    { rip := baseUnredPtr + 1190, mem := [.read (roBase + 5664 + 128 * k) 64] },
    { rip := baseUnredPtr + 1200, mem := [.read (roBase + 6688 + 128 * k) 64] },
    { rip := baseUnredPtr + 1210, mem := [] }, { rip := baseUnredPtr + 1217, mem := [] },
    { rip := baseUnredPtr + 1224, mem := [] }, { rip := baseUnredPtr + 1230, mem := [] },
    { rip := baseUnredPtr + 1237, mem := [] }, { rip := baseUnredPtr + 1243, mem := [] },
    { rip := baseUnredPtr + 1250, mem := [] },
    { rip := baseUnredPtr + 1257, mem := [.read (roBase + 3104 + 128 * k) 64] },
    { rip := baseUnredPtr + 1267, mem := [] }, { rip := baseUnredPtr + 1273, mem := [] },
    { rip := baseUnredPtr + 1279, mem := [] }, { rip := baseUnredPtr + 1285, mem := [] },
    { rip := baseUnredPtr + 1291, mem := [] }, { rip := baseUnredPtr + 1298, mem := [] },
    { rip := baseUnredPtr + 1305, mem := [] }, { rip := baseUnredPtr + 1311, mem := [] },
    { rip := baseUnredPtr + 1318, mem := [] }, { rip := baseUnredPtr + 1324, mem := [] },
    { rip := baseUnredPtr + 1331, mem := [] },
    { rip := baseUnredPtr + 1338, mem := [.read (roBase + 4128 + 128 * k) 64] },
    { rip := baseUnredPtr + 1348, mem := [] }, { rip := baseUnredPtr + 1354, mem := [] },
    { rip := baseUnredPtr + 1360, mem := [] }, { rip := baseUnredPtr + 1366, mem := [] } ]

def unredPass2L3bShort1ATrace (k : Nat) : List StepObs :=
  unredPass2L3bTrace k ++ unredPass2Short1ATrace k

def unredPass2L3bShort1BTrace (k : Nat) : List StepObs :=
  [ { rip := baseUnredPtr + 1372, mem := [] }, { rip := baseUnredPtr + 1378, mem := [] },
    { rip := baseUnredPtr + 1384, mem := [] }, { rip := baseUnredPtr + 1390, mem := [] },
    { rip := baseUnredPtr + 1397, mem := [] }, { rip := baseUnredPtr + 1403, mem := [] },
    { rip := baseUnredPtr + 1410, mem := [] },
    { rip := baseUnredPtr + 1417, mem := [.read (roBase + 5152 + 128 * k) 64] },
    { rip := baseUnredPtr + 1427, mem := [] }, { rip := baseUnredPtr + 1433, mem := [] },
    { rip := baseUnredPtr + 1439, mem := [] }, { rip := baseUnredPtr + 1445, mem := [] },
    { rip := baseUnredPtr + 1451, mem := [] }, { rip := baseUnredPtr + 1458, mem := [] },
    { rip := baseUnredPtr + 1464, mem := [] }, { rip := baseUnredPtr + 1471, mem := [] },
    { rip := baseUnredPtr + 1478, mem := [] }, { rip := baseUnredPtr + 1484, mem := [] },
    { rip := baseUnredPtr + 1491, mem := [.read (roBase + 6176 + 128 * k) 64] },
    { rip := baseUnredPtr + 1501, mem := [] }, { rip := baseUnredPtr + 1508, mem := [] },
    { rip := baseUnredPtr + 1514, mem := [] }, { rip := baseUnredPtr + 1520, mem := [] },
    { rip := baseUnredPtr + 1527, mem := [] }, { rip := baseUnredPtr + 1533, mem := [] },
    { rip := baseUnredPtr + 1539, mem := [] }, { rip := baseUnredPtr + 1545, mem := [] },
    { rip := baseUnredPtr + 1551, mem := [] } ]

def unredPass2L3bShort1Trace (k : Nat) : List StepObs :=
  unredPass2L3bShort1ATrace k ++ unredPass2L3bShort1BTrace k

def unredPass2StoresBranchTrace (Pout k : Nat) : List StepObs :=
  [ { rip := baseUnredPtr + 1557, mem := [.write (Pout + 256 * k) 64] },
    { rip := baseUnredPtr + 1564, mem := [.write (Pout + 256 * k + 64) 64] },
    { rip := baseUnredPtr + 1572, mem := [.write (Pout + 256 * k + 128) 64] },
    { rip := baseUnredPtr + 1580, mem := [.write (Pout + 256 * k + 192) 64] },
    { rip := baseUnredPtr + 1588, mem := [] },
    { rip := baseUnredPtr + 1592, mem := [] },
    { rip := baseUnredPtr + 1596, mem := [] },
    { rip := baseUnredPtr + 1600, mem := [] } ]

def unredPass2IterTrace (Pout k : Nat) : List StepObs :=
  unredPass2L2L3aTrace Pout k ++ unredPass2Short0Trace k ++
    unredPass2L3bShort1Trace k ++ unredPass2StoresBranchTrace Pout k

def unredEpilogueTrace (SP : Nat) : List StepObs :=
  [ { rip := baseUnredPtr + 1606, mem := [] },
    { rip := baseUnredPtr + 1609, mem := [.read SP 8] } ]

/-- Full 890-step constant-time observation trace of `mldsa_ntt_unreduced_avx512`,
    depending only on `Pin`, `Pout`, and `SP` (independent of all 256 input coefficients). -/
def unreducedNttExpectedTrace (Pin Pout SP : Nat) : List StepObs :=
  unredPrologueTrace ++
  unredPass1IterTrace Pin Pout 0 ++ unredPass1IterTrace Pin Pout 1 ++
  unredPass1IterTrace Pin Pout 2 ++ unredPass1IterTrace Pin Pout 3 ++
  unredPass2PrologueTrace ++
  unredPass2IterTrace Pout 0 ++ unredPass2IterTrace Pout 1 ++
  unredPass2IterTrace Pout 2 ++ unredPass2IterTrace Pout 3 ++
  unredEpilogueTrace SP

/-! ## Trampoline JMP from `mldsa_ntt_unreduced_avx512` to `ntt_raw_ptr::<false>` -/

private theorem unred_trampoline
    (s0 : State)
    (hrip : s0.rip = BitVec.ofNat 64 baseUnred) :
    ∃ s1, ExecTo 1 s0 s1 [{ rip := baseUnred, mem := [] }] ∧
      s1.rip = BitVec.ofNat 64 baseUnredPtr ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      s1.kreg = s0.kreg ∧ (∀ m, s1.zmm m = s0.zmm m) := by
  obtain ⟨s1, ht, hrip1, hm1, hr1, hk1, hz1⟩ :=
    exec_jmp_rel (target := baseUnredPtr) (by decide) (by decide) (by decide)
      (show s0.rip = BitVec.ofNat 64 (baseUnred + 0) from by simpa using hrip)
      (fetch_windowUnred 0) decodeUnred_0 (by decide)
  exact ⟨s1, ht, hrip1, hm1, hr1, hk1, hz1⟩

/-! ## Pass-1 prologue: mov rax,-256 + 8 twiddle broadcasts + nop (10 steps) -/

set_option maxHeartbeats 400000 in
private theorem unred_pass1_prologue
    (s0 : State)
    (hrip : s0.rip = BitVec.ofNat 64 baseUnredPtr)
    (hro : RodataLoaded s0.mem) :
    ∃ s1, ExecTo 10 s0 s1
      [ { rip := baseUnredPtr,        mem := [] },
        { rip := baseUnredPtr + 7,    mem := [.read (roBase + 784) 8] },
        { rip := baseUnredPtr + 17,   mem := [.read (roBase + 880) 8] },
        { rip := baseUnredPtr + 27,   mem := [.read (roBase + 4) 4] },
        { rip := baseUnredPtr + 37,   mem := [.read (roBase + 60) 4] },
        { rip := baseUnredPtr + 47,   mem := [.read (roBase + 792) 8] },
        { rip := baseUnredPtr + 57,   mem := [.read (roBase + 36) 4] },
        { rip := baseUnredPtr + 67,   mem := [.read (roBase + 864) 8] },
        { rip := baseUnredPtr + 77,   mem := [.read (roBase + 24) 4] },
        { rip := baseUnredPtr + 87,   mem := [] } ] ∧
      s1.rip = BitVec.ofNat 64 (baseUnredPtr + 96) ∧ s1.mem = s0.mem ∧
      s1.regs 0 = BitVec.ofNat 64 (2 ^ 64 - 256 + 64 * 0) ∧ (∀ r, r ≠ 0 → s1.regs r = s0.regs r) ∧ s1.kreg = s0.kreg ∧
      ZmmHi32Mask s1 0 ∧
      Zmm32 s1 1 (fun _ => negQ32) ∧
      ZmmEven32 s1 2 (fun _ => mlDsaZetaBar 1) ∧
      Zmm32 s1 3 (fun _ => mlDsaZetaStd 1) ∧
      ZmmEven32 s1 4 (fun _ => mlDsaZetaBar 2) ∧
      Zmm32 s1 5 (fun _ => mlDsaZetaStd 2) ∧
      ZmmEven32 s1 6 (fun _ => mlDsaZetaBar 3) ∧
      Zmm32 s1 7 (fun _ => mlDsaZetaStd 3) := by
  obtain ⟨t0, ht0, hrip0, hm0, hk0, hr0_0, hr0_ne, hz0⟩ :=
    exec_mov64_imm (by decide) (by decide) hrip (fetch_windowUnredPtr 0) decodeUnredPtr_0
  obtain ⟨t1, ht1, hrip1, hm1, hr1, hk1, hz1_2, hz1_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) hrip0 (fetch_windowUnredPtr 7) decodeUnredPtr_1
      (eaNat_rip _ (baseUnredPtr + 17) 18446744073709532271 (roBase + 784) (by decide))
      (by decide) (by rw [hm0]; exact hro.accessible (by decide))
  obtain ⟨t2, ht2, hrip2, hm2, hr2, hk2, hz2_0, hz2_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip1) (fetch_windowUnredPtr 17) decodeUnredPtr_2
      (eaNat_rip _ (baseUnredPtr + 27) 18446744073709532357 (roBase + 880) (by decide))
      (by decide) (by rw [hm1, hm0]; exact hro.accessible (by decide))
  obtain ⟨t3, ht3, hrip3, hm3, hr3, hk3, hz3_3, hz3_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip2) (fetch_windowUnredPtr 27) decodeUnredPtr_3
      (eaNat_rip _ (baseUnredPtr + 37) 18446744073709531471 (roBase + 4) (by decide))
      (by decide) (by rw [hm2, hm1, hm0]; exact hro.accessible (by decide))
  obtain ⟨t4, ht4, hrip4, hm4, hr4, hk4, hz4_1, hz4_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip3) (fetch_windowUnredPtr 37) decodeUnredPtr_4
      (eaNat_rip _ (baseUnredPtr + 47) 18446744073709531517 (roBase + 60) (by decide))
      (by decide) (by rw [hm3, hm2, hm1, hm0]; exact hro.accessible (by decide))
  obtain ⟨t5, ht5, hrip5, hm5, hr5, hk5, hz5_4, hz5_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip4) (fetch_windowUnredPtr 47) decodeUnredPtr_5
      (eaNat_rip _ (baseUnredPtr + 57) 18446744073709532239 (roBase + 792) (by decide))
      (by decide) (by rw [hm4, hm3, hm2, hm1, hm0]; exact hro.accessible (by decide))
  obtain ⟨t6, ht6, hrip6, hm6, hr6, hk6, hz6_5, hz6_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip5) (fetch_windowUnredPtr 57) decodeUnredPtr_6
      (eaNat_rip _ (baseUnredPtr + 67) 18446744073709531473 (roBase + 36) (by decide))
      (by decide) (by rw [hm5, hm4, hm3, hm2, hm1, hm0]; exact hro.accessible (by decide))
  obtain ⟨t7, ht7, hrip7, hm7, hr7, hk7, hz7_6, hz7_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip6) (fetch_windowUnredPtr 67) decodeUnredPtr_7
      (eaNat_rip _ (baseUnredPtr + 77) 18446744073709532291 (roBase + 864) (by decide))
      (by decide) (by rw [hm6, hm5, hm4, hm3, hm2, hm1, hm0]; exact hro.accessible (by decide))
  obtain ⟨t8, ht8, hrip8, hm8, hr8, hk8, hz8_7, hz8_ne⟩ :=
    exec_evex_bcast_mem (by decide) (by decide) (rip_norm hrip7) (fetch_windowUnredPtr 77) decodeUnredPtr_8
      (eaNat_rip _ (baseUnredPtr + 87) 18446744073709531441 (roBase + 24) (by decide))
      (by decide) (by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0]; exact hro.accessible (by decide))
  obtain ⟨t9, ht9, hrip9, hm9, hr9, hk9, hz9⟩ :=
    exec_nop (by decide) (by decide) (rip_norm hrip8) (fetch_windowUnredPtr 87) decodeUnredPtr_9
  refine ⟨t9, ?_, rip_norm hrip9, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ht0.trans ht1 |>.trans ht2 |>.trans ht3 |>.trans ht4 |>.trans ht5
      |>.trans ht6 |>.trans ht7 |>.trans ht8 |>.trans ht9
  · rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0]
  · rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hr0_0
  · intro r hr; rw [hr9, hr8, hr7, hr6, hr5, hr4, hr3, hr2, hr1]; exact hr0_ne r hr
  · rw [hk9, hk8, hk7, hk6, hk5, hk4, hk3, hk2, hk1, hk0]
  · have hz9_0 : t9.zmm 0 = ExecEVEX.repl 64 512 (s0.mem.readLE (roBase + 880) 8) % 2 ^ 512 := by
      rw [hz9 0, hz8_ne 0 (by decide), hz7_ne 0 (by decide), hz6_ne 0 (by decide),
          hz5_ne 0 (by decide), hz4_ne 0 (by decide), hz3_ne 0 (by decide), hz2_0, hm1, hm0]
    have hlt : s0.mem.readLE (roBase + 880) 8 < 2 ^ 64 := by rw [← pow256_8']; exact readLE_lt _ _ _
    rw [ZmmHi32Mask, hz9_0, ← Nat.mod_eq_of_lt hlt]
    exact zmmHi32Mask_of_rodata hro
  · intro j hj
    rw [hz9 1, hz8_ne 1 (by decide), hz7_ne 1 (by decide), hz6_ne 1 (by decide),
        hz5_ne 1 (by decide), hz4_1, hm3, hm2, hm1, hm0]
    exact rodata_bcast32_zmm32 hro (by decide) ro_negQ32 j hj
  · intro j hj
    rw [hz9 2, hz8_ne 2 (by decide), hz7_ne 2 (by decide), hz6_ne 2 (by decide),
        hz5_ne 2 (by decide), hz4_ne 2 (by decide), hz3_ne 2 (by decide),
        hz2_ne 2 (by decide), hz1_2, hm0]
    exact rodata_bcast64_zmmEven32 hro (by decide) ro_zb1 j hj
  · intro j hj
    rw [hz9 3, hz8_ne 3 (by decide), hz7_ne 3 (by decide), hz6_ne 3 (by decide),
        hz5_ne 3 (by decide), hz4_ne 3 (by decide), hz3_3, hm2, hm1, hm0]
    exact rodata_bcast32_zmm32 hro (by decide) ro_z1 j hj
  · intro j hj
    rw [hz9 4, hz8_ne 4 (by decide), hz7_ne 4 (by decide), hz6_ne 4 (by decide),
        hz5_4, hm4, hm3, hm2, hm1, hm0]
    exact rodata_bcast64_zmmEven32 hro (by decide) ro_zb2 j hj
  · intro j hj
    rw [hz9 5, hz8_ne 5 (by decide), hz7_ne 5 (by decide), hz6_5, hm5, hm4, hm3, hm2, hm1, hm0]
    exact rodata_bcast32_zmm32 hro (by decide) ro_z2 j hj
  · intro j hj
    rw [hz9 6, hz8_ne 6 (by decide), hz7_6, hm6, hm5, hm4, hm3, hm2, hm1, hm0]
    exact rodata_bcast64_zmmEven32 hro (by decide) ro_zb3 j hj
  · intro j hj
    rw [hz9 7, hz8_7, hm7, hm6, hm5, hm4, hm3, hm2, hm1, hm0]
    exact rodata_bcast32_zmm32 hro (by decide) ro_z3 j hj

/-! ## Pass-1 loop iteration (layers 0 and 1, 50 steps per iteration, k = 0..3) -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
private theorem unred_pass1_iter
    (s0 : State) (Pin Pout k : Nat) (f : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseUnredPtr + 96))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 (2 ^ 64 - 256 + 64 * k))
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hPin_hi : Pin + 1024 ≤ 2 ^ 47)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hPin_r : s0.mem.accessible Pin 1024 false = true)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hdisj : Pin = Pout ∨ Pin + 1024 ≤ Pout ∨ Pout + 1024 ≤ Pin)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz2 : ZmmEven32 s0 2 (fun _ => mlDsaZetaBar 1))
    (hz3 : Zmm32 s0 3 (fun _ => mlDsaZetaStd 1))
    (hz4 : ZmmEven32 s0 4 (fun _ => mlDsaZetaBar 2))
    (hz5 : Zmm32 s0 5 (fun _ => mlDsaZetaStd 2))
    (hz6 : ZmmEven32 s0 6 (fun _ => mlDsaZetaBar 3))
    (hz7 : Zmm32 s0 7 (fun _ => mlDsaZetaStd 3))
    (hIn : ∀ c < 16, k ≤ c % 4 → MemChunk32 s0.mem Pin c (fun j => f (16 * c + j)))
    (hOut : ∀ c < 16, c % 4 < k → MemChunk32 s0.mem Pout c (fun j => fwdL1 f (16 * c + j))) :
    ∃ s1, ExecTo 50 s0 s1 (unredPass1IterTrace Pin Pout k) ∧
      s1.rip = BitVec.ofNat 64 (if k + 1 < 4 then baseUnredPtr + 96 else baseUnredPtr + 422) ∧
      OutOnlyMod s0.mem s1.mem Pout ∧
      s1.regs 0 = BitVec.ofNat 64 (2 ^ 64 - 256 + 64 * (k + 1)) ∧
      (∀ r, r ≠ 0 → s1.regs r = s0.regs r) ∧
      (∀ m < 8, s1.zmm m = s0.zmm m) ∧
      (∀ c < 16, k + 1 ≤ c % 4 → MemChunk32 s1.mem Pin c (fun j => f (16 * c + j))) ∧
      (∀ c < 16, c % 4 < k + 1 → MemChunk32 s1.mem Pout c (fun j => fwdL1 f (16 * c + j))) := by
  -- 10-13: load zmm8..zmm11 from [Pin + 64*k + {0, 256, 512, 768}]
  obtain ⟨t10, ht10, hrip10, hm10, hr10, hk10, hz10_8, hz10_ne⟩ :=
    exec_evex_load64 (addrVal := Pin + 64 * k) (by decide) (by decide) hrip (fetch_windowUnredPtr 96) decodeUnredPtr_10
      (eaNat_base_idx_neg256 s0 _ 7 0 Pin k 256 hrdi hr0 hk (by decide) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (accessible_sub _ hPin_r (by omega) (by omega))
  have hZ8_0 : Zmm32 t10 8 (fun j => f (16 * k + j)) := by
    rw [Zmm32, hz10_8]; exact zmm32_of_load64 (hIn k (by omega) (by omega))
  obtain ⟨t11, ht11, hrip11, hm11, hr11, hk11, hz11_9, hz11_ne⟩ :=
    exec_evex_load64 (addrVal := Pin + 64 * k + 256) (by decide) (by decide) (rip_norm hrip10) (fetch_windowUnredPtr 104) decodeUnredPtr_11
      (eaNat_base_idx_neg256 t10 _ 7 0 Pin k 512 (by rw [hr10, hrdi]) (by rw [hr10, hr0]) hk (by decide) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm10]; exact accessible_sub _ hPin_r (by omega) (by omega))
  have hZ9_0 : Zmm32 t11 9 (fun j => f (16 * (k + 4) + j)) := by
    rw [Zmm32, hz11_9, hm10]
    have h := zmm32_of_load64 (hIn (k + 4) (by omega) (by omega))
    simpa only [show 64 * (k + 4) = 64 * k + 256 by omega, ← Nat.add_assoc] using h
  obtain ⟨t12, ht12, hrip12, hm12, hr12, hk12, hz12_10, hz12_ne⟩ :=
    exec_evex_load64 (addrVal := Pin + 64 * k + 512) (by decide) (by decide) (rip_norm hrip11) (fetch_windowUnredPtr 112) decodeUnredPtr_12
      (eaNat_base_idx_neg256 t11 _ 7 0 Pin k 768 (by rw [hr11, hr10, hrdi]) (by rw [hr11, hr10, hr0]) hk (by decide) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm11, hm10]; exact accessible_sub _ hPin_r (by omega) (by omega))
  have hZ10_0 : Zmm32 t12 10 (fun j => f (16 * (k + 8) + j)) := by
    rw [Zmm32, hz12_10, hm11, hm10]
    have h := zmm32_of_load64 (hIn (k + 8) (by omega) (by omega))
    simpa only [show 64 * (k + 8) = 64 * k + 512 by omega, ← Nat.add_assoc] using h
  obtain ⟨t13, ht13, hrip13, hm13, hr13, hk13, hz13_11, hz13_ne⟩ :=
    exec_evex_load64 (addrVal := Pin + 64 * k + 768) (by decide) (by decide) (rip_norm hrip12) (fetch_windowUnredPtr 120) decodeUnredPtr_13
      (eaNat_base_idx_neg256 t12 _ 7 0 Pin k 1024 (by rw [hr12, hr11, hr10, hrdi]) (by rw [hr12, hr11, hr10, hr0]) hk (by decide) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm12, hm11, hm10]; exact accessible_sub _ hPin_r (by omega) (by omega))
  have hZ11_0 : Zmm32 t13 11 (fun j => f (16 * (k + 12) + j)) := by
    rw [Zmm32, hz13_11, hm12, hm11, hm10]
    have h := zmm32_of_load64 (hIn (k + 12) (by omega) (by omega))
    simpa only [show 64 * (k + 12) = 64 * k + 768 by omega, ← Nat.add_assoc] using h
  have hz13_lt8 : ∀ m < 8, t13.zmm m = s0.zmm m := by
    intro m hm
    rw [hz13_ne m (by omega), hz12_ne m (by omega), hz11_ne m (by omega), hz10_ne m (by omega)]
  have hZ8_at13 : Zmm32 t13 8 (fun j => f (16 * k + j)) :=
    Zmm32.of_zmm_eq hZ8_0 (by rw [hz13_ne 8 (by decide), hz12_ne 8 (by decide), hz11_ne 8 (by decide)])
  have hZ9_at13 : Zmm32 t13 9 (fun j => f (16 * (k + 4) + j)) :=
    Zmm32.of_zmm_eq hZ9_0 (by rw [hz13_ne 9 (by decide), hz12_ne 9 (by decide)])
  have hZ10_at13 : Zmm32 t13 10 (fun j => f (16 * (k + 8) + j)) :=
    Zmm32.of_zmm_eq hZ10_0 (hz13_ne 10 (by decide))
  -- 14-18: qhat5 (zmm10 * zb1 -> zmm12, tmp zmm13)
  obtain ⟨t18, ht18, hrip18, hm18, hr18, hk18, hQ18, hz18_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => mlDsaZetaBar 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip13)
      (fetch_windowUnredPtr 128) decodeUnredPtr_14 (fetch_windowUnredPtr 134) decodeUnredPtr_15
      (fetch_windowUnredPtr 141) decodeUnredPtr_16 (fetch_windowUnredPtr 147) decodeUnredPtr_17
      (fetch_windowUnredPtr 154) decodeUnredPtr_18
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hZ10_at13 (ZmmEven32.of_zmm_eq hz2 (hz13_lt8 2 (by decide))) (fun _ _ => rfl)
      (by unfold ZmmHi32Mask; rw [hz13_lt8 0 (by decide)]; exact hz0)
  -- 19-21: tail3_rr (zmm10 * z1 + zmm12 * negQ -> zmm10)
  obtain ⟨t21, ht21, hrip21, hm21, hr21, hk21, hT21, hz21_ne⟩ :=
    exec_shoup_tail3_rr (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip18)
      (fetch_windowUnredPtr 161) decodeUnredPtr_19 (fetch_windowUnredPtr 167) decodeUnredPtr_20
      (fetch_windowUnredPtr 173) decodeUnredPtr_21
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hZ10_at13 (hz18_ne 10 (by decide) (by decide) (by decide)))
      (Zmm32.of_zmm_eq hz3 (by rw [hz18_ne 3 (by decide) (by decide) (by decide), hz13_lt8 3 (by decide)]))
      hQ18
      (Zmm32.of_zmm_eq hz1 (by rw [hz18_ne 1 (by decide) (by decide) (by decide), hz13_lt8 1 (by decide)]))
  -- 22-23: add zmm12, zmm10, zmm8; sub zmm8, zmm8, zmm10
  obtain ⟨t22, ht22, hrip22, hm22, hr22, hk22, hz22_12, hz22_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip21) (fetch_windowUnredPtr 179) decodeUnredPtr_22 rfl
  obtain ⟨t23, ht23, hrip23, hm23, hr23, hk23, hz23_8, hz23_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip22) (fetch_windowUnredPtr 185) decodeUnredPtr_23 rfl
  have hZ8_at21 : Zmm32 t21 8 (fun j => f (16 * k + j)) :=
    Zmm32.of_zmm_eq hZ8_at13 (by rw [hz21_ne 8 (by decide) (by decide) (by decide), hz18_ne 8 (by decide) (by decide) (by decide)])
  have hL0_k : Zmm32 t23 12 (fun j => fwdL0 f (16 * k + j)) := by
    intro j hj
    rw [hz23_ne 12 (by decide), hz22_12]
    have hadd := lane32_add (t21.zmm 12) (t21.zmm 10) (t21.zmm 8) _ _ hT21 hZ8_at21 j hj
    rw [hadd]; congr 1
    rw [BitVec.add_comm]; unfold fwdL0
    dsimp only; rw [scalarFwdLayer_lo (by omega)]; simp [show 16 * k + j + 128 = 16 * (k + 8) + j by omega, show (16 * k + j) / 256 = 0 by omega]
  have hL0_k8 : Zmm32 t23 8 (fun j => fwdL0 f (16 * (k + 8) + j)) := by
    intro j hj
    rw [hz23_8]
    have hsub := lane32_sub (t22.zmm 8) (t22.zmm 8) (t22.zmm 10) _ _
      (Zmm32.of_zmm_eq hZ8_at21 (hz22_ne 8 (by decide)))
      (Zmm32.of_zmm_eq hT21 (hz22_ne 10 (by decide))) j hj
    rw [hsub]; congr 1; unfold fwdL0
    dsimp only; rw [scalarFwdLayer_hi (by omega)]
    simp [show 16 * (k + 8) + j - 128 = 16 * k + j by omega, show (16 * (k + 8) + j) / 256 = 0 by omega]
  have hz23_lt8 : ∀ m < 8, t23.zmm m = s0.zmm m := by
    intro m hm
    rw [hz23_ne m (by omega), hz22_ne m (by omega), hz21_ne m (by omega) (by omega) (by omega),
        hz18_ne m (by omega) (by omega) (by omega), hz13_lt8 m hm]
  have hZ11_at23 : Zmm32 t23 11 (fun j => f (16 * (k + 12) + j)) :=
    Zmm32.of_zmm_eq hZ11_0 (by rw [hz23_ne 11 (by decide), hz22_ne 11 (by decide), hz21_ne 11 (by decide) (by decide) (by decide), hz18_ne 11 (by decide) (by decide) (by decide)])
  have hZ9_at23 : Zmm32 t23 9 (fun j => f (16 * (k + 4) + j)) :=
    Zmm32.of_zmm_eq hZ9_at13 (by rw [hz23_ne 9 (by decide), hz22_ne 9 (by decide), hz21_ne 9 (by decide) (by decide) (by decide), hz18_ne 9 (by decide) (by decide) (by decide)])
  -- 24-28: qhat5 (zmm11 * zb1 -> zmm10, tmp zmm13)
  obtain ⟨t28, ht28, hrip28, hm28, hr28, hk28, hQ28, hz28_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => mlDsaZetaBar 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip23)
      (fetch_windowUnredPtr 191) decodeUnredPtr_24 (fetch_windowUnredPtr 197) decodeUnredPtr_25
      (fetch_windowUnredPtr 204) decodeUnredPtr_26 (fetch_windowUnredPtr 210) decodeUnredPtr_27
      (fetch_windowUnredPtr 217) decodeUnredPtr_28
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hZ11_at23 (ZmmEven32.of_zmm_eq hz2 (hz23_lt8 2 (by decide))) (fun _ _ => rfl)
      (by unfold ZmmHi32Mask; rw [hz23_lt8 0 (by decide)]; exact hz0)
  -- 29-31: tail3_rr (zmm11 * z1 + zmm10 * negQ -> zmm10)
  obtain ⟨t31, ht31, hrip31, hm31, hr31, hk31, hT31, hz31_ne⟩ :=
    exec_shoup_tail3_rr (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip28)
      (fetch_windowUnredPtr 224) decodeUnredPtr_29 (fetch_windowUnredPtr 230) decodeUnredPtr_30
      (fetch_windowUnredPtr 236) decodeUnredPtr_31
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hZ11_at23 (hz28_ne 11 (by decide) (by decide) (by decide)))
      (Zmm32.of_zmm_eq hz3 (by rw [hz28_ne 3 (by decide) (by decide) (by decide), hz23_lt8 3 (by decide)]))
      hQ28
      (Zmm32.of_zmm_eq hz1 (by rw [hz28_ne 1 (by decide) (by decide) (by decide), hz23_lt8 1 (by decide)]))
  -- 32-33: add zmm11, zmm10, zmm9; sub zmm9, zmm9, zmm10
  obtain ⟨t32, ht32, hrip32, hm32, hr32, hk32, hz32_11, hz32_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip31) (fetch_windowUnredPtr 242) decodeUnredPtr_32 rfl
  obtain ⟨t33, ht33, hrip33, hm33, hr33, hk33, hz33_9, hz33_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip32) (fetch_windowUnredPtr 248) decodeUnredPtr_33 rfl
  have hZ9_at31 : Zmm32 t31 9 (fun j => f (16 * (k + 4) + j)) :=
    Zmm32.of_zmm_eq hZ9_at23 (by rw [hz31_ne 9 (by decide) (by decide) (by decide), hz28_ne 9 (by decide) (by decide) (by decide)])
  have hL0_k4 : Zmm32 t33 11 (fun j => fwdL0 f (16 * (k + 4) + j)) := by
    intro j hj
    rw [hz33_ne 11 (by decide), hz32_11]
    have hadd := lane32_add (t31.zmm 11) (t31.zmm 10) (t31.zmm 9) _ _ hT31 hZ9_at31 j hj
    rw [hadd]; congr 1
    rw [BitVec.add_comm]; unfold fwdL0
    dsimp only; rw [scalarFwdLayer_lo (by omega)]; simp [show 16 * (k + 4) + j + 128 = 16 * (k + 12) + j by omega, show (16 * (k + 4) + j) / 256 = 0 by omega]
  have hL0_k12 : Zmm32 t33 9 (fun j => fwdL0 f (16 * (k + 12) + j)) := by
    intro j hj
    rw [hz33_9]
    have hsub := lane32_sub (t32.zmm 9) (t32.zmm 9) (t32.zmm 10) _ _
      (Zmm32.of_zmm_eq hZ9_at31 (hz32_ne 9 (by decide)))
      (Zmm32.of_zmm_eq hT31 (hz32_ne 10 (by decide))) j hj
    rw [hsub]; congr 1; unfold fwdL0
    dsimp only; rw [scalarFwdLayer_hi (by omega)]
    simp [show 16 * (k + 12) + j - 128 = 16 * (k + 4) + j by omega, show (16 * (k + 12) + j) / 256 = 0 by omega]
  have hz33_lt8 : ∀ m < 8, t33.zmm m = s0.zmm m := by
    intro m hm
    rw [hz33_ne m (by omega), hz32_ne m (by omega), hz31_ne m (by omega) (by omega) (by omega),
        hz28_ne m (by omega) (by omega) (by omega), hz23_lt8 m hm]
  -- 34-38: qhat5 (zmm11 * zb2 -> zmm10, tmp zmm13)
  obtain ⟨t38, ht38, hrip38, hm38, hr38, hk38, hQ38, hz38_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => mlDsaZetaBar 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip33)
      (fetch_windowUnredPtr 254) decodeUnredPtr_34 (fetch_windowUnredPtr 260) decodeUnredPtr_35
      (fetch_windowUnredPtr 267) decodeUnredPtr_36 (fetch_windowUnredPtr 273) decodeUnredPtr_37
      (fetch_windowUnredPtr 280) decodeUnredPtr_38
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hL0_k4 (ZmmEven32.of_zmm_eq hz4 (hz33_lt8 4 (by decide))) (fun _ _ => rfl)
      (by unfold ZmmHi32Mask; rw [hz33_lt8 0 (by decide)]; exact hz0)
  -- 39-41: tail3_rr (zmm11 * z2 + zmm10 * negQ -> zmm10)
  obtain ⟨t41, ht41, hrip41, hm41, hr41, hk41, hT41, hz41_ne⟩ :=
    exec_shoup_tail3_rr (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip38)
      (fetch_windowUnredPtr 287) decodeUnredPtr_39 (fetch_windowUnredPtr 293) decodeUnredPtr_40
      (fetch_windowUnredPtr 299) decodeUnredPtr_41
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hL0_k4 (hz38_ne 11 (by decide) (by decide) (by decide)))
      (Zmm32.of_zmm_eq hz5 (by rw [hz38_ne 5 (by decide) (by decide) (by decide), hz33_lt8 5 (by decide)]))
      hQ38
      (Zmm32.of_zmm_eq hz1 (by rw [hz38_ne 1 (by decide) (by decide) (by decide), hz33_lt8 1 (by decide)]))
  -- 42-43: add zmm11, zmm10, zmm12; sub zmm10, zmm12, zmm10
  obtain ⟨t42, ht42, hrip42, hm42, hr42, hk42, hz42_11, hz42_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip41) (fetch_windowUnredPtr 305) decodeUnredPtr_42 rfl
  obtain ⟨t43, ht43, hrip43, hm43, hr43, hk43, hz43_10, hz43_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip42) (fetch_windowUnredPtr 311) decodeUnredPtr_43 rfl
  have hZ12_at41 : Zmm32 t41 12 (fun j => fwdL0 f (16 * k + j)) :=
    Zmm32.of_zmm_eq hL0_k (by rw [hz41_ne 12 (by decide) (by decide) (by decide), hz38_ne 12 (by decide) (by decide) (by decide),
      hz33_ne 12 (by decide), hz32_ne 12 (by decide), hz31_ne 12 (by decide) (by decide) (by decide),
      hz28_ne 12 (by decide) (by decide) (by decide)])
  have hL1_k : Zmm32 t43 11 (fun j => fwdL1 f (16 * k + j)) := by
    intro j hj
    rw [hz43_ne 11 (by decide), hz42_11]
    have hadd := lane32_add (t41.zmm 11) (t41.zmm 10) (t41.zmm 12) _ _ hT41 hZ12_at41 j hj
    rw [hadd]; congr 1; rw [BitVec.add_comm]; unfold fwdL1
    dsimp only; rw [scalarFwdLayer_lo (by omega)]; simp [show 16 * k + j + 64 = 16 * (k + 4) + j by omega, show (16 * k + j) / 128 = 0 by omega]
  have hL1_k4 : Zmm32 t43 10 (fun j => fwdL1 f (16 * (k + 4) + j)) := by
    intro j hj
    rw [hz43_10]
    have hsub := lane32_sub (t42.zmm 10) (t42.zmm 12) (t42.zmm 10) _ _
      (Zmm32.of_zmm_eq hZ12_at41 (hz42_ne 12 (by decide)))
      (Zmm32.of_zmm_eq hT41 (hz42_ne 10 (by decide))) j hj
    rw [hsub]; congr 1; unfold fwdL1
    dsimp only; rw [scalarFwdLayer_hi (by omega)]
    simp [show 16 * (k + 4) + j - 64 = 16 * k + j by omega, show (16 * (k + 4) + j) / 128 = 0 by omega]
  have hz43_lt8 : ∀ m < 8, t43.zmm m = s0.zmm m := by
    intro m hm
    rw [hz43_ne m (by omega), hz42_ne m (by omega), hz41_ne m (by omega) (by omega) (by omega),
        hz38_ne m (by omega) (by omega) (by omega), hz33_lt8 m hm]
  have hZ9_at43 : Zmm32 t43 9 (fun j => fwdL0 f (16 * (k + 12) + j)) :=
    Zmm32.of_zmm_eq hL0_k12 (by rw [hz43_ne 9 (by decide), hz42_ne 9 (by decide), hz41_ne 9 (by decide) (by decide) (by decide), hz38_ne 9 (by decide) (by decide) (by decide)])
  -- 44-48: qhat5 (zmm9 * zb3 -> zmm12, tmp zmm13)
  obtain ⟨t48, ht48, hrip48, hm48, hr48, hk48, hQ48, hz48_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => mlDsaZetaBar 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip43)
      (fetch_windowUnredPtr 317) decodeUnredPtr_44 (fetch_windowUnredPtr 323) decodeUnredPtr_45
      (fetch_windowUnredPtr 330) decodeUnredPtr_46 (fetch_windowUnredPtr 336) decodeUnredPtr_47
      (fetch_windowUnredPtr 343) decodeUnredPtr_48
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hZ9_at43 (ZmmEven32.of_zmm_eq hz6 (hz43_lt8 6 (by decide))) (fun _ _ => rfl)
      (by unfold ZmmHi32Mask; rw [hz43_lt8 0 (by decide)]; exact hz0)
  -- 49-51: tail3_rr (zmm9 * z3 + zmm12 * negQ -> zmm9)
  obtain ⟨t51, ht51, hrip51, hm51, hr51, hk51, hT51, hz51_ne⟩ :=
    exec_shoup_tail3_rr (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip48)
      (fetch_windowUnredPtr 350) decodeUnredPtr_49 (fetch_windowUnredPtr 356) decodeUnredPtr_50
      (fetch_windowUnredPtr 362) decodeUnredPtr_51
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hZ9_at43 (hz48_ne 9 (by decide) (by decide) (by decide)))
      (Zmm32.of_zmm_eq hz7 (by rw [hz48_ne 7 (by decide) (by decide) (by decide), hz43_lt8 7 (by decide)]))
      hQ48
      (Zmm32.of_zmm_eq hz1 (by rw [hz48_ne 1 (by decide) (by decide) (by decide), hz43_lt8 1 (by decide)]))
  -- 52-53: add zmm12, zmm9, zmm8; sub zmm8, zmm8, zmm9
  obtain ⟨t52, ht52, hrip52, hm52, hr52, hk52, hz52_12, hz52_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip51) (fetch_windowUnredPtr 368) decodeUnredPtr_52 rfl
  obtain ⟨t53, ht53, hrip53, hm53, hr53, hk53, hz53_8, hz53_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip52) (fetch_windowUnredPtr 374) decodeUnredPtr_53 rfl
  have hZ8_at51 : Zmm32 t51 8 (fun j => fwdL0 f (16 * (k + 8) + j)) :=
    Zmm32.of_zmm_eq hL0_k8 (by rw [hz51_ne 8 (by decide) (by decide) (by decide), hz48_ne 8 (by decide) (by decide) (by decide),
      hz43_ne 8 (by decide), hz42_ne 8 (by decide), hz41_ne 8 (by decide) (by decide) (by decide),
      hz38_ne 8 (by decide) (by decide) (by decide), hz33_ne 8 (by decide), hz32_ne 8 (by decide),
      hz31_ne 8 (by decide) (by decide) (by decide), hz28_ne 8 (by decide) (by decide) (by decide)])
  have hL1_k8 : Zmm32 t53 12 (fun j => fwdL1 f (16 * (k + 8) + j)) := by
    intro j hj
    rw [hz53_ne 12 (by decide), hz52_12]
    have hadd := lane32_add (t51.zmm 12) (t51.zmm 9) (t51.zmm 8) _ _ hT51 hZ8_at51 j hj
    rw [hadd]; congr 1; rw [BitVec.add_comm]; unfold fwdL1
    dsimp only; rw [scalarFwdLayer_lo (by omega)]; simp [show 16 * (k + 8) + j + 64 = 16 * (k + 12) + j by omega, show (16 * (k + 8) + j) / 128 = 1 by omega]
  have hL1_k12 : Zmm32 t53 8 (fun j => fwdL1 f (16 * (k + 12) + j)) := by
    intro j hj
    rw [hz53_8]
    have hsub := lane32_sub (t52.zmm 8) (t52.zmm 8) (t52.zmm 9) _ _
      (Zmm32.of_zmm_eq hZ8_at51 (hz52_ne 8 (by decide)))
      (Zmm32.of_zmm_eq hT51 (hz52_ne 9 (by decide))) j hj
    rw [hsub]; congr 1; unfold fwdL1
    dsimp only; rw [scalarFwdLayer_hi (by omega)]
    simp [show 16 * (k + 12) + j - 64 = 16 * (k + 8) + j by omega, show (16 * (k + 12) + j) / 128 = 1 by omega]
  have hL1_k_at53 : Zmm32 t53 11 (fun j => fwdL1 f (16 * k + j)) :=
    Zmm32.of_zmm_eq hL1_k (by rw [hz53_ne 11 (by decide), hz52_ne 11 (by decide), hz51_ne 11 (by decide) (by decide) (by decide), hz48_ne 11 (by decide) (by decide) (by decide)])
  have hL1_k4_at53 : Zmm32 t53 10 (fun j => fwdL1 f (16 * (k + 4) + j)) :=
    Zmm32.of_zmm_eq hL1_k4 (by rw [hz53_ne 10 (by decide), hz52_ne 10 (by decide), hz51_ne 10 (by decide) (by decide) (by decide), hz48_ne 10 (by decide) (by decide) (by decide)])
  have hm53_eq : t53.mem = s0.mem := by
    rw [hm53, hm52, hm51, hm48, hm43, hm42, hm41, hm38, hm33, hm32, hm31, hm28, hm23, hm22, hm21, hm18, hm13, hm12, hm11, hm10]
  have hr53_eq : ∀ r, t53.regs r = s0.regs r := fun r => by
    rw [hr53, hr52, hr51, hr48, hr43, hr42, hr41, hr38, hr33, hr32, hr31, hr28, hr23, hr22, hr21, hr18, hr13, hr12, hr11, hr10]
  -- 54-57: stores to Pout + {0, 256, 512, 768} + 64*k
  obtain ⟨t54, ht54, hrip54, hm54, hr54, hk54, hz54⟩ :=
    exec_evex_store64 (addrVal := Pout + 64 * k) (by decide) (by decide) (rip_norm hrip53) (fetch_windowUnredPtr 380) decodeUnredPtr_54
      (eaNat_base_idx_neg256 t53 _ 6 0 Pout k 256 (by rw [hr53_eq 6, hrsi]) (by rw [hr53_eq 0, hr0]) hk (by decide) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm53_eq]; exact accessible_sub _ hPout_r (by omega) (by omega)) (by rw [hm53_eq]; exact accessible_sub _ hPout_w (by omega) (by omega))
  obtain ⟨t55, ht55, hrip55, hm55, hr55, hk55, hz55⟩ :=
    exec_evex_store64 (addrVal := Pout + 64 * k + 256) (by decide) (by decide) (rip_norm hrip54) (fetch_windowUnredPtr 388) decodeUnredPtr_55
      (eaNat_base_idx_neg256 t54 _ 6 0 Pout k 512 (by rw [hr54, hr53_eq 6, hrsi]) (by rw [hr54, hr53_eq 0, hr0]) hk (by decide) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm54, accessible_writeLE, hm53_eq]; exact accessible_sub _ hPout_r (by omega) (by omega)) (by rw [hm54, accessible_writeLE, hm53_eq]; exact accessible_sub _ hPout_w (by omega) (by omega))
  obtain ⟨t56, ht56, hrip56, hm56, hr56, hk56, hz56⟩ :=
    exec_evex_store64 (addrVal := Pout + 64 * k + 512) (by decide) (by decide) (rip_norm hrip55) (fetch_windowUnredPtr 396) decodeUnredPtr_56
      (eaNat_base_idx_neg256 t55 _ 6 0 Pout k 768 (by rw [hr55, hr54, hr53_eq 6, hrsi]) (by rw [hr55, hr54, hr53_eq 0, hr0]) hk (by decide) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm55, accessible_writeLE, hm54, accessible_writeLE, hm53_eq]; exact accessible_sub _ hPout_r (by omega) (by omega)) (by rw [hm55, accessible_writeLE, hm54, accessible_writeLE, hm53_eq]; exact accessible_sub _ hPout_w (by omega) (by omega))
  obtain ⟨t57, ht57, hrip57, hm57, hr57, hk57, hz57⟩ :=
    exec_evex_store64 (addrVal := Pout + 64 * k + 768) (by decide) (by decide) (rip_norm hrip56) (fetch_windowUnredPtr 404) decodeUnredPtr_57
      (eaNat_base_idx_neg256 t56 _ 6 0 Pout k 1024 (by rw [hr56, hr55, hr54, hr53_eq 6, hrsi]) (by rw [hr56, hr55, hr54, hr53_eq 0, hr0]) hk (by decide) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm56, accessible_writeLE, hm55, accessible_writeLE, hm54, accessible_writeLE, hm53_eq]; exact accessible_sub _ hPout_r (by omega) (by omega)) (by rw [hm56, accessible_writeLE, hm55, accessible_writeLE, hm54, accessible_writeLE, hm53_eq]; exact accessible_sub _ hPout_w (by omega) (by omega))
  -- 58-59: add r0, 64; jne baseUnredPtr + 96
  obtain ⟨t59, ht59, hrip59, hm59, hr59_0, hr59_ne, hk59, hz59⟩ :=
    exec_add64_jne (target := baseUnredPtr + 96) (by decide) (by decide) (by decide)
      (rip_norm hrip57) (fetch_windowUnredPtr 412) decodeUnredPtr_58 (fetch_windowUnredPtr 416) decodeUnredPtr_59
      (by decide)
  have hr57_0 : t57.regs 0 = BitVec.ofNat 64 (2 ^ 64 - 256 + 64 * k) := by
    rw [hr57, hr56, hr55, hr54, hr53_eq 0, hr0]
  have hr59_0v : t59.regs 0 = BitVec.ofNat 64 (2 ^ 64 - 256 + 64 * (k + 1)) := by
    rw [hr59_0, hr57_0]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hrip59_eq : t59.rip = BitVec.ofNat 64 (if k + 1 < 4 then baseUnredPtr + 96 else baseUnredPtr + 422) := by
    rw [hrip59, hr57_0]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hm59_eq : t59.mem = (((s0.mem.writeLE (Pout + 64 * k) 64 (t53.zmm 11)).writeLE (Pout + 64 * (k + 4)) 64 (t53.zmm 10)).writeLE (Pout + 64 * (k + 8)) 64 (t53.zmm 12)).writeLE (Pout + 64 * (k + 12)) 64 (t53.zmm 8) := by
    rw [hm59, hm57, hm56, hm55, hm54, hm53_eq, hz56 8, hz55 8, hz54 8, hz55 12, hz54 12, hz54 10]
    simp only [show 64 * (k + 4) = 64 * k + 256 by omega, show 64 * (k + 8) = 64 * k + 512 by omega,
               show 64 * (k + 12) = 64 * k + 768 by omega, Nat.add_assoc]
  refine ⟨t59, ?_, hrip59_eq, ?_, hr59_0v, ?_, ?_, ?_, ?_⟩
  · simpa only [unredPass1IterTrace, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc] using ht10.trans ht11 |>.trans ht12 |>.trans ht13 |>.trans ht18 |>.trans ht21
      |>.trans ht22 |>.trans ht23 |>.trans ht28 |>.trans ht31 |>.trans ht32 |>.trans ht33
      |>.trans ht38 |>.trans ht41 |>.trans ht42 |>.trans ht43 |>.trans ht48 |>.trans ht51
      |>.trans ht52 |>.trans ht53 |>.trans ht54 |>.trans ht55 |>.trans ht56 |>.trans ht57
      |>.trans ht59
  · rw [hm59_eq]
    exact (((OutOnlyMod.refl s0.mem Pout).of_write64 (by omega)).of_write64 (by omega)).of_write64 (by omega) |>.of_write64 (by omega)
  · intro r h0
    rw [hr59_ne r h0, hr57, hr56, hr55, hr54, hr53_eq r]
  · intro m hm
    rw [hz59 m, hz57 m, hz56 m, hz55 m, hz54 m, hz53_ne m (by omega), hz52_ne m (by omega),
        hz51_ne m (by omega) (by omega) (by omega), hz48_ne m (by omega) (by omega) (by omega), hz43_lt8 m hm]
  · intro c hc hcm
    rw [hm59_eq]
    have hne : ∀ c' < 16, c' % 4 = k → Pin + 64 * c + 64 ≤ Pout + 64 * c' ∨ Pout + 64 * c' + 64 ≤ Pin + 64 * c := by
      intro c' hc' hcm'
      rcases hdisj with rfl | hlt | hgt
      · have : c ≠ c' := by omega
        omega
      · left; omega
      · right; omega
    exact memChunk32_of_write_disjoint (hne (k + 12) (by omega) (by omega))
      (memChunk32_of_write_disjoint (hne (k + 8) (by omega) (by omega))
        (memChunk32_of_write_disjoint (hne (k + 4) (by omega) (by omega))
          (memChunk32_of_write_disjoint (hne k (by omega) (by omega)) (hIn c hc (by omega)))))
  · intro c hc hcm
    rw [hm59_eq]
    by_cases hck : c % 4 = k
    · have hcases : c = k ∨ c = k + 4 ∨ c = k + 8 ∨ c = k + 12 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact memChunk32_of_write_disjoint (by omega)
          (memChunk32_of_write_disjoint (by omega)
            (memChunk32_of_write_disjoint (by omega)
              (memChunk32_of_write64_zmm hL1_k_at53)))
      · exact memChunk32_of_write_disjoint (by omega)
          (memChunk32_of_write_disjoint (by omega)
            (memChunk32_of_write64_zmm hL1_k4_at53))
      · exact memChunk32_of_write_disjoint (by omega)
          (memChunk32_of_write64_zmm hL1_k8)
      · exact memChunk32_of_write64_zmm hL1_k12
    · exact memChunk32_of_write_disjoint (by omega)
        (memChunk32_of_write_disjoint (by omega)
          (memChunk32_of_write_disjoint (by omega)
            (memChunk32_of_write_disjoint (by omega)
              (hOut c hc (by omega)))))

private theorem unred_pass1_loop
    (s0 : State) (Pin Pout : Nat) (f : Nat → BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 (baseUnredPtr + 96))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 (2 ^ 64 - 256 + 64 * 0))
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hPin_hi : Pin + 1024 ≤ 2 ^ 47)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hPin_r : s0.mem.accessible Pin 1024 false = true)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hdisj : Pin = Pout ∨ Pin + 1024 ≤ Pout ∨ Pout + 1024 ≤ Pin)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz2 : ZmmEven32 s0 2 (fun _ => mlDsaZetaBar 1))
    (hz3 : Zmm32 s0 3 (fun _ => mlDsaZetaStd 1))
    (hz4 : ZmmEven32 s0 4 (fun _ => mlDsaZetaBar 2))
    (hz5 : Zmm32 s0 5 (fun _ => mlDsaZetaStd 2))
    (hz6 : ZmmEven32 s0 6 (fun _ => mlDsaZetaBar 3))
    (hz7 : Zmm32 s0 7 (fun _ => mlDsaZetaStd 3))
    (hArr : MemArray32 s0.mem Pin f) :
    ∃ s1, ExecTo 200 s0 s1
      (unredPass1IterTrace Pin Pout 0 ++ unredPass1IterTrace Pin Pout 1 ++
       unredPass1IterTrace Pin Pout 2 ++ unredPass1IterTrace Pin Pout 3) ∧
      s1.rip = BitVec.ofNat 64 (baseUnredPtr + 422) ∧
      OutOnlyMod s0.mem s1.mem Pout ∧
      (∀ r, r ≠ 0 → s1.regs r = s0.regs r) ∧
      ZmmHi32Mask s1 0 ∧
      Zmm32 s1 1 (fun _ => negQ32) ∧
      MemArray32 s1.mem Pout (fwdL1 f) := by
  obtain ⟨s1, ht1, hrip1, hm1, hr1_0, hr1_ne, hz1_lt8, hIn1, hOut1⟩ :=
    unred_pass1_iter s0 Pin Pout 0 f (by decide) hrip hr0 hrdi hrsi hPin_hi hPout_hi hPin_r hPout_r hPout_w hdisj
      hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 (fun c hc _ => hArr c hc) (fun c _ h => by omega)
  obtain ⟨s2, ht2, hrip2, hm2, hr2_0, hr2_ne, hz2_lt8, hIn2, hOut2⟩ :=
    unred_pass1_iter s1 Pin Pout 1 f (by decide) (by simpa using hrip1) hr1_0
      (by rw [hr1_ne 7 (by decide), hrdi])
      (by rw [hr1_ne 6 (by decide), hrsi])
      hPin_hi hPout_hi (by rw [hm1.1]; exact hPin_r) (by rw [hm1.1]; exact hPout_r) (by rw [hm1.1]; exact hPout_w) hdisj
      (by unfold ZmmHi32Mask; rw [hz1_lt8 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (hz1_lt8 1 (by decide)))
      (ZmmEven32.of_zmm_eq hz2 (hz1_lt8 2 (by decide)))
      (Zmm32.of_zmm_eq hz3 (hz1_lt8 3 (by decide)))
      (ZmmEven32.of_zmm_eq hz4 (hz1_lt8 4 (by decide)))
      (Zmm32.of_zmm_eq hz5 (hz1_lt8 5 (by decide)))
      (ZmmEven32.of_zmm_eq hz6 (hz1_lt8 6 (by decide)))
      (Zmm32.of_zmm_eq hz7 (hz1_lt8 7 (by decide)))
      hIn1 hOut1
  obtain ⟨s3, ht3, hrip3, hm3, hr3_0, hr3_ne, hz3_lt8, hIn3, hOut3⟩ :=
    unred_pass1_iter s2 Pin Pout 2 f (by decide) (by simpa using hrip2) hr2_0
      (by rw [hr2_ne 7 (by decide), hr1_ne 7 (by decide), hrdi])
      (by rw [hr2_ne 6 (by decide), hr1_ne 6 (by decide), hrsi])
      hPin_hi hPout_hi (by rw [hm2.1, hm1.1]; exact hPin_r) (by rw [hm2.1, hm1.1]; exact hPout_r) (by rw [hm2.1, hm1.1]; exact hPout_w) hdisj
      (by unfold ZmmHi32Mask; rw [hz2_lt8 0 (by decide), hz1_lt8 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (by rw [hz2_lt8 1 (by decide), hz1_lt8 1 (by decide)]))
      (ZmmEven32.of_zmm_eq hz2 (by rw [hz2_lt8 2 (by decide), hz1_lt8 2 (by decide)]))
      (Zmm32.of_zmm_eq hz3 (by rw [hz2_lt8 3 (by decide), hz1_lt8 3 (by decide)]))
      (ZmmEven32.of_zmm_eq hz4 (by rw [hz2_lt8 4 (by decide), hz1_lt8 4 (by decide)]))
      (Zmm32.of_zmm_eq hz5 (by rw [hz2_lt8 5 (by decide), hz1_lt8 5 (by decide)]))
      (ZmmEven32.of_zmm_eq hz6 (by rw [hz2_lt8 6 (by decide), hz1_lt8 6 (by decide)]))
      (Zmm32.of_zmm_eq hz7 (by rw [hz2_lt8 7 (by decide), hz1_lt8 7 (by decide)]))
      hIn2 hOut2
  obtain ⟨s4, ht4, hrip4, hm4, hr4_0, hr4_ne, hz4_lt8, _, hOut4⟩ :=
    unred_pass1_iter s3 Pin Pout 3 f (by decide) (by simpa using hrip3) hr3_0
      (by rw [hr3_ne 7 (by decide), hr2_ne 7 (by decide), hr1_ne 7 (by decide), hrdi])
      (by rw [hr3_ne 6 (by decide), hr2_ne 6 (by decide), hr1_ne 6 (by decide), hrsi])
      hPin_hi hPout_hi (by rw [hm3.1, hm2.1, hm1.1]; exact hPin_r) (by rw [hm3.1, hm2.1, hm1.1]; exact hPout_r) (by rw [hm3.1, hm2.1, hm1.1]; exact hPout_w) hdisj
      (by unfold ZmmHi32Mask; rw [hz3_lt8 0 (by decide), hz2_lt8 0 (by decide), hz1_lt8 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (by rw [hz3_lt8 1 (by decide), hz2_lt8 1 (by decide), hz1_lt8 1 (by decide)]))
      (ZmmEven32.of_zmm_eq hz2 (by rw [hz3_lt8 2 (by decide), hz2_lt8 2 (by decide), hz1_lt8 2 (by decide)]))
      (Zmm32.of_zmm_eq hz3 (by rw [hz3_lt8 3 (by decide), hz2_lt8 3 (by decide), hz1_lt8 3 (by decide)]))
      (ZmmEven32.of_zmm_eq hz4 (by rw [hz3_lt8 4 (by decide), hz2_lt8 4 (by decide), hz1_lt8 4 (by decide)]))
      (Zmm32.of_zmm_eq hz5 (by rw [hz3_lt8 5 (by decide), hz2_lt8 5 (by decide), hz1_lt8 5 (by decide)]))
      (ZmmEven32.of_zmm_eq hz6 (by rw [hz3_lt8 6 (by decide), hz2_lt8 6 (by decide), hz1_lt8 6 (by decide)]))
      (Zmm32.of_zmm_eq hz7 (by rw [hz3_lt8 7 (by decide), hz2_lt8 7 (by decide), hz1_lt8 7 (by decide)]))
      hIn3 hOut3
  refine ⟨s4, ?_, by simpa using hrip4, hm1.trans hm2 |>.trans hm3 |>.trans hm4, ?_, ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using ht1.trans ht2 |>.trans ht3 |>.trans ht4
  · intro r h0
    rw [hr4_ne r h0, hr3_ne r h0, hr2_ne r h0, hr1_ne r h0]
  · unfold ZmmHi32Mask; rw [hz4_lt8 0 (by decide), hz3_lt8 0 (by decide), hz2_lt8 0 (by decide), hz1_lt8 0 (by decide)]; exact hz0
  · exact Zmm32.of_zmm_eq hz1 (by rw [hz4_lt8 1 (by decide), hz3_lt8 1 (by decide), hz2_lt8 1 (by decide), hz1_lt8 1 (by decide)])
  · intro c hc; exact hOut4 c hc (by omega)

/-! ## Pass-2 prologue (5 steps: baseUnredPtr + 422 -> baseUnredPtr + 448) -/

private theorem unred_pass2_prologue
    (s0 : State)
    (hrip : s0.rip = BitVec.ofNat 64 (baseUnredPtr + 422))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32)) :
    ∃ s1, ExecTo 5 s0 s1 unredPass2PrologueTrace ∧
      s1.rip = BitVec.ofNat 64 (baseUnredPtr + 448) ∧ s1.mem = s0.mem ∧
      s1.regs 0 = BitVec.ofNat 64 0 ∧ s1.regs 1 = BitVec.ofNat 64 0 ∧
      (∀ r, r ≠ 0 → r ≠ 1 → s1.regs r = s0.regs r) ∧
      ZmmHi32Mask s1 0 ∧
      Zmm32 s1 1 (fun _ => negQ32) ∧
      Zmm32 s1 2 fwdPermt2dLo ∧
      Zmm32 s1 3 fwdPermt2dHi := by
  obtain ⟨t60, ht60, hrip60, hm60, hk60, hr60_0, hr60_ne, hz60⟩ :=
    exec_xor32_self (by decide) (by decide) hrip (fetch_windowUnredPtr 422) decodeUnredPtr_60
  obtain ⟨t61, ht61, hrip61, hm61, hr61, hk61, hz61_2, hz61_ne⟩ :=
    exec_evex_load64 (by decide) (by decide) (rip_norm hrip60) (fetch_windowUnredPtr 424) decodeUnredPtr_61
      (eaNat_rip _ (baseUnredPtr + 434) 18446744073709531582 (roBase + 512) (by decide))
      (fun _ => by decide) (by decide) (by rw [hm60]; exact hro.accessible (by decide))
  obtain ⟨t62, ht62, hrip62, hm62, hr62, hk62, hz62_3, hz62_ne⟩ :=
    exec_evex_load64 (by decide) (by decide) (rip_norm hrip61) (fetch_windowUnredPtr 434) decodeUnredPtr_62
      (eaNat_rip _ (baseUnredPtr + 444) 18446744073709531636 (roBase + 576) (by decide))
      (fun _ => by decide) (by decide) (by rw [hm61, hm60]; exact hro.accessible (by decide))
  obtain ⟨t63, ht63, hrip63, hm63, hk63, hr63_1, hr63_ne, hz63⟩ :=
    exec_xor32_self (by decide) (by decide) (rip_norm hrip62) (fetch_windowUnredPtr 444) decodeUnredPtr_63
  obtain ⟨t64, ht64, hrip64, hm64, hr64, hk64, hz64⟩ :=
    exec_nop (by decide) (by decide) (rip_norm hrip63) (fetch_windowUnredPtr 446) decodeUnredPtr_64
  refine ⟨t64, ?_, rip_norm hrip64, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ht60.trans ht61 |>.trans ht62 |>.trans ht63 |>.trans ht64
  · rw [hm64, hm63, hm62, hm61, hm60]
  · rw [hr64, hr63_ne 0 (by decide), hr62, hr61]; exact hr60_0
  · rw [hr64]; exact hr63_1
  · intro r h0 h1; rw [hr64, hr63_ne r h1, hr62, hr61]; exact hr60_ne r h0
  · unfold ZmmHi32Mask; rw [hz64 0, hz63 0, hz62_ne 0 (by decide), hz61_ne 0 (by decide), hz60 0]; exact hz0
  · exact Zmm32.of_zmm_eq hz1 (by rw [hz64 1, hz63 1, hz62_ne 1 (by decide), hz61_ne 1 (by decide), hz60 1])
  · intro j hj; rw [hz64 2, hz63 2, hz62_ne 2 (by decide), hz61_2, hm60]
    exact rodata_load64_zmm32 hro (by decide) ro_unredPermt2dLo j hj
  · intro j hj; rw [hz64 3, hz63 3, hz62_3, hm61, hm60]
    exact rodata_load64_zmm32 hro (by decide) ro_unredPermt2dHi j hj

/-! ## Pass-2 loop sub-blocks (layers 2–7, 168 steps/iter, k = 0..3) -/

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4000 in
/-- Layers 2 and 3a: preserve the four invariant vectors and defer the second pair. -/
private theorem unred_pass2_l2_l3a
    (s0 : State) (Pout k : Nat) (f : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseUnredPtr + 448))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 (4 * k))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hArr : ∀ c < 4, MemChunk32 s0.mem Pout (4 * k + c) (fun j => fwdL1 f (16 * (4 * k + c) + j))) :
    ∃ s1, ExecTo 37 s0 s1 (unredPass2L2L3aTrace Pout k) ∧
      s1.rip = BitVec.ofNat 64 (baseUnredPtr + 704) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m < 4, s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 7 (fun j => fwdL3 f (64 * k + j)) ∧
      Zmm32 s1 5  (fun j => fwdL3 f (64 * k + 16 + j)) ∧
      Zmm32 s1 4  (fun j => fwdL2 f (64 * k + 32 + j)) ∧
      Zmm32 s1 6  (fun j => fwdL2 f (64 * k + 48 + j)) := by
  obtain ⟨t65, ht65, hrip65, hm65, hr65, hk65, hz65_4, hz65_ne⟩ :=
    exec_evex_load64 (addrVal := Pout + 256 * k) (by decide) (by decide) hrip (fetch_windowUnredPtr 448) decodeUnredPtr_65
      (eaNat_base_idx_scale1_disp s0 _ 6 1 Pout (128 * k) 0 hrsi hr1 (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (accessible_sub _ hPout_r (by omega) (by omega))
  obtain ⟨t66, ht66, hrip66, hm66, hr66, hk66, hz66_5, hz66_ne⟩ :=
    exec_evex_load64 (addrVal := Pout + 256 * k + 64) (by decide) (by decide) (rip_norm hrip65) (fetch_windowUnredPtr 455) decodeUnredPtr_66
      (eaNat_base_idx_scale1_disp t65 _ 6 1 Pout (128 * k) 64 (by rw [hr65, hrsi]) (by rw [hr65, hr1]) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm65]; exact accessible_sub _ hPout_r (by omega) (by omega))
  obtain ⟨t67, ht67, hrip67, hm67, hr67, hk67, hz67_6, hz67_ne⟩ :=
    exec_evex_load64 (addrVal := Pout + 256 * k + 128) (by decide) (by decide) (rip_norm hrip66) (fetch_windowUnredPtr 463) decodeUnredPtr_67
      (eaNat_base_idx_scale1_disp t66 _ 6 1 Pout (128 * k) 128 (by rw [hr66, hr65, hrsi]) (by rw [hr66, hr65, hr1]) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm66, hm65]; exact accessible_sub _ hPout_r (by omega) (by omega))
  obtain ⟨t68, ht68, hrip68, hm68, hr68, hk68, hz68_7, hz68_ne⟩ :=
    exec_evex_bcast_mem (addrVal := roBase + 1008 + 4 * k) (by decide) (by decide) (rip_norm hrip67) (fetch_windowUnredPtr 471) decodeUnredPtr_68
      (eaNat_base_disp t67 _ 0 (4 * k) 2098544 (by rw [hr67, hr66, hr65, hr0]) (by omega) |>.trans (by unfold roBase; omega))
      (by unfold roBase; omega) (by rw [hm67, hm66, hm65]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  obtain ⟨t69, ht69, hrip69, hm69, hr69, hk69, hz69_8, hz69_ne⟩ :=
    exec_evex_load64 (addrVal := Pout + 256 * k + 192) (by decide) (by decide) (rip_norm hrip68) (fetch_windowUnredPtr 481) decodeUnredPtr_69
      (eaNat_base_idx_scale1_disp t68 _ 6 1 Pout (128 * k) 192 (by rw [hr68, hr67, hr66, hr65, hrsi]) (by rw [hr68, hr67, hr66, hr65, hr1]) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm68, hm67, hm66, hm65]; exact accessible_sub _ hPout_r (by omega) (by omega))
  obtain ⟨t70, ht70, hrip70, hm70, hr70, hk70, hz70_9, hz70_ne⟩ :=
    exec_evex_bcast_mem (addrVal := roBase + 2032 + 4 * k) (by decide) (by decide) (rip_norm hrip69) (fetch_windowUnredPtr 489) decodeUnredPtr_70
      (eaNat_base_disp t69 _ 0 (4 * k) 2099568 (by rw [hr69, hr68, hr67, hr66, hr65, hr0]) (by omega) |>.trans (by unfold roBase; omega))
      (by unfold roBase; omega) (by rw [hm69, hm68, hm67, hm66, hm65]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  have hm70_eq : t70.mem = s0.mem := by rw [hm70, hm69, hm68, hm67, hm66, hm65]
  have hr70_eq : t70.regs = s0.regs := by rw [hr70, hr69, hr68, hr67, hr66, hr65]
  have hz70_lt4 : ∀ m < 4, t70.zmm m = s0.zmm m := fun m hm => by
    rw [hz70_ne m (by omega), hz69_ne m (by omega), hz68_ne m (by omega), hz67_ne m (by omega), hz66_ne m (by omega), hz65_ne m (by omega)]
  have hZ4 : Zmm32 t70 4 (fun j => fwdL1 f (64 * k + j)) := by
    rw [Zmm32, hz70_ne 4 (by decide), hz69_ne 4 (by decide), hz68_ne 4 (by decide), hz67_ne 4 (by decide), hz66_ne 4 (by decide), hz65_4]
    have h := zmm32_of_load64 (hArr 0 (by decide))
    simpa only [show 64 * (4 * k + 0) = 256 * k by omega, show 16 * (4 * k + 0) = 64 * k by omega] using h
  have hZ5 : Zmm32 t70 5 (fun j => fwdL1 f (64 * k + 16 + j)) := by
    rw [Zmm32, hz70_ne 5 (by decide), hz69_ne 5 (by decide), hz68_ne 5 (by decide), hz67_ne 5 (by decide), hz66_5, hm65]
    have h := zmm32_of_load64 (hArr 1 (by decide))
    simpa only [show 64 * (4 * k + 1) = 256 * k + 64 by omega, show 16 * (4 * k + 1) = 64 * k + 16 by omega, Nat.add_assoc] using h
  have hZ6 : Zmm32 t70 6 (fun j => fwdL1 f (64 * k + 32 + j)) := by
    rw [Zmm32, hz70_ne 6 (by decide), hz69_ne 6 (by decide), hz68_ne 6 (by decide), hz67_6, hm66, hm65]
    have h := zmm32_of_load64 (hArr 2 (by decide))
    simpa only [show 64 * (4 * k + 2) = 256 * k + 128 by omega, show 16 * (4 * k + 2) = 64 * k + 32 by omega, Nat.add_assoc] using h
  have hZ8 : Zmm32 t70 8 (fun j => fwdL1 f (64 * k + 48 + j)) := by
    rw [Zmm32, hz70_ne 8 (by decide), hz69_8, hm68, hm67, hm66, hm65]
    have h := zmm32_of_load64 (hArr 3 (by decide))
    simpa only [show 64 * (4 * k + 3) = 256 * k + 192 by omega, show 16 * (4 * k + 3) = 64 * k + 48 by omega, Nat.add_assoc] using h
  have hZ7 : Zmm32 t70 7 (fun _ => mlDsaZetaStd (4 + k)) := by
    rw [Zmm32, hz70_ne 7 (by decide), hz69_ne 7 (by decide), hz68_7, hm67, hm66, hm65]
    simpa only [Nat.add_assoc] using rodata_bcast32_zmm32 hro (off := 1008 + 4 * k) (by unfold roLen; omega) (ro_zetas_std_4_15 k (by omega))
  have hZ9 : Zmm32 t70 9 (fun _ => mlDsaZetaBar (4 + k)) := by
    rw [Zmm32, hz70_9, hm69, hm68, hm67, hm66, hm65]
    simpa only [Nat.add_assoc] using rodata_bcast32_zmm32 hro (off := 2032 + 4 * k) (by unfold roLen; omega) (ro_zetas_bar_4_15 k (by omega))
  obtain ⟨t75, ht75, hrip75, hm75, hr75, hk75, hQ75, hz75_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => mlDsaZetaBar (4 + k)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip70)
      (fetch_windowUnredPtr 499) decodeUnredPtr_71 (fetch_windowUnredPtr 505) decodeUnredPtr_72
      (fetch_windowUnredPtr 512) decodeUnredPtr_73 (fetch_windowUnredPtr 518) decodeUnredPtr_74
      (fetch_windowUnredPtr 525) decodeUnredPtr_75
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hZ6 hZ9.toEven (fun _ _ => rfl)
      (by unfold ZmmHi32Mask; rw [hz70_lt4 0 (by decide)]; exact hz0)
  obtain ⟨t78, ht78, hrip78, hm78, hr78, hk78, hT78, hz78_ne⟩ :=
    exec_shoup_tail3_rr (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip75)
      (fetch_windowUnredPtr 532) decodeUnredPtr_76 (fetch_windowUnredPtr 538) decodeUnredPtr_77
      (fetch_windowUnredPtr 544) decodeUnredPtr_78
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hZ6 (hz75_ne 6 (by decide) (by decide) (by decide)))
      (Zmm32.of_zmm_eq hZ7 (hz75_ne 7 (by decide) (by decide) (by decide)))
      hQ75
      (Zmm32.of_zmm_eq hz1 (by rw [hz75_ne 1 (by decide) (by decide) (by decide), hz70_lt4 1 (by decide)]))
  obtain ⟨t79, ht79, hrip79, hm79, hr79, hk79, hz79_10, hz79_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip78) (fetch_windowUnredPtr 550) decodeUnredPtr_79 rfl
  obtain ⟨t80, ht80, hrip80, hm80, hr80, hk80, hz80_4, hz80_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip79) (fetch_windowUnredPtr 556) decodeUnredPtr_80 rfl
  have hZ4_at78 : Zmm32 t78 4 (fun j => fwdL1 f (64 * k + j)) :=
    Zmm32.of_zmm_eq hZ4 (by rw [hz78_ne 4 (by decide) (by decide) (by decide), hz75_ne 4 (by decide) (by decide) (by decide)])
  have hL2_0 : Zmm32 t80 10 (fun j => fwdL2 f (64 * k + j)) := by
    intro j hj; rw [hz80_ne 10 (by decide), hz79_10]
    rw [lane32_add (t78.zmm 10) (t78.zmm 6) (t78.zmm 4) _ _ hT78 hZ4_at78 j hj]; congr 1
    rw [BitVec.add_comm]; unfold fwdL2
    dsimp only; rw [scalarFwdLayer_lo (by omega)]; simp [show 64 * k + j + 32 = 64 * k + 32 + j by omega, show (64 * k + j) / 64 = k by omega]
  have hL2_2 : Zmm32 t80 4 (fun j => fwdL2 f (64 * k + 32 + j)) := by
    intro j hj; rw [hz80_4]
    rw [lane32_sub (t79.zmm 4) (t79.zmm 4) (t79.zmm 6) _ _
      (Zmm32.of_zmm_eq hZ4_at78 (hz79_ne 4 (by decide)))
      (Zmm32.of_zmm_eq hT78 (hz79_ne 6 (by decide))) j hj]; congr 1; unfold fwdL2
    dsimp only; rw [scalarFwdLayer_hi (by omega)]; simp [show 64 * k + 32 + j - 32 = 64 * k + j by omega, show (64 * k + 32 + j) / 64 = k by omega]
  have hz80_lt4 : ∀ m < 4, t80.zmm m = s0.zmm m := fun m hm => by
    rw [hz80_ne m (by omega), hz79_ne m (by omega), hz78_ne m (by omega) (by omega) (by omega), hz75_ne m (by omega) (by omega) (by omega), hz70_lt4 m hm]
  have hZ8_at80 : Zmm32 t80 8 (fun j => fwdL1 f (64 * k + 48 + j)) :=
    Zmm32.of_zmm_eq hZ8 (by rw [hz80_ne 8 (by decide), hz79_ne 8 (by decide), hz78_ne 8 (by decide) (by decide) (by decide), hz75_ne 8 (by decide) (by decide) (by decide)])
  have hZ9_at80 : Zmm32 t80 9 (fun _ => mlDsaZetaBar (4 + k)) :=
    Zmm32.of_zmm_eq hZ9 (by rw [hz80_ne 9 (by decide), hz79_ne 9 (by decide), hz78_ne 9 (by decide) (by decide) (by decide), hz75_ne 9 (by decide) (by decide) (by decide)])
  obtain ⟨t85, ht85, hrip85, hm85, hr85, hk85, hQ85, hz85_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => mlDsaZetaBar (4 + k)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip80)
      (fetch_windowUnredPtr 562) decodeUnredPtr_81 (fetch_windowUnredPtr 568) decodeUnredPtr_82
      (fetch_windowUnredPtr 575) decodeUnredPtr_83 (fetch_windowUnredPtr 581) decodeUnredPtr_84
      (fetch_windowUnredPtr 588) decodeUnredPtr_85
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hZ8_at80 hZ9_at80.toEven (fun _ _ => rfl)
      (by unfold ZmmHi32Mask; rw [hz80_lt4 0 (by decide)]; exact hz0)
  obtain ⟨t88, ht88, hrip88, hm88, hr88, hk88, hT88, hz88_ne⟩ :=
    exec_shoup_tail3_rr (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip85)
      (fetch_windowUnredPtr 595) decodeUnredPtr_86 (fetch_windowUnredPtr 601) decodeUnredPtr_87
      (fetch_windowUnredPtr 607) decodeUnredPtr_88
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hZ8_at80 (hz85_ne 8 (by decide) (by decide) (by decide)))
      (Zmm32.of_zmm_eq hZ7 (by rw [hz85_ne 7 (by decide) (by decide) (by decide), hz80_ne 7 (by decide), hz79_ne 7 (by decide), hz78_ne 7 (by decide) (by decide) (by decide), hz75_ne 7 (by decide) (by decide) (by decide)]))
      hQ85
      (Zmm32.of_zmm_eq hz1 (by rw [hz85_ne 1 (by decide) (by decide) (by decide), hz80_lt4 1 (by decide)]))
  obtain ⟨t89, ht89, hrip89, hm89, hr89, hk89, hz89_7, hz89_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip88) (fetch_windowUnredPtr 613) decodeUnredPtr_89 rfl
  have hm89_eq : t89.mem = s0.mem := by rw [hm89, hm88, hm85, hm80, hm79, hm78, hm75, hm70_eq]
  have hr89_eq : t89.regs = s0.regs := by rw [hr89, hr88, hr85, hr80, hr79, hr78, hr75, hr70_eq]
  obtain ⟨t90, ht90, hrip90, hm90, hr90, hk90, hz90_8, hz90_ne⟩ :=
    exec_evex_bcast_mem (addrVal := roBase + 2048 + 8 * k) (by decide) (by decide) (rip_norm hrip89) (fetch_windowUnredPtr 619) decodeUnredPtr_90
      (eaNat_base_idx_scale0_disp t89 _ 0 0 (4 * k) (4 * k) 2099584 (by rw [hr89_eq, hr0]) (by rw [hr89_eq, hr0]) (by omega) |>.trans (by unfold roBase; omega))
      (by unfold roBase; omega) (by rw [hm89_eq]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  obtain ⟨t91, ht91, hrip91, hm91, hr91, hk91, hz91_6, hz91_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip90) (fetch_windowUnredPtr 630) decodeUnredPtr_91 rfl
  have hZ5_at88 : Zmm32 t88 5 (fun j => fwdL1 f (64 * k + 16 + j)) :=
    Zmm32.of_zmm_eq hZ5 (by rw [hz88_ne 5 (by decide) (by decide) (by decide), hz85_ne 5 (by decide) (by decide) (by decide), hz80_ne 5 (by decide), hz79_ne 5 (by decide), hz78_ne 5 (by decide) (by decide) (by decide), hz75_ne 5 (by decide) (by decide) (by decide)])
  have hL2_1 : Zmm32 t91 7 (fun j => fwdL2 f (64 * k + 16 + j)) := by
    intro j hj; rw [hz91_ne 7 (by decide), hz90_ne 7 (by decide), hz89_7]
    rw [lane32_add (t88.zmm 7) (t88.zmm 6) (t88.zmm 5) _ _ hT88 hZ5_at88 j hj]; congr 1
    rw [BitVec.add_comm]; unfold fwdL2
    dsimp only; rw [scalarFwdLayer_lo (by omega)]; simp [show 64 * k + 16 + j + 32 = 64 * k + 48 + j by omega, show (64 * k + 16 + j) / 64 = k by omega]
  have hL2_3 : Zmm32 t91 6 (fun j => fwdL2 f (64 * k + 48 + j)) := by
    intro j hj; rw [hz91_6]
    rw [lane32_sub (t90.zmm 6) (t90.zmm 5) (t90.zmm 6) _ _
      (Zmm32.of_zmm_eq hZ5_at88 (by rw [hz90_ne 5 (by decide), hz89_ne 5 (by decide)]))
      (Zmm32.of_zmm_eq hT88 (by rw [hz90_ne 6 (by decide), hz89_ne 6 (by decide)])) j hj]; congr 1; unfold fwdL2
    dsimp only; rw [scalarFwdLayer_hi (by omega)]; simp [show 64 * k + 48 + j - 32 = 64 * k + 16 + j by omega, show (64 * k + 48 + j) / 64 = k by omega]
  have hZ8_zb : Zmm32 t91 8 (fun _ => mlDsaZetaBar (8 + 2 * k)) := by
    rw [Zmm32, hz91_ne 8 (by decide), hz90_8, hm89_eq]
    have h := rodata_bcast32_zmm32 hro (off := 2032 + 4 * (4 + 2 * k)) (by unfold roLen; omega) (ro_zetas_bar_4_15 (4 + 2 * k) (by omega))
    simpa only [show 2032 + 4 * (4 + 2 * k) = 2048 + 8 * k by omega, show 4 + (4 + 2 * k) = 8 + 2 * k by omega, Nat.add_assoc] using h
  have hz91_lt4 : ∀ m < 4, t91.zmm m = s0.zmm m := fun m hm => by
    rw [hz91_ne m (by omega), hz90_ne m (by omega), hz89_ne m (by omega), hz88_ne m (by omega) (by omega) (by omega), hz85_ne m (by omega) (by omega) (by omega), hz80_lt4 m hm]
  obtain ⟨t96, ht96, hrip96, hm96, hr96, hk96, hQ96, hz96_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun _ => mlDsaZetaBar (8 + 2 * k)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip91)
      (fetch_windowUnredPtr 636) decodeUnredPtr_92 (fetch_windowUnredPtr 642) decodeUnredPtr_93
      (fetch_windowUnredPtr 649) decodeUnredPtr_94 (fetch_windowUnredPtr 655) decodeUnredPtr_95
      (fetch_windowUnredPtr 662) decodeUnredPtr_96
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hL2_1 hZ8_zb.toEven (fun _ _ => rfl)
      (by unfold ZmmHi32Mask; rw [hz91_lt4 0 (by decide)]; exact hz0)
  have hm96_eq : t96.mem = s0.mem := by rw [hm96, hm91, hm90, hm89_eq]
  have hr96_eq : t96.regs = s0.regs := by rw [hr96, hr91, hr90, hr89_eq]
  obtain ⟨t99, ht99, hrip99, hm99, hr99, hk99, hT99, hz99_ne⟩ :=
    exec_shoup_tail3_mem (addrVal := roBase + 1024 + 8 * k) (fz := fun _ => mlDsaZetaStd (8 + 2 * k)) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip96)
      (fetch_windowUnredPtr 669) decodeUnredPtr_97 (fetch_windowUnredPtr 680) decodeUnredPtr_98
      (fetch_windowUnredPtr 686) decodeUnredPtr_99
      (eaNat_base_idx_scale0_disp t96 _ 0 0 (4 * k) (4 * k) 2098560 (by rw [hr96_eq, hr0]) (by rw [hr96_eq, hr0]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inr rfl) (by rw [show (if 32 ≠ 0 then 32 / 8 else 64) = 4 from rfl]; unfold roBase; omega)
      (by rw [show (if 32 ≠ 0 then 32 / 8 else 64) = 4 from rfl, hm96_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by
        intro j hj; change elem (ExecEVEX.repl 32 512 (t96.mem.readLE _ 4)) 32 j = _; rw [hm96_eq]
        have h := rodata_bcast32_elem hro (off := 1008 + 4 * (4 + 2 * k)) (by unfold roLen; omega) (ro_zetas_std_4_15 (4 + 2 * k) (by omega)) j hj
        simpa only [show 1008 + 4 * (4 + 2 * k) = 1024 + 8 * k by omega, show 4 + (4 + 2 * k) = 8 + 2 * k by omega, Nat.add_assoc] using h)
      (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hL2_1 (hz96_ne 7 (by decide) (by decide) (by decide)))
      hQ96
      (Zmm32.of_zmm_eq hz1 (by rw [hz96_ne 1 (by decide) (by decide) (by decide), hz91_lt4 1 (by decide)]))
  obtain ⟨t100, ht100, hrip100, hm100, hr100, hk100, hz100_7, hz100_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip99) (fetch_windowUnredPtr 692) decodeUnredPtr_100 rfl
  obtain ⟨t101, ht101, hrip101, hm101, hr101, hk101, hz101_5, hz101_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip100) (fetch_windowUnredPtr 698) decodeUnredPtr_101 rfl
  have hZ10_at99 : Zmm32 t99 10 (fun j => fwdL2 f (64 * k + j)) :=
    Zmm32.of_zmm_eq hL2_0 (by rw [hz99_ne 10 (by decide) (by decide) (by decide), hz96_ne 10 (by decide) (by decide) (by decide), hz91_ne 10 (by decide), hz90_ne 10 (by decide), hz89_ne 10 (by decide), hz88_ne 10 (by decide) (by decide) (by decide), hz85_ne 10 (by decide) (by decide) (by decide)])
  refine ⟨t101, ?_, rip_norm hrip101, by rw [hm101, hm100, hm99, hm96_eq], by rw [hr101, hr100, hr99, hr96_eq], ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [unredPass2L2L3aTrace, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc, show 32 / 8 = 4 from rfl, show (if 32 ≠ 0 then 32 / 8 else 64) = 4 from rfl] using ht65.trans ht66 |>.trans ht67 |>.trans ht68 |>.trans ht69 |>.trans ht70
      |>.trans ht75 |>.trans ht78 |>.trans ht79 |>.trans ht80 |>.trans ht85 |>.trans ht88
      |>.trans ht89 |>.trans ht90 |>.trans ht91 |>.trans ht96 |>.trans ht99 |>.trans ht100 |>.trans ht101
  · intro m hm
    rw [hz101_ne m (by omega), hz100_ne m (by omega), hz99_ne m (by omega) (by omega) (by omega),
        hz96_ne m (by omega) (by omega) (by omega), hz91_lt4 m hm]
  · intro j hj; rw [hz101_ne 7 (by decide), hz100_7]
    rw [lane32_add (t99.zmm 7) (t99.zmm 5) (t99.zmm 10) _ _ hT99 hZ10_at99 j hj]; congr 1
    rw [BitVec.add_comm]; unfold fwdL3
    dsimp only; rw [scalarFwdLayer_lo (by omega)]; simp [show 64 * k + j + 16 = 64 * k + 16 + j by omega, show (64 * k + j) / 32 = 2 * k by omega]
  · intro j hj; rw [hz101_5]
    rw [lane32_sub (t100.zmm 5) (t100.zmm 10) (t100.zmm 5) _ _
      (Zmm32.of_zmm_eq hZ10_at99 (hz100_ne 10 (by decide)))
      (Zmm32.of_zmm_eq hT99 (hz100_ne 5 (by decide))) j hj]; congr 1; unfold fwdL3
    dsimp only; rw [scalarFwdLayer_hi (by omega)]; simp [show 64 * k + 16 + j - 16 = 64 * k + j by omega, show (64 * k + 16 + j) / 32 = 2 * k by omega]
  · exact Zmm32.of_zmm_eq hL2_2 (by rw [hz101_ne 4 (by decide), hz100_ne 4 (by decide), hz99_ne 4 (by decide) (by decide) (by decide), hz96_ne 4 (by decide) (by decide) (by decide), hz91_ne 4 (by decide), hz90_ne 4 (by decide), hz89_ne 4 (by decide), hz88_ne 4 (by decide) (by decide) (by decide), hz85_ne 4 (by decide) (by decide) (by decide)])
  · exact Zmm32.of_zmm_eq hL2_3 (by rw [hz101_ne 6 (by decide), hz100_ne 6 (by decide), hz99_ne 6 (by decide) (by decide) (by decide), hz96_ne 6 (by decide) (by decide) (by decide)])


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- First short pair: layers 4 and 5. -/
private theorem unred_pass2_short0_a
    (s0 : State) (k : Nat) (lo0 hi0 : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseUnredPtr + 704))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz7 : Zmm32 s0 7 lo0)
    (hz5 : Zmm32 s0 5 hi0) :
    ∃ s1, ExecTo 28 s0 s1 (unredPass2Short0ATrace k) ∧
      s1.rip = BitVec.ofNat 64 (baseUnredPtr + 906) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m, m < 5 ∨ m = 6 → s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 7 (fwdS5Lo (fun b => mlDsaZetaStd (32 + 4 * (2 * k) + b)) (fun b => mlDsaZetaBar (32 + 4 * (2 * k) + b))
        (fwdS4Lo (fun b => mlDsaZetaStd (16 + 2 * (2 * k) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k) + b)) lo0 hi0)
        (fwdS4Hi (fun b => mlDsaZetaStd (16 + 2 * (2 * k) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k) + b)) lo0 hi0)) ∧
      Zmm32 s1 5 (fwdS5Hi (fun b => mlDsaZetaStd (32 + 4 * (2 * k) + b)) (fun b => mlDsaZetaBar (32 + 4 * (2 * k) + b))
        (fwdS4Lo (fun b => mlDsaZetaStd (16 + 2 * (2 * k) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k) + b)) lo0 hi0)
        (fwdS4Hi (fun b => mlDsaZetaStd (16 + 2 * (2 * k) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k) + b)) lo0 hi0)) ∧
      Zmm32 s1 10 (fun j => mlDsaZetaBar (64 + 8 * (2 * k) + fwdZ6Blk j)) ∧
      Zmm32 s1 11 (fun j => mlDsaZetaBar (128 + 16 * (2 * k) + fwdZ7Blk j)) := by
  let p := 2 * k
  let z4 : Nat → BitVec 32 := fun b => mlDsaZetaStd (16 + 2 * p + b)
  let z4b : Nat → BitVec 32 := fun b => mlDsaZetaBar (16 + 2 * p + b)
  let z5 : Nat → BitVec 32 := fun b => mlDsaZetaStd (32 + 4 * p + b)
  let z5b : Nat → BitVec 32 := fun b => mlDsaZetaBar (32 + 4 * p + b)
  let z6 : Nat → BitVec 32 := fun b => mlDsaZetaStd (64 + 8 * p + b)
  let z6b : Nat → BitVec 32 := fun b => mlDsaZetaBar (64 + 8 * p + b)
  let z7 : Nat → BitVec 32 := fun b => mlDsaZetaStd (128 + 16 * p + b)
  let z7b : Nat → BitVec 32 := fun b => mlDsaZetaBar (128 + 16 * p + b)
  obtain ⟨t102, ht102, hrip102, hm102, hr102, hk102, hz102_8, hz102_ne⟩ :=
    exec_evex_load64 (addrVal := roBase + 3552 + 128 * k) (by decide) (by decide) hrip (fetch_windowUnredPtr 704) decodeUnredPtr_102
      (eaNat_base_disp s0 _ 1 (128 * k) 2101088 hr1 (by omega) |>.trans (by unfold roBase; omega))
      (fun h => by cases h) (by unfold roBase; omega) ((by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  obtain ⟨t103, ht103, hrip103, hm103, hr103, hk103, hz103_9, hz103_ne⟩ :=
    exec_evex_load64 (addrVal := roBase + 4576 + 128 * k) (by decide) (by decide) (rip_norm hrip102) (fetch_windowUnredPtr 714) decodeUnredPtr_103
      (eaNat_base_disp t102 _ 1 (128 * k) 2102112 (by rw [hr102, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (fun h => by cases h) (by unfold roBase; omega) (by rw [hm102]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  obtain ⟨t104, ht104, hrip104, hm104, hr104, hk104, hz104_10, hz104_ne⟩ :=
    exec_evex_load64 (addrVal := roBase + 5600 + 128 * k) (by decide) (by decide) (rip_norm hrip103) (fetch_windowUnredPtr 724) decodeUnredPtr_104
      (eaNat_base_disp t103 _ 1 (128 * k) 2103136 (by rw [hr103, hr102, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (fun h => by cases h) (by unfold roBase; omega) (by rw [hm103, hm102]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  obtain ⟨t105, ht105, hrip105, hm105, hr105, hk105, hz105_11, hz105_ne⟩ :=
    exec_evex_load64 (addrVal := roBase + 6624 + 128 * k) (by decide) (by decide) (rip_norm hrip104) (fetch_windowUnredPtr 734) decodeUnredPtr_105
      (eaNat_base_disp t104 _ 1 (128 * k) 2104160 (by rw [hr104, hr103, hr102, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (fun h => by cases h) (by unfold roBase; omega) (by rw [hm104, hm103, hm102]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  have hm105_eq : t105.mem = s0.mem := by rw [hm105, hm104, hm103, hm102]
  have hr105_eq : t105.regs = s0.regs := by rw [hr105, hr104, hr103, hr102]
  have hz105_keep : ∀ m, m < 8 → t105.zmm m = s0.zmm m := fun m hm => by
    rw [hz105_ne m (by omega), hz104_ne m (by omega), hz103_ne m (by omega), hz102_ne m (by omega)]
  have hZB4 : Zmm32 t105 8 (fun j => z4b (fwdZ4Blk j)) := by
    rw [Zmm32, hz105_ne 8 (by decide), hz104_ne 8 (by decide), hz103_ne 8 (by decide), hz102_8]
    have h := rodata_load64_zmm32 hro (off := 3552 + 64 * p) (by unfold roLen; omega) (ro_fwd_z4q p (by omega))
    simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 64 * (2 * k) = 128 * k by omega, Nat.add_assoc] using h
  have hZB5 : Zmm32 t105 9 (fun j => z5b (fwdZ5Blk j)) := by
    rw [Zmm32, hz105_ne 9 (by decide), hz104_ne 9 (by decide), hz103_9, hm102]
    have h := rodata_load64_zmm32 hro (off := 4576 + 64 * p) (by unfold roLen; omega) (ro_fwd_z5q p (by omega))
    simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 64 * (2 * k) = 128 * k by omega, Nat.add_assoc] using h
  have hZB6 : Zmm32 t105 10 (fun j => z6b (fwdZ6Blk j)) := by
    rw [Zmm32, hz105_ne 10 (by decide), hz104_10, hm103, hm102]
    have h := rodata_load64_zmm32 hro (off := 5600 + 64 * p) (by unfold roLen; omega) (ro_fwd_z6q p (by omega))
    simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 64 * (2 * k) = 128 * k by omega, Nat.add_assoc] using h
  have hZB7 : Zmm32 t105 11 (fun j => z7b (fwdZ7Blk j)) := by
    rw [Zmm32, hz105_11, hm104, hm103, hm102]
    have h := rodata_load64_zmm32 hro (off := 6624 + 64 * p) (by unfold roLen; omega) (ro_fwd_z7q p (by omega))
    simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 64 * (2 * k) = 128 * k by omega, Nat.add_assoc] using h
  have hz5' : Zmm32 s0 5 hi0 := hz5
  let a4 := insert256_1_32F lo0 hi0
  let b4 := shuf128_32F 238 lo0 hi0
  let t4 : Nat → BitVec 32 := fun j => shoupMul (b4 j) (z4 (fwdZ4Blk j)) (z4b (fwdZ4Blk j))
  let lo4 := fwdS4Lo z4 z4b lo0 hi0
  let hi4 := fwdS4Hi z4 z4b lo0 hi0
  obtain ⟨t106, ht106, hrip106, hm106, hr106, hk106, hz106_12, hz106_ne⟩ :=
    exec_evex_insert256_1 (by decide) (by decide) (rip_norm hrip105) (fetch_windowUnredPtr 744) decodeUnredPtr_106
  obtain ⟨t107, ht107, hrip107, hm107, hr107, hk107, hz107_5, hz107_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip106) (fetch_windowUnredPtr 751) decodeUnredPtr_107 rfl
  have hA4 : Zmm32 t107 12 a4 := by
    intro j hj; rw [hz107_ne 12 (by decide), hz106_12]
    exact lane32_insert256_1 _ _ lo0 hi0 (Zmm32.of_zmm_eq hz7 (hz105_keep 7 (by decide))) (Zmm32.of_zmm_eq hz5' (hz105_keep 5 (by decide))) j hj
  have hB4 : Zmm32 t107 5 b4 := by
    intro j hj; rw [hz107_5]
    exact lane32_shuf128 238 _ _ _ _ _ _ (Zmm32.of_zmm_eq hz7 (by rw [hz106_ne 7 (by decide), hz105_keep 7 (by decide)])) (Zmm32.of_zmm_eq hz5' (by rw [hz106_ne 5 (by decide), hz105_keep 5 (by decide)])) j hj
  obtain ⟨t111, ht111, hrip111, hm111, hr111, hk111, hE121, hO121, hz111_ne⟩ :=
    exec_shoup_qhat4 (fzb := fun j => z4b (fwdZ4Blk j)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip107)
      (fetch_windowUnredPtr 758) decodeUnredPtr_108 (fetch_windowUnredPtr 764) decodeUnredPtr_109
      (fetch_windowUnredPtr 771) decodeUnredPtr_110 (fetch_windowUnredPtr 777) decodeUnredPtr_111
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB4 (Zmm32.of_zmm_eq hZB4 (by rw [hz107_ne 8 (by decide), hz106_ne 8 (by decide)])).toEven
      (fun j _ => congrArg z4b (fwdZ4Blk_pair j))
  have hm111_eq : t111.mem = s0.mem := by rw [hm111, hm107, hm106, hm105_eq]
  have hr111_eq : t111.regs = s0.regs := by rw [hr111, hr107, hr106, hr105_eq]
  obtain ⟨t115, ht115, hrip115, hm115, hr115, hk115, hT4, hz115_ne⟩ :=
    exec_shoup_tail4_mem_interleaved (addrVal := roBase + 3040 + 128 * k) (fz := fun j => z4 (fwdZ4Blk j)) (fzb := fun j => z4b (fwdZ4Blk j))
      (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip111)
      (fetch_windowUnredPtr 784) decodeUnredPtr_112 (fetch_windowUnredPtr 794) decodeUnredPtr_113
      (fetch_windowUnredPtr 801) decodeUnredPtr_114 (fetch_windowUnredPtr 807) decodeUnredPtr_115
      (eaNat_base_disp t111 _ 1 (128 * k) 2100576 (by rw [hr111_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inl rfl) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl]; unfold roBase; omega) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl, hm111_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (t111.mem.readLE _ 64) 32 j = _; rw [hm111_eq]; have h := rodata_load64_elem hro (off := 3040 + 64 * p) (by unfold roLen; omega) (ro_fwd_z4 p (by omega)) j hj
          simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 64 * (2 * k) = 128 * k by omega, Nat.add_assoc] using h)
      (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hB4 (hz111_ne 5 (by decide) (by decide) (by decide))) hE121 hO121
      (by unfold ZmmHi32Mask; rw [hz111_ne 0 (by decide) (by decide) (by decide), hz107_ne 0 (by decide), hz106_ne 0 (by decide), hz105_keep 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (by rw [hz111_ne 1 (by decide) (by decide) (by decide), hz107_ne 1 (by decide), hz106_ne 1 (by decide), hz105_keep 1 (by decide)]))
  obtain ⟨t116, ht116, hrip116, hm116, hr116, hk116, hz116_7, hz116_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip115) (fetch_windowUnredPtr 813) decodeUnredPtr_116 rfl
  obtain ⟨t117, ht117, hrip117, hm117, hr117, hk117, hz117_5, hz117_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip116) (fetch_windowUnredPtr 819) decodeUnredPtr_117 rfl
  have hA4_at115 : Zmm32 t115 12 a4 := Zmm32.of_zmm_eq hA4 (by rw [hz115_ne 12 (by decide) (by decide) (by decide) (by decide), hz111_ne 12 (by decide) (by decide) (by decide)])
  have hLo4 : Zmm32 t117 7 lo4 := fun j hj => by
    rw [hz117_ne 7 (by decide), hz116_7, lane32_add _ _ _ _ _ hT4 hA4_at115 j hj]; congr 1; exact BitVec.add_comm _ _
  have hHi4 : Zmm32 t117 5 hi4 := fun j hj => by
    rw [hz117_5, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hA4_at115 (hz116_ne 12 (by decide))) (Zmm32.of_zmm_eq hT4 (hz116_ne 5 (by decide))) j hj]; rfl
  have hz117_keep : ∀ m, m < 5 ∨ m = 6 ∨ m = 9 ∨ m = 10 ∨ m = 11 → t117.zmm m = t105.zmm m := fun m hm => by
    rcases hm with h | rfl | rfl | rfl | rfl
    · rw [hz117_ne m (by omega), hz116_ne m (by omega), hz115_ne m (by omega) (by omega) (by omega) (by omega),
          hz111_ne m (by omega) (by omega) (by omega), hz107_ne m (by omega), hz106_ne m (by omega)]
    all_goals rw [hz117_ne _ (by decide), hz116_ne _ (by decide), hz115_ne _ (by decide) (by decide) (by decide) (by decide),
                  hz111_ne _ (by decide) (by decide) (by decide), hz107_ne _ (by decide), hz106_ne _ (by decide)]
  have hm117_eq : t117.mem = s0.mem := by rw [hm117, hm116, hm115, hm111_eq]
  have hr117_eq : t117.regs = s0.regs := by rw [hr117, hr116, hr115, hr111_eq]
  let a5 := shuf128_32F 136 lo4 hi4
  let b5 := shuf128_32F 221 lo4 hi4
  let t5 : Nat → BitVec 32 := fun j => shoupMul (b5 j) (z5 (fwdZ5Blk j)) (z5b (fwdZ5Blk j))
  let lo5 := fwdS5Lo z5 z5b lo4 hi4
  let hi5 := fwdS5Hi z5 z5b lo4 hi4
  obtain ⟨t118, ht118, hrip118, hm118, hr118, hk118, hz118_8, hz118_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip117) (fetch_windowUnredPtr 825) decodeUnredPtr_118 rfl
  obtain ⟨t119, ht119, hrip119, hm119, hr119, hk119, hz119_5, hz119_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip118) (fetch_windowUnredPtr 832) decodeUnredPtr_119 rfl
  have hA5 : Zmm32 t119 8 a5 := fun j hj => by rw [hz119_ne 8 (by decide), hz118_8]; exact lane32_shuf128 136 _ _ _ _ _ _ hLo4 hHi4 j hj
  have hB5 : Zmm32 t119 5 b5 := fun j hj => by rw [hz119_5]; exact lane32_shuf128 221 _ _ _ _ _ _ (Zmm32.of_zmm_eq hLo4 (hz118_ne 7 (by decide))) (Zmm32.of_zmm_eq hHi4 (hz118_ne 5 (by decide))) j hj
  obtain ⟨t124, ht124, hrip124, hm124, hr124, hk124, hQ5, hz124_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun j => z5b (fwdZ5Blk j)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip119)
      (fetch_windowUnredPtr 839) decodeUnredPtr_120 (fetch_windowUnredPtr 845) decodeUnredPtr_121
      (fetch_windowUnredPtr 852) decodeUnredPtr_122 (fetch_windowUnredPtr 858) decodeUnredPtr_123
      (fetch_windowUnredPtr 865) decodeUnredPtr_124
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB5 (Zmm32.of_zmm_eq hZB5 (by rw [hz119_ne 9 (by decide), hz118_ne 9 (by decide), hz117_keep 9 (by omega)])).toEven
      (fun j hj => by congr 1; unfold fwdZ5Blk; rw [show (2 * j + 1) / 4 = 2 * j / 4 by omega])
      (by unfold ZmmHi32Mask; rw [hz119_ne 0 (by decide), hz118_ne 0 (by decide), hz117_keep 0 (by omega), hz105_keep 0 (by decide)]; exact hz0)
  have hm124_eq : t124.mem = s0.mem := by rw [hm124, hm119, hm118, hm117_eq]
  have hr124_eq : t124.regs = s0.regs := by rw [hr124, hr119, hr118, hr117_eq]
  obtain ⟨t127, ht127, hrip127, hm127, hr127, hk127, hT5, hz127_ne⟩ :=
    exec_shoup_tail3_mem (addrVal := roBase + 4064 + 128 * k) (fz := fun j => z5 (fwdZ5Blk j)) (fzb := fun j => z5b (fwdZ5Blk j))
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip124)
      (fetch_windowUnredPtr 872) decodeUnredPtr_125 (fetch_windowUnredPtr 882) decodeUnredPtr_126
      (fetch_windowUnredPtr 888) decodeUnredPtr_127
      (eaNat_base_disp t124 _ 1 (128 * k) 2101600 (by rw [hr124_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inl rfl) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl]; unfold roBase; omega) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl, hm124_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (t124.mem.readLE _ 64) 32 j = _; rw [hm124_eq]; have h := rodata_load64_elem hro (off := 4064 + 64 * p) (by unfold roLen; omega) (ro_fwd_z5 p (by omega)) j hj
          simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 64 * (2 * k) = 128 * k by omega, Nat.add_assoc] using h)
      (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hB5 (hz124_ne 5 (by decide) (by decide) (by decide))) hQ5
      (Zmm32.of_zmm_eq hz1 (by rw [hz124_ne 1 (by decide) (by decide) (by decide), hz119_ne 1 (by decide), hz118_ne 1 (by decide), hz117_keep 1 (by omega), hz105_keep 1 (by decide)]))
  obtain ⟨t128, ht128, hrip128, hm128, hr128, hk128, hz128_7, hz128_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip127) (fetch_windowUnredPtr 894) decodeUnredPtr_128 rfl
  obtain ⟨t129, ht129, hrip129, hm129, hr129, hk129, hz129_5, hz129_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip128) (fetch_windowUnredPtr 900) decodeUnredPtr_129 rfl
  have hA5_at127 : Zmm32 t127 8 a5 := Zmm32.of_zmm_eq hA5 (by rw [hz127_ne 8 (by decide) (by decide) (by decide), hz124_ne 8 (by decide) (by decide) (by decide)])
  have hLo5 : Zmm32 t129 7 lo5 := fun j hj => by
    rw [hz129_ne 7 (by decide), hz128_7, lane32_add _ _ _ _ _ hT5 hA5_at127 j hj]; congr 1; exact BitVec.add_comm _ _
  have hHi5 : Zmm32 t129 5 hi5 := fun j hj => by
    rw [hz129_5, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hA5_at127 (hz128_ne 8 (by decide))) (Zmm32.of_zmm_eq hT5 (hz128_ne 5 (by decide))) j hj]; rfl
  have hz129_keep : ∀ m, m < 5 ∨ m = 6 ∨ m = 10 ∨ m = 11 → t129.zmm m = t105.zmm m := fun m hm => by
    rcases hm with h | rfl | rfl | rfl
    · rw [hz129_ne m (by omega), hz128_ne m (by omega), hz127_ne m (by omega) (by omega) (by omega),
          hz124_ne m (by omega) (by omega) (by omega), hz119_ne m (by omega), hz118_ne m (by omega), hz117_keep m (Or.inl h)]
    all_goals rw [hz129_ne _ (by decide), hz128_ne _ (by decide), hz127_ne _ (by decide) (by decide) (by decide),
                  hz124_ne _ (by decide) (by decide) (by decide), hz119_ne _ (by decide), hz118_ne _ (by decide), hz117_keep _ (by decide)]
  have hm129_eq : t129.mem = s0.mem := by rw [hm129, hm128, hm127, hm124_eq]
  have hr129_eq : t129.regs = s0.regs := by rw [hr129, hr128, hr127, hr124_eq]
  refine ⟨t129, ?_, rip_norm hrip129, hm129_eq, hr129_eq, ?_, hLo5, hHi5,
    Zmm32.of_zmm_eq hZB6 (hz129_keep 10 (by omega)),
    Zmm32.of_zmm_eq hZB7 (hz129_keep 11 (by omega))⟩
  · simpa only [unredPass2Short0ATrace, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc, show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl] using
      ht102.trans ht103 |>.trans ht104 |>.trans ht105 |>.trans ht106 |>.trans ht107
      |>.trans ht111 |>.trans ht115 |>.trans ht116 |>.trans ht117 |>.trans ht118 |>.trans ht119
      |>.trans ht124 |>.trans ht127 |>.trans ht128 |>.trans ht129
  · intro m hm; rw [hz129_keep m (by omega), hz105_keep m (by omega)]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- First short pair: layers 6 and 7, unshuffle into ZMM7 and ZMM5. -/
private theorem unred_pass2_short0_b
    (s0 : State) (k : Nat) (lo5 hi5 : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseUnredPtr + 906))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz2 : Zmm32 s0 2 fwdPermt2dLo)
    (hz3 : Zmm32 s0 3 fwdPermt2dHi)
    (hLo5 : Zmm32 s0 7 lo5)
    (hHi5 : Zmm32 s0 5 hi5)
    (hZB6 : Zmm32 s0 10 (fun j => mlDsaZetaBar (64 + 8 * (2 * k) + fwdZ6Blk j)))
    (hZB7 : Zmm32 s0 11 (fun j => mlDsaZetaBar (128 + 16 * (2 * k) + fwdZ7Blk j))) :
    ∃ s1, ExecTo 28 s0 s1 (unredPass2Short0BTrace k) ∧
      s1.rip = BitVec.ofNat 64 (baseUnredPtr + 1091) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m, m < 5 ∨ m = 6 → s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 7  (fun j => permt2d_32F fwdPermt2dLo
        (fwdS7Lo (fun b => mlDsaZetaStd (128 + 16 * (2 * k) + b)) (fun b => mlDsaZetaBar (128 + 16 * (2 * k) + b))
          (fwdS6Lo (fun b => mlDsaZetaStd (64 + 8 * (2 * k) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k) + b)) lo5 hi5)
          (fwdS6Hi (fun b => mlDsaZetaStd (64 + 8 * (2 * k) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k) + b)) lo5 hi5))
        (fwdS7Hi (fun b => mlDsaZetaStd (128 + 16 * (2 * k) + b)) (fun b => mlDsaZetaBar (128 + 16 * (2 * k) + b))
          (fwdS6Lo (fun b => mlDsaZetaStd (64 + 8 * (2 * k) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k) + b)) lo5 hi5)
          (fwdS6Hi (fun b => mlDsaZetaStd (64 + 8 * (2 * k) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k) + b)) lo5 hi5)) j) ∧
      Zmm32 s1 5 (fun j => permt2d_32F fwdPermt2dHi
        (fwdS7Lo (fun b => mlDsaZetaStd (128 + 16 * (2 * k) + b)) (fun b => mlDsaZetaBar (128 + 16 * (2 * k) + b))
          (fwdS6Lo (fun b => mlDsaZetaStd (64 + 8 * (2 * k) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k) + b)) lo5 hi5)
          (fwdS6Hi (fun b => mlDsaZetaStd (64 + 8 * (2 * k) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k) + b)) lo5 hi5))
        (fwdS7Hi (fun b => mlDsaZetaStd (128 + 16 * (2 * k) + b)) (fun b => mlDsaZetaBar (128 + 16 * (2 * k) + b))
          (fwdS6Lo (fun b => mlDsaZetaStd (64 + 8 * (2 * k) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k) + b)) lo5 hi5)
          (fwdS6Hi (fun b => mlDsaZetaStd (64 + 8 * (2 * k) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k) + b)) lo5 hi5)) j) := by
  let p := 2 * k
  let z6 : Nat → BitVec 32 := fun b => mlDsaZetaStd (64 + 8 * p + b)
  let z6b : Nat → BitVec 32 := fun b => mlDsaZetaBar (64 + 8 * p + b)
  let z7 : Nat → BitVec 32 := fun b => mlDsaZetaStd (128 + 16 * p + b)
  let z7b : Nat → BitVec 32 := fun b => mlDsaZetaBar (128 + 16 * p + b)
  let t129 := s0
  let t105 := s0
  have hrip129 : t129.rip = BitVec.ofNat 64 (baseUnredPtr + 900 + 6) := hrip
  have hm129_eq : t129.mem = s0.mem := rfl
  have hr129_eq : t129.regs = s0.regs := rfl
  have hz129_keep : ∀ m, m < 5 ∨ m = 6 ∨ m = 10 ∨ m = 11 → t129.zmm m = t105.zmm m := fun _ _ => rfl
  have hz105_keep : ∀ m, m < 8 → t105.zmm m = s0.zmm m := fun _ _ => rfl
  let a6 := unpckl64_32F lo5 hi5
  let b6 := unpckh64_32F lo5 hi5
  let t6 : Nat → BitVec 32 := fun j => shoupMul (b6 j) (z6 (fwdZ6Blk j)) (z6b (fwdZ6Blk j))
  let lo6 := fwdS6Lo z6 z6b lo5 hi5
  let hi6 := fwdS6Hi z6 z6b lo5 hi5
  obtain ⟨t130, ht130, hrip130, hm130, hr130, hk130, hz130_8, hz130_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip129) (fetch_windowUnredPtr 906) decodeUnredPtr_130 rfl
  obtain ⟨t131, ht131, hrip131, hm131, hr131, hk131, hz131_5, hz131_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip130) (fetch_windowUnredPtr 912) decodeUnredPtr_131 rfl
  have hA6 : Zmm32 t131 8 a6 := fun j hj => by rw [hz131_ne 8 (by decide), hz130_8]; exact lane32_unpckl64 _ _ _ _ _ hLo5 hHi5 j hj
  have hB6 : Zmm32 t131 5 b6 := fun j hj => by rw [hz131_5]; exact lane32_unpckh64 _ _ _ _ _ (Zmm32.of_zmm_eq hLo5 (hz130_ne 7 (by decide))) (Zmm32.of_zmm_eq hHi5 (hz130_ne 5 (by decide))) j hj
  obtain ⟨t136, ht136, hrip136, hm136, hr136, hk136, hQ6, hz136_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun j => z6b (fwdZ6Blk j)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip131)
      (fetch_windowUnredPtr 918) decodeUnredPtr_132 (fetch_windowUnredPtr 924) decodeUnredPtr_133
      (fetch_windowUnredPtr 931) decodeUnredPtr_134 (fetch_windowUnredPtr 937) decodeUnredPtr_135
      (fetch_windowUnredPtr 944) decodeUnredPtr_136
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB6 (Zmm32.of_zmm_eq hZB6 (by rw [hz131_ne 10 (by decide), hz130_ne 10 (by decide), hz129_keep 10 (by omega)])).toEven
      (fun j hj => by congr 1; unfold fwdZ6Blk; rw [show (2 * j + 1) / 2 = 2 * j / 2 by omega])
      (by unfold ZmmHi32Mask; rw [hz131_ne 0 (by decide), hz130_ne 0 (by decide), hz129_keep 0 (by omega), hz105_keep 0 (by decide)]; exact hz0)
  have hm136_eq : t136.mem = s0.mem := by rw [hm136, hm131, hm130, hm129_eq]
  have hr136_eq : t136.regs = s0.regs := by rw [hr136, hr131, hr130, hr129_eq]
  obtain ⟨t139, ht139, hrip139, hm139, hr139, hk139, hT6, hz139_ne⟩ :=
    exec_shoup_tail3_mem (addrVal := roBase + 5088 + 128 * k) (fz := fun j => z6 (fwdZ6Blk j)) (fzb := fun j => z6b (fwdZ6Blk j))
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip136)
      (fetch_windowUnredPtr 951) decodeUnredPtr_137 (fetch_windowUnredPtr 961) decodeUnredPtr_138
      (fetch_windowUnredPtr 967) decodeUnredPtr_139
      (eaNat_base_disp t136 _ 1 (128 * k) 2102624 (by rw [hr136_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inl rfl) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl]; unfold roBase; omega) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl, hm136_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (t136.mem.readLE _ 64) 32 j = _; rw [hm136_eq]; have h := rodata_load64_elem hro (off := 5088 + 64 * p) (by unfold roLen; omega) (ro_fwd_z6 p (by omega)) j hj
          simpa only [p, z6, z6b, z7, z7b, show 64 * (2 * k) = 128 * k by omega, Nat.add_assoc] using h)
      (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hB6 (hz136_ne 5 (by decide) (by decide) (by decide))) hQ6
      (Zmm32.of_zmm_eq hz1 (by rw [hz136_ne 1 (by decide) (by decide) (by decide), hz131_ne 1 (by decide), hz130_ne 1 (by decide), hz129_keep 1 (by omega), hz105_keep 1 (by decide)]))
  obtain ⟨t140, ht140, hrip140, hm140, hr140, hk140, hz140_7, hz140_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip139) (fetch_windowUnredPtr 973) decodeUnredPtr_140 rfl
  obtain ⟨t141, ht141, hrip141, hm141, hr141, hk141, hz141_5, hz141_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip140) (fetch_windowUnredPtr 979) decodeUnredPtr_141 rfl
  have hA6_at139 : Zmm32 t139 8 a6 := Zmm32.of_zmm_eq hA6 (by rw [hz139_ne 8 (by decide) (by decide) (by decide), hz136_ne 8 (by decide) (by decide) (by decide)])
  have hLo6 : Zmm32 t141 7 lo6 := fun j hj => by
    rw [hz141_ne 7 (by decide), hz140_7, lane32_add _ _ _ _ _ hT6 hA6_at139 j hj]; congr 1; exact BitVec.add_comm _ _
  have hHi6 : Zmm32 t141 5 hi6 := fun j hj => by
    rw [hz141_5, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hA6_at139 (hz140_ne 8 (by decide))) (Zmm32.of_zmm_eq hT6 (hz140_ne 5 (by decide))) j hj]; rfl
  have hz141_keep : ∀ m, m < 5 ∨ m = 6 ∨ m = 11 → t141.zmm m = t105.zmm m := fun m hm => by
    rcases hm with h | rfl | rfl
    · rw [hz141_ne m (by omega), hz140_ne m (by omega), hz139_ne m (by omega) (by omega) (by omega),
          hz136_ne m (by omega) (by omega) (by omega), hz131_ne m (by omega), hz130_ne m (by omega), hz129_keep m (Or.inl h)]
    all_goals rw [hz141_ne _ (by decide), hz140_ne _ (by decide), hz139_ne _ (by decide) (by decide) (by decide),
                  hz136_ne _ (by decide) (by decide) (by decide), hz131_ne _ (by decide), hz130_ne _ (by decide), hz129_keep _ (by decide)]
  have hm141_eq : t141.mem = s0.mem := by rw [hm141, hm140, hm139, hm136_eq]
  have hr141_eq : t141.regs = s0.regs := by rw [hr141, hr140, hr139, hr136_eq]
  let a7 := shufps_32F 136 lo6 hi6
  let b7 := shufps_32F 221 lo6 hi6
  let t7 : Nat → BitVec 32 := fun j => shoupMul (b7 j) (z7 (fwdZ7Blk j)) (z7b (fwdZ7Blk j))
  let lo7 := fwdS7Lo z7 z7b lo6 hi6
  let hi7 := fwdS7Hi z7 z7b lo6 hi6
  obtain ⟨t142, ht142, hrip142, hm142, hr142, hk142, hz142_8, hz142_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip141) (fetch_windowUnredPtr 985) decodeUnredPtr_142 rfl
  have hB7 : Zmm32 t142 8 b7 := fun j hj => by rw [hz142_8]; exact lane32_shufps 221 _ _ _ _ _ hLo6 hHi6 j hj
  obtain ⟨t147, ht147, hrip147, hm147, hr147, hk147, hE157, hO157, hz147_ne⟩ :=
    exec_shoup_qhat5_vec (fzb := fun j => z7b (fwdZ7Blk j)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip142)
      (fetch_windowUnredPtr 992) decodeUnredPtr_143 (fetch_windowUnredPtr 998) decodeUnredPtr_144
      (fetch_windowUnredPtr 1005) decodeUnredPtr_145 (fetch_windowUnredPtr 1012) decodeUnredPtr_146
      (fetch_windowUnredPtr 1018) decodeUnredPtr_147
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB7 (Zmm32.of_zmm_eq hZB7 (by rw [hz142_ne 11 (by decide), hz141_keep 11 (by omega)]))
  obtain ⟨t148, ht148, hrip148, hm148, hr148, hk148, hz148_9, hz148_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip147) (fetch_windowUnredPtr 1025) decodeUnredPtr_148 rfl
  have hQ7 : Zmm32 t148 9 (fun j => shoupQhat (b7 j) (z7b (fwdZ7Blk j))) := fun j hj => by
    have hHm : t147.zmm 0 = ExecEVEX.repl 64 512 0xFFFFFFFF00000000 := by
      rw [hz147_ne 0 (by decide) (by decide) (by decide) (by decide), hz142_ne 0 (by decide), hz141_keep 0 (by omega), hz105_keep 0 (by decide)]; exact hz0
    rw [hz148_9, hHm]
    exact lane32_ternlog248_shoupQhat _ _ b7 (fun j => z7b (fwdZ7Blk j)) (zmm_lt t147 9) (zmm_lt t147 10) hE157 hO157 j hj
  have hm148_eq : t148.mem = s0.mem := by rw [hm148, hm147, hm142, hm141_eq]
  have hr148_eq : t148.regs = s0.regs := by rw [hr148, hr147, hr142, hr141_eq]
  obtain ⟨t151, ht151, hrip151, hm151, hr151, hk151, hT7, hz151_ne⟩ :=
    exec_shoup_tail3_mem (addrVal := roBase + 6112 + 128 * k) (fz := fun j => z7 (fwdZ7Blk j)) (fzb := fun j => z7b (fwdZ7Blk j))
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip148)
      (fetch_windowUnredPtr 1032) decodeUnredPtr_149 (fetch_windowUnredPtr 1042) decodeUnredPtr_150
      (fetch_windowUnredPtr 1048) decodeUnredPtr_151
      (eaNat_base_disp t148 _ 1 (128 * k) 2103648 (by rw [hr148_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inl rfl) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl]; unfold roBase; omega) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl, hm148_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (t148.mem.readLE _ 64) 32 j = _; rw [hm148_eq]; have h := rodata_load64_elem hro (off := 6112 + 64 * p) (by unfold roLen; omega) (ro_fwd_z7 p (by omega)) j hj
          simpa only [p, z6, z6b, z7, z7b, show 64 * (2 * k) = 128 * k by omega, Nat.add_assoc] using h)
      (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hB7 (by rw [hz148_ne 8 (by decide), hz147_ne 8 (by decide) (by decide) (by decide) (by decide)])) hQ7
      (Zmm32.of_zmm_eq hz1 (by rw [hz148_ne 1 (by decide), hz147_ne 1 (by decide) (by decide) (by decide) (by decide), hz142_ne 1 (by decide), hz141_keep 1 (by omega), hz105_keep 1 (by decide)]))
  obtain ⟨t152, ht152, hrip152, hm152, hr152, hk152, hz152_7, hz152_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip151) (fetch_windowUnredPtr 1054) decodeUnredPtr_152 rfl
  obtain ⟨t153, ht153, hrip153, hm153, hr153, hk153, hz153_5, hz153_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip152) (fetch_windowUnredPtr 1061) decodeUnredPtr_153 rfl
  obtain ⟨t154, ht154, hrip154, hm154, hr154, hk154, hz154_8, hz154_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip153) (fetch_windowUnredPtr 1067) decodeUnredPtr_154 rfl
  have hA7 : Zmm32 t152 7 a7 := fun j hj => by
    rw [hz152_7]; exact lane32_shufps 136 _ _ _ _ _
      (Zmm32.of_zmm_eq hLo6 (by rw [hz151_ne 7 (by decide) (by decide) (by decide), hz148_ne 7 (by decide), hz147_ne 7 (by decide) (by decide) (by decide) (by decide), hz142_ne 7 (by decide)]))
      (Zmm32.of_zmm_eq hHi6 (by rw [hz151_ne 5 (by decide) (by decide) (by decide), hz148_ne 5 (by decide), hz147_ne 5 (by decide) (by decide) (by decide) (by decide), hz142_ne 5 (by decide)])) j hj
  have hLo7 : Zmm32 t154 5 lo7 := fun j hj => by
    rw [hz154_ne 5 (by decide), hz153_5, lane32_add _ _ _ _ _ (Zmm32.of_zmm_eq hT7 (hz152_ne 8 (by decide))) hA7 j hj]; congr 1; exact BitVec.add_comm _ _
  have hHi7 : Zmm32 t154 8 hi7 := fun j hj => by
    rw [hz154_8, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hA7 (hz153_ne 7 (by decide))) (Zmm32.of_zmm_eq hT7 (by rw [hz153_ne 8 (by decide), hz152_ne 8 (by decide)])) j hj]; rfl
  obtain ⟨t155, ht155, hrip155, hm155, hr155, hk155, hz155_7, hz155_ne⟩ :=
    exec_evex_mov_rr (by decide) (by decide) (rip_norm hrip154) (fetch_windowUnredPtr 1073) decodeUnredPtr_155
  obtain ⟨t156, ht156, hrip156, hm156, hr156, hk156, hz156_7, hz156_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip155) (fetch_windowUnredPtr 1079) decodeUnredPtr_156 rfl
  obtain ⟨t157, ht157, hrip157, hm157, hr157, hk157, hz157_5, hz157_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip156) (fetch_windowUnredPtr 1085) decodeUnredPtr_157 rfl
  have hz157_keep : ∀ m, m < 5 ∨ m = 6 → t157.zmm m = s0.zmm m := fun m hm => by
    rcases hm with h | rfl
    · rw [hz157_ne m (by omega), hz156_ne m (by omega), hz155_ne m (by omega), hz154_ne m (by omega),
          hz153_ne m (by omega), hz152_ne m (by omega), hz151_ne m (by omega) (by omega) (by omega),
          hz148_ne m (by omega), hz147_ne m (by omega) (by omega) (by omega) (by omega),
          hz142_ne m (by omega), hz141_keep m (Or.inl h), hz105_keep m (by omega)]
    · rw [hz157_ne 6 (by decide), hz156_ne 6 (by decide), hz155_ne 6 (by decide), hz154_ne 6 (by decide),
          hz153_ne 6 (by decide), hz152_ne 6 (by decide), hz151_ne 6 (by decide) (by decide) (by decide),
          hz148_ne 6 (by decide), hz147_ne 6 (by decide) (by decide) (by decide) (by decide),
          hz142_ne 6 (by decide), hz141_keep 6 (by decide), hz105_keep 6 (by decide)]
  have hOutLo : Zmm32 t157 7 (fun j => permt2d_32F fwdPermt2dLo lo7 hi7 j) := fun j hj => by
    rw [hz157_ne 7 (by decide), hz156_7]
    exact lane32_permt2d _ _ _ lo7 fwdPermt2dLo hi7 (fun j hj => by rw [hz155_7]; exact hLo7 j hj) (Zmm32.of_zmm_eq hz2 (by rw [hz155_ne 2 (by decide), hz154_ne 2 (by decide), hz153_ne 2 (by decide), hz152_ne 2 (by decide), hz151_ne 2 (by decide) (by decide) (by decide), hz148_ne 2 (by decide), hz147_ne 2 (by decide) (by decide) (by decide) (by decide), hz142_ne 2 (by decide), hz141_keep 2 (by omega), hz105_keep 2 (by decide)])) (Zmm32.of_zmm_eq hHi7 (hz155_ne 8 (by decide))) j hj
  have hOutHi : Zmm32 t157 5 (fun j => permt2d_32F fwdPermt2dHi lo7 hi7 j) := fun j hj => by
    rw [hz157_5]
    exact lane32_permt2d _ _ _ lo7 fwdPermt2dHi hi7 (Zmm32.of_zmm_eq hLo7 (by rw [hz156_ne 5 (by decide), hz155_ne 5 (by decide)])) (Zmm32.of_zmm_eq hz3 (by rw [hz156_ne 3 (by decide), hz155_ne 3 (by decide), hz154_ne 3 (by decide), hz153_ne 3 (by decide), hz152_ne 3 (by decide), hz151_ne 3 (by decide) (by decide) (by decide), hz148_ne 3 (by decide), hz147_ne 3 (by decide) (by decide) (by decide) (by decide), hz142_ne 3 (by decide), hz141_keep 3 (by omega), hz105_keep 3 (by decide)])) (Zmm32.of_zmm_eq hHi7 (by rw [hz156_ne 8 (by decide), hz155_ne 8 (by decide)])) j hj
  refine ⟨t157, ?_, rip_norm hrip157, by rw [hm157, hm156, hm155, hm154, hm153, hm152, hm151, hm148_eq],
          by rw [hr157, hr156, hr155, hr154, hr153, hr152, hr151, hr148_eq], ?_, ?_, ?_⟩
  · simpa only [unredPass2Short0BTrace, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc, show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl] using ht130.trans ht131
      |>.trans ht136 |>.trans ht139 |>.trans ht140 |>.trans ht141 |>.trans ht142 |>.trans ht147
      |>.trans ht148 |>.trans ht151 |>.trans ht152 |>.trans ht153 |>.trans ht154 |>.trans ht155
      |>.trans ht156 |>.trans ht157
  · exact hz157_keep
  · exact hOutLo
  · exact hOutHi


private theorem unred_pass2_short0
    (s0 : State) (k : Nat) (f : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseUnredPtr + 704))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz2 : Zmm32 s0 2 fwdPermt2dLo)
    (hz3 : Zmm32 s0 3 fwdPermt2dHi)
    (hz7 : Zmm32 s0 7 (fun j => fwdL3 f (64 * k + j)))
    (hz5 : Zmm32 s0 5 (fun j => fwdL3 f (64 * k + 16 + j))) :
    ∃ s1, ExecTo 56 s0 s1 (unredPass2Short0Trace k) ∧
      s1.rip = BitVec.ofNat 64 (baseUnredPtr + 1091) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m, m < 5 ∨ m = 6 → s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 7  (fun j => scalarFwdNtt256Unreduced f (64 * k + j)) ∧
      Zmm32 s1 5 (fun j => scalarFwdNtt256Unreduced f (64 * k + 16 + j)) := by
  let p := 2 * k
  let z4 : Nat → BitVec 32 := fun b => mlDsaZetaStd (16 + 2 * p + b)
  let z4b : Nat → BitVec 32 := fun b => mlDsaZetaBar (16 + 2 * p + b)
  let z5 : Nat → BitVec 32 := fun b => mlDsaZetaStd (32 + 4 * p + b)
  let z5b : Nat → BitVec 32 := fun b => mlDsaZetaBar (32 + 4 * p + b)
  let z6 : Nat → BitVec 32 := fun b => mlDsaZetaStd (64 + 8 * p + b)
  let z6b : Nat → BitVec 32 := fun b => mlDsaZetaBar (64 + 8 * p + b)
  let z7 : Nat → BitVec 32 := fun b => mlDsaZetaStd (128 + 16 * p + b)
  let z7b : Nat → BitVec 32 := fun b => mlDsaZetaBar (128 + 16 * p + b)
  let lo0 : Nat → BitVec 32 := fun j => fwdL3 f (64 * k + j)
  obtain ⟨sM, htA, hripM, hmM, hrM, hzM, hLo5, hHi5, hZB6, hZB7⟩ :=
    unred_pass2_short0_a s0 k lo0 (fun j => lo0 (16 + j)) hk hrip hr1 hro hz0 hz1 hz7
      (fun j hj => by simpa only [lo0, Nat.add_assoc] using hz5 j hj)
  obtain ⟨s1, htB, hrip1, hm1, hr1', hz1', h7, h5⟩ :=
    unred_pass2_short0_b sM k _ _ hk hripM (by rw [hrM, hr1]) (by rw [hmM]; exact hro)
      (by unfold ZmmHi32Mask; rw [hzM 0 (by omega)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (hzM 1 (by omega))) (Zmm32.of_zmm_eq hz2 (hzM 2 (by omega)))
      (Zmm32.of_zmm_eq hz3 (hzM 3 (by omega)))
      hLo5 hHi5 hZB6 hZB7
  obtain ⟨hShort1, hShort2⟩ := fwdShortPair_defs_eq z4 z4b z5 z5b z6 z6b z7 z7b lo0
  refine ⟨s1, ?_, hrip1, hm1.trans hmM, hr1'.trans hrM, fun m hm => (hz1' m hm).trans (hzM m hm), ?_, ?_⟩
  · exact htA.trans htB
  · intro j hj
    rw [h7 j hj]; dsimp only; rw [unreduced_eq_layers]
    apply congrArg BitVec.toNat
    exact (hShort1 j hj).trans (by
      have hs := fwdL3_slice32 f p j (by omega)
      simpa only [p, lo0, show 32 * (2 * k) = 64 * k by omega, z4, z4b, z5, z5b, z6, z6b, z7, z7b] using hs.symm)
  · intro j hj
    rw [h5 j hj]; dsimp only; rw [unreduced_eq_layers]
    apply congrArg BitVec.toNat
    exact (hShort2 j hj).trans (by
      have hs := fwdL3_slice32 f p (16 + j) (by omega)
      simpa only [p, lo0, show 32 * (2 * k) = 64 * k by omega, show 64 * k + (16 + j) = 64 * k + 16 + j by omega, z4, z4b, z5, z5b, z6, z6b, z7, z7b] using hs.symm)

/-- Second pair: finish layer 3 while retaining the first pair. -/
private theorem unred_pass2_l3b
    (s0 : State) (k : Nat) (f : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseUnredPtr + 1091))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 (4 * k))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz4 : Zmm32 s0 4 (fun j => fwdL2 f (64 * k + 32 + j)))
    (hz6 : Zmm32 s0 6 (fun j => fwdL2 f (64 * k + 48 + j))) :
    ∃ s1, ExecTo 11 s0 s1 (unredPass2L3bTrace k) ∧
      s1.rip = BitVec.ofNat 64 (baseUnredPtr + 1170) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m, m < 4 ∨ m = 5 ∨ m = 7 → s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 8 (fun j => fwdL3 f (64 * k + 32 + j)) ∧
      Zmm32 s1 4 (fun j => fwdL3 f (64 * k + 48 + j)) := by
  let p := 2 * k + 1
  let z4 : Nat → BitVec 32 := fun b => mlDsaZetaStd (16 + 2 * p + b)
  let z4b : Nat → BitVec 32 := fun b => mlDsaZetaBar (16 + 2 * p + b)
  let z5 : Nat → BitVec 32 := fun b => mlDsaZetaStd (32 + 4 * p + b)
  let z5b : Nat → BitVec 32 := fun b => mlDsaZetaBar (32 + 4 * p + b)
  let z6 : Nat → BitVec 32 := fun b => mlDsaZetaStd (64 + 8 * p + b)
  let z6b : Nat → BitVec 32 := fun b => mlDsaZetaBar (64 + 8 * p + b)
  let z7 : Nat → BitVec 32 := fun b => mlDsaZetaStd (128 + 16 * p + b)
  let z7b : Nat → BitVec 32 := fun b => mlDsaZetaBar (128 + 16 * p + b)
  obtain ⟨t158, ht158, hrip158, hm158, hr158, hk158, hz158_8, hz158_ne⟩ :=
    exec_evex_bcast_mem (addrVal := roBase + 2052 + 8 * k) (by decide) (by decide) hrip (fetch_windowUnredPtr 1091) decodeUnredPtr_158
      (eaNat_base_idx_scale0_disp s0 _ 0 0 (4 * k) (4 * k) 2099588 hr0 hr0 (by omega) |>.trans (by unfold roBase; omega))
      (by unfold roBase; omega) ((by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  have hZ8_zb : Zmm32 t158 8 (fun _ => mlDsaZetaBar (9 + 2 * k)) := by
    rw [Zmm32, hz158_8]
    have h := rodata_bcast32_zmm32 hro (off := 2032 + 4 * (5 + 2 * k)) (by unfold roLen; omega) (ro_zetas_bar_4_15 (5 + 2 * k) (by omega))
    simpa only [show 2032 + 4 * (5 + 2 * k) = 2052 + 8 * k by omega, show 4 + (5 + 2 * k) = 9 + 2 * k by omega, Nat.add_assoc] using h
  obtain ⟨t162, ht162, hrip162, hm162, hr162, hk162, hE188, hO188, hz162_ne⟩ :=
    exec_shoup_qhat4 (fzb := fun _ => mlDsaZetaBar (9 + 2 * k)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip158)
      (fetch_windowUnredPtr 1102) decodeUnredPtr_159 (fetch_windowUnredPtr 1108) decodeUnredPtr_160
      (fetch_windowUnredPtr 1115) decodeUnredPtr_161 (fetch_windowUnredPtr 1121) decodeUnredPtr_162
      (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hz6 (hz158_ne 6 (by decide))) hZ8_zb.toEven (fun _ _ => rfl)
  have hm162_eq : t162.mem = s0.mem := by rw [hm162, hm158]
  have hr162_eq : t162.regs = s0.regs := by rw [hr162, hr158]
  obtain ⟨t166, ht166, hrip166, hm166, hr166, hk166, hT166, hz166_ne⟩ :=
    exec_shoup_tail4_mem_interleaved (addrVal := roBase + 1028 + 8 * k) (fz := fun _ => mlDsaZetaStd (9 + 2 * k)) (fzb := fun _ => mlDsaZetaBar (9 + 2 * k))
      (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip162)
      (fetch_windowUnredPtr 1128) decodeUnredPtr_163 (fetch_windowUnredPtr 1139) decodeUnredPtr_164
      (fetch_windowUnredPtr 1146) decodeUnredPtr_165 (fetch_windowUnredPtr 1152) decodeUnredPtr_166
      (eaNat_base_idx_scale0_disp t162 _ 0 0 (4 * k) (4 * k) 2098564 (by rw [hr162_eq, hr0]) (by rw [hr162_eq, hr0]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inr rfl) (by rw [show (if 32 ≠ 0 then 32 / 8 else 64) = 4 from rfl]; unfold roBase; omega) (by rw [show (if 32 ≠ 0 then 32 / 8 else 64) = 4 from rfl, hm162_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (ExecEVEX.repl 32 512 (t162.mem.readLE _ 4)) 32 j = _; rw [hm162_eq]
          have h := rodata_bcast32_elem hro (off := 1008 + 4 * (5 + 2 * k)) (by unfold roLen; omega) (ro_zetas_std_4_15 (5 + 2 * k) (by omega)) j hj
          simpa only [show 1008 + 4 * (5 + 2 * k) = 1028 + 8 * k by omega, show 4 + (5 + 2 * k) = 9 + 2 * k by omega, Nat.add_assoc] using h)
      (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hz6 (by rw [hz162_ne 6 (by decide) (by decide) (by decide), hz158_ne 6 (by decide)])) hE188 hO188
      (by unfold ZmmHi32Mask; rw [hz162_ne 0 (by decide) (by decide) (by decide), hz158_ne 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (by rw [hz162_ne 1 (by decide) (by decide) (by decide), hz158_ne 1 (by decide)]))
  obtain ⟨t167, ht167, hrip167, hm167, hr167, hk167, hz167_8, hz167_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip166) (fetch_windowUnredPtr 1158) decodeUnredPtr_167 rfl
  obtain ⟨t168, ht168, hrip168, hm168, hr168, hk168, hz168_4, hz168_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip167) (fetch_windowUnredPtr 1164) decodeUnredPtr_168 rfl
  have hZ4_at166 : Zmm32 t166 4 (fun j => fwdL2 f (64 * k + 32 + j)) :=
    Zmm32.of_zmm_eq hz4 (by rw [hz166_ne 4 (by decide) (by decide) (by decide) (by decide), hz162_ne 4 (by decide) (by decide) (by decide), hz158_ne 4 (by decide)])
  have hL3_2 : Zmm32 t168 8 (fun j => fwdL3 f (64 * k + 32 + j)) := fun j hj => by
    rw [hz168_ne 8 (by decide), hz167_8, lane32_add _ _ _ _ _ hT166 hZ4_at166 j hj]; congr 1
    rw [BitVec.add_comm]; unfold fwdL3; dsimp only; rw [scalarFwdLayer_lo (by omega)]
    simp [show 64 * k + 32 + j + 16 = 64 * k + 48 + j by omega, show (64 * k + 32 + j) / 32 = 2 * k + 1 by omega, show 8 + (2 * k + 1) = 9 + 2 * k by omega]
  have hL3_3 : Zmm32 t168 4 (fun j => fwdL3 f (64 * k + 48 + j)) := fun j hj => by
    rw [hz168_4, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hZ4_at166 (hz167_ne 4 (by decide))) (Zmm32.of_zmm_eq hT166 (hz167_ne 6 (by decide))) j hj]; congr 1
    unfold fwdL3; dsimp only; rw [scalarFwdLayer_hi (by omega)]
    simp [show 64 * k + 48 + j - 16 = 64 * k + 32 + j by omega, show (64 * k + 48 + j) / 32 = 2 * k + 1 by omega, show 8 + (2 * k + 1) = 9 + 2 * k by omega]
  have hm168_eq : t168.mem = s0.mem := by rw [hm168, hm167, hm166, hm162_eq]
  have hr168_eq : t168.regs = s0.regs := by rw [hr168, hr167, hr166, hr162_eq]
  have hz168_keep : ∀ m, m < 4 ∨ m = 5 ∨ m = 7 → t168.zmm m = s0.zmm m := fun m hm => by
    rcases hm with h | rfl | rfl
    · rw [hz168_ne m (by omega), hz167_ne m (by omega), hz166_ne m (by omega) (by omega) (by omega) (by omega),
          hz162_ne m (by omega) (by omega) (by omega), hz158_ne m (by omega)]
    all_goals rw [hz168_ne _ (by decide), hz167_ne _ (by decide), hz166_ne _ (by decide) (by decide) (by decide) (by decide),
                  hz162_ne _ (by decide) (by decide) (by decide), hz158_ne _ (by decide)]
  refine ⟨t168, ?_, rip_norm hrip168, hm168_eq, hr168_eq, hz168_keep, hL3_2, hL3_3⟩
  simpa only [unredPass2L3bTrace, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc, show 32 / 8 = 4 from rfl, show (if 32 ≠ 0 then 4 else 64) = 4 from rfl] using
    ht158.trans ht162 |>.trans ht166 |>.trans ht167 |>.trans ht168

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- Second short pair: layers 4 and 5. -/
private theorem unred_pass2_short1_a
    (s0 : State) (k : Nat) (lo0 hi0 : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseUnredPtr + 1170))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hL3_2 : Zmm32 s0 8 lo0)
    (hL3_3 : Zmm32 s0 4 hi0) :
    ∃ s1, ExecTo 28 s0 s1 (unredPass2Short1ATrace k) ∧
      s1.rip = BitVec.ofNat 64 (baseUnredPtr + 1372) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m, m < 4 ∨ m = 5 ∨ m = 7 → s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 6 (fwdS5Lo (fun b => mlDsaZetaStd (32 + 4 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (32 + 4 * (2 * k + 1) + b))
        (fwdS4Lo (fun b => mlDsaZetaStd (16 + 2 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k + 1) + b)) lo0 hi0)
        (fwdS4Hi (fun b => mlDsaZetaStd (16 + 2 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k + 1) + b)) lo0 hi0)) ∧
      Zmm32 s1 4 (fwdS5Hi (fun b => mlDsaZetaStd (32 + 4 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (32 + 4 * (2 * k + 1) + b))
        (fwdS4Lo (fun b => mlDsaZetaStd (16 + 2 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k + 1) + b)) lo0 hi0)
        (fwdS4Hi (fun b => mlDsaZetaStd (16 + 2 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k + 1) + b)) lo0 hi0)) ∧
      Zmm32 s1 10 (fun j => mlDsaZetaBar (64 + 8 * (2 * k + 1) + fwdZ6Blk j)) ∧
      Zmm32 s1 11 (fun j => mlDsaZetaBar (128 + 16 * (2 * k + 1) + fwdZ7Blk j)) := by
  let p := 2 * k + 1
  let z4 : Nat → BitVec 32 := fun b => mlDsaZetaStd (16 + 2 * p + b)
  let z4b : Nat → BitVec 32 := fun b => mlDsaZetaBar (16 + 2 * p + b)
  let z5 : Nat → BitVec 32 := fun b => mlDsaZetaStd (32 + 4 * p + b)
  let z5b : Nat → BitVec 32 := fun b => mlDsaZetaBar (32 + 4 * p + b)
  let z6 : Nat → BitVec 32 := fun b => mlDsaZetaStd (64 + 8 * p + b)
  let z6b : Nat → BitVec 32 := fun b => mlDsaZetaBar (64 + 8 * p + b)
  let z7 : Nat → BitVec 32 := fun b => mlDsaZetaStd (128 + 16 * p + b)
  let z7b : Nat → BitVec 32 := fun b => mlDsaZetaBar (128 + 16 * p + b)
  let t168 := s0
  have hrip168 : t168.rip = BitVec.ofNat 64 (baseUnredPtr + 1164 + 6) := hrip
  have hm168_eq : t168.mem = s0.mem := rfl
  have hr168_eq : t168.regs = s0.regs := rfl
  have hz168_keep : ∀ m, m < 4 ∨ m = 5 ∨ m = 7 → t168.zmm m = s0.zmm m := fun _ _ => rfl
  obtain ⟨t169, ht169, hrip169, hm169, hr169, hk169, hz169_6, hz169_ne⟩ :=
    exec_evex_load64 (addrVal := roBase + 3616 + 128 * k) (by decide) (by decide) (rip_norm hrip168) (fetch_windowUnredPtr 1170) decodeUnredPtr_169
      (eaNat_base_disp t168 _ 1 (128 * k) 2101152 (by rw [hr168_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (fun h => by cases h) (by unfold roBase; omega) (by rw [hm168_eq]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  obtain ⟨t170, ht170, hrip170, hm170, hr170, hk170, hz170_9, hz170_ne⟩ :=
    exec_evex_load64 (addrVal := roBase + 4640 + 128 * k) (by decide) (by decide) (rip_norm hrip169) (fetch_windowUnredPtr 1180) decodeUnredPtr_170
      (eaNat_base_disp t169 _ 1 (128 * k) 2102176 (by rw [hr169, hr168_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (fun h => by cases h) (by unfold roBase; omega) (by rw [hm169, hm168_eq]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  obtain ⟨t171, ht171, hrip171, hm171, hr171, hk171, hz171_10, hz171_ne⟩ :=
    exec_evex_load64 (addrVal := roBase + 5664 + 128 * k) (by decide) (by decide) (rip_norm hrip170) (fetch_windowUnredPtr 1190) decodeUnredPtr_171
      (eaNat_base_disp t170 _ 1 (128 * k) 2103200 (by rw [hr170, hr169, hr168_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (fun h => by cases h) (by unfold roBase; omega) (by rw [hm170, hm169, hm168_eq]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  obtain ⟨t172, ht172, hrip172, hm172, hr172, hk172, hz172_11, hz172_ne⟩ :=
    exec_evex_load64 (addrVal := roBase + 6688 + 128 * k) (by decide) (by decide) (rip_norm hrip171) (fetch_windowUnredPtr 1200) decodeUnredPtr_172
      (eaNat_base_disp t171 _ 1 (128 * k) 2104224 (by rw [hr171, hr170, hr169, hr168_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (fun h => by cases h) (by unfold roBase; omega) (by rw [hm171, hm170, hm169, hm168_eq]; exact (by rw [Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega)))
  have hm172_eq : t172.mem = s0.mem := by rw [hm172, hm171, hm170, hm169, hm168_eq]
  have hr172_eq : t172.regs = s0.regs := by rw [hr172, hr171, hr170, hr169, hr168_eq]
  have hz172_keep : ∀ m, m < 4 ∨ m = 5 ∨ m = 7 → t172.zmm m = s0.zmm m := fun m hm => by
    rw [hz172_ne m (by omega), hz171_ne m (by omega), hz170_ne m (by omega), hz169_ne m (by omega), hz168_keep m hm]
  have hZB4 : Zmm32 t172 6 (fun j => z4b (fwdZ4Blk j)) := by
    rw [Zmm32, hz172_ne 6 (by decide), hz171_ne 6 (by decide), hz170_ne 6 (by decide), hz169_6, hm168_eq]
    have h := rodata_load64_zmm32 hro (off := 3552 + 64 * p) (by unfold roLen; omega) (ro_fwd_z4q p (by omega))
    simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 3552 + 64 * (2 * k + 1) = 3616 + 128 * k by omega, Nat.add_assoc] using h
  have hZB5 : Zmm32 t172 9 (fun j => z5b (fwdZ5Blk j)) := by
    rw [Zmm32, hz172_ne 9 (by decide), hz171_ne 9 (by decide), hz170_9, hm169, hm168_eq]
    have h := rodata_load64_zmm32 hro (off := 4576 + 64 * p) (by unfold roLen; omega) (ro_fwd_z5q p (by omega))
    simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 4576 + 64 * (2 * k + 1) = 4640 + 128 * k by omega, Nat.add_assoc] using h
  have hZB6 : Zmm32 t172 10 (fun j => z6b (fwdZ6Blk j)) := by
    rw [Zmm32, hz172_ne 10 (by decide), hz171_10, hm170, hm169, hm168_eq]
    have h := rodata_load64_zmm32 hro (off := 5600 + 64 * p) (by unfold roLen; omega) (ro_fwd_z6q p (by omega))
    simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 5600 + 64 * (2 * k + 1) = 5664 + 128 * k by omega, Nat.add_assoc] using h
  have hZB7 : Zmm32 t172 11 (fun j => z7b (fwdZ7Blk j)) := by
    rw [Zmm32, hz172_11, hm171, hm170, hm169, hm168_eq]
    have h := rodata_load64_zmm32 hro (off := 6624 + 64 * p) (by unfold roLen; omega) (ro_fwd_z7q p (by omega))
    simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 6624 + 64 * (2 * k + 1) = 6688 + 128 * k by omega, Nat.add_assoc] using h
  let a4 := insert256_1_32F lo0 hi0
  let b4 := shuf128_32F 238 lo0 hi0
  let t4 : Nat → BitVec 32 := fun j => shoupMul (b4 j) (z4 (fwdZ4Blk j)) (z4b (fwdZ4Blk j))
  let lo4 := fwdS4Lo z4 z4b lo0 hi0
  let hi4 := fwdS4Hi z4 z4b lo0 hi0
  obtain ⟨t173, ht173, hrip173, hm173, hr173, hk173, hz173_12, hz173_ne⟩ :=
    exec_evex_insert256_1 (by decide) (by decide) (rip_norm hrip172) (fetch_windowUnredPtr 1210) decodeUnredPtr_173
  obtain ⟨t174, ht174, hrip174, hm174, hr174, hk174, hz174_4, hz174_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip173) (fetch_windowUnredPtr 1217) decodeUnredPtr_174 rfl
  have hL3_2_at172 : Zmm32 t172 8 lo0 := Zmm32.of_zmm_eq hL3_2 (by rw [hz172_ne 8 (by decide), hz171_ne 8 (by decide), hz170_ne 8 (by decide), hz169_ne 8 (by decide)])
  have hL3_3_at172 : Zmm32 t172 4 hi0 := Zmm32.of_zmm_eq hL3_3 (by rw [hz172_ne 4 (by decide), hz171_ne 4 (by decide), hz170_ne 4 (by decide), hz169_ne 4 (by decide)])
  have hA4 : Zmm32 t174 12 a4 := fun j hj => by rw [hz174_ne 12 (by decide), hz173_12]; exact lane32_insert256_1 _ _ lo0 hi0 hL3_2_at172 hL3_3_at172 j hj
  have hB4 : Zmm32 t174 4 b4 := fun j hj => by rw [hz174_4]; exact lane32_shuf128 238 _ _ _ _ _ _ (Zmm32.of_zmm_eq hL3_2_at172 (hz173_ne 8 (by decide))) (Zmm32.of_zmm_eq hL3_3_at172 (hz173_ne 4 (by decide))) j hj
  obtain ⟨t179, ht179, hrip179, hm179, hr179, hk179, hQ4, hz179_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun j => z4b (fwdZ4Blk j)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip174)
      (fetch_windowUnredPtr 1224) decodeUnredPtr_175 (fetch_windowUnredPtr 1230) decodeUnredPtr_176
      (fetch_windowUnredPtr 1237) decodeUnredPtr_177 (fetch_windowUnredPtr 1243) decodeUnredPtr_178
      (fetch_windowUnredPtr 1250) decodeUnredPtr_179
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB4 (Zmm32.of_zmm_eq hZB4 (by rw [hz174_ne 6 (by decide), hz173_ne 6 (by decide)])).toEven
      (fun j _ => congrArg z4b (fwdZ4Blk_pair j))
      (by unfold ZmmHi32Mask; rw [hz174_ne 0 (by decide), hz173_ne 0 (by decide), hz172_keep 0 (by omega)]; exact hz0)
  have hm179_eq : t179.mem = s0.mem := by rw [hm179, hm174, hm173, hm172_eq]
  have hr179_eq : t179.regs = s0.regs := by rw [hr179, hr174, hr173, hr172_eq]
  obtain ⟨t182, ht182, hrip182, hm182, hr182, hk182, hT4, hz182_ne⟩ :=
    exec_shoup_tail3_mem (addrVal := roBase + 3104 + 128 * k) (fz := fun j => z4 (fwdZ4Blk j)) (fzb := fun j => z4b (fwdZ4Blk j))
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip179)
      (fetch_windowUnredPtr 1257) decodeUnredPtr_180 (fetch_windowUnredPtr 1267) decodeUnredPtr_181
      (fetch_windowUnredPtr 1273) decodeUnredPtr_182
      (eaNat_base_disp t179 _ 1 (128 * k) 2100640 (by rw [hr179_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inl rfl) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl]; unfold roBase; omega) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl, hm179_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (t179.mem.readLE _ 64) 32 j = _; rw [hm179_eq]; have h := rodata_load64_elem hro (off := 3040 + 64 * p) (by unfold roLen; omega) (ro_fwd_z4 p (by omega)) j hj
          simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 3040 + 64 * (2 * k + 1) = 3104 + 128 * k by omega, Nat.add_assoc] using h)
      (Or.inr ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hB4 (hz179_ne 4 (by decide) (by decide) (by decide))) hQ4
      (Zmm32.of_zmm_eq hz1 (by rw [hz179_ne 1 (by decide) (by decide) (by decide), hz174_ne 1 (by decide), hz173_ne 1 (by decide), hz172_keep 1 (by omega)]))
  obtain ⟨t183, ht183, hrip183, hm183, hr183, hk183, hz183_6, hz183_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip182) (fetch_windowUnredPtr 1279) decodeUnredPtr_183 rfl
  obtain ⟨t184, ht184, hrip184, hm184, hr184, hk184, hz184_4, hz184_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip183) (fetch_windowUnredPtr 1285) decodeUnredPtr_184 rfl
  have hA4_at182 : Zmm32 t182 12 a4 := Zmm32.of_zmm_eq hA4 (by rw [hz182_ne 12 (by decide) (by decide) (by decide), hz179_ne 12 (by decide) (by decide) (by decide)])
  have hLo4 : Zmm32 t184 6 lo4 := fun j hj => by
    rw [hz184_ne 6 (by decide), hz183_6, lane32_add _ _ _ _ _ hT4 hA4_at182 j hj]; congr 1; exact BitVec.add_comm _ _
  have hHi4 : Zmm32 t184 4 hi4 := fun j hj => by
    rw [hz184_4, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hA4_at182 (hz183_ne 12 (by decide))) (Zmm32.of_zmm_eq hT4 (hz183_ne 4 (by decide))) j hj]; rfl
  have hz184_keep : ∀ m, m < 4 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 10 ∨ m = 11 → t184.zmm m = t172.zmm m := fun m hm => by
    rcases hm with h | rfl | rfl | rfl | rfl | rfl
    · rw [hz184_ne m (by omega), hz183_ne m (by omega), hz182_ne m (by omega) (by omega) (by omega),
          hz179_ne m (by omega) (by omega) (by omega), hz174_ne m (by omega), hz173_ne m (by omega)]
    all_goals rw [hz184_ne _ (by decide), hz183_ne _ (by decide), hz182_ne _ (by decide) (by decide) (by decide),
                  hz179_ne _ (by decide) (by decide) (by decide), hz174_ne _ (by decide), hz173_ne _ (by decide)]
  have hm184_eq : t184.mem = s0.mem := by rw [hm184, hm183, hm182, hm179_eq]
  have hr184_eq : t184.regs = s0.regs := by rw [hr184, hr183, hr182, hr179_eq]
  let a5 := shuf128_32F 136 lo4 hi4
  let b5 := shuf128_32F 221 lo4 hi4
  let t5 : Nat → BitVec 32 := fun j => shoupMul (b5 j) (z5 (fwdZ5Blk j)) (z5b (fwdZ5Blk j))
  let lo5 := fwdS5Lo z5 z5b lo4 hi4
  let hi5 := fwdS5Hi z5 z5b lo4 hi4
  obtain ⟨t185, ht185, hrip185, hm185, hr185, hk185, hz185_8, hz185_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip184) (fetch_windowUnredPtr 1291) decodeUnredPtr_185 rfl
  obtain ⟨t186, ht186, hrip186, hm186, hr186, hk186, hz186_4, hz186_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip185) (fetch_windowUnredPtr 1298) decodeUnredPtr_186 rfl
  have hA5 : Zmm32 t186 8 a5 := fun j hj => by rw [hz186_ne 8 (by decide), hz185_8]; exact lane32_shuf128 136 _ _ _ _ _ _ hLo4 hHi4 j hj
  have hB5 : Zmm32 t186 4 b5 := fun j hj => by rw [hz186_4]; exact lane32_shuf128 221 _ _ _ _ _ _ (Zmm32.of_zmm_eq hLo4 (hz185_ne 6 (by decide))) (Zmm32.of_zmm_eq hHi4 (hz185_ne 4 (by decide))) j hj
  obtain ⟨t191, ht191, hrip191, hm191, hr191, hk191, hQ5, hz191_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun j => z5b (fwdZ5Blk j)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip186)
      (fetch_windowUnredPtr 1305) decodeUnredPtr_187 (fetch_windowUnredPtr 1311) decodeUnredPtr_188
      (fetch_windowUnredPtr 1318) decodeUnredPtr_189 (fetch_windowUnredPtr 1324) decodeUnredPtr_190
      (fetch_windowUnredPtr 1331) decodeUnredPtr_191
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB5 (Zmm32.of_zmm_eq hZB5 (by rw [hz186_ne 9 (by decide), hz185_ne 9 (by decide), hz184_keep 9 (by omega)])).toEven
      (fun j hj => by congr 1; unfold fwdZ5Blk; rw [show (2 * j + 1) / 4 = 2 * j / 4 by omega])
      (by unfold ZmmHi32Mask; rw [hz186_ne 0 (by decide), hz185_ne 0 (by decide), hz184_keep 0 (by omega), hz172_keep 0 (by omega)]; exact hz0)
  have hm191_eq : t191.mem = s0.mem := by rw [hm191, hm186, hm185, hm184_eq]
  have hr191_eq : t191.regs = s0.regs := by rw [hr191, hr186, hr185, hr184_eq]
  obtain ⟨t194, ht194, hrip194, hm194, hr194, hk194, hT5, hz194_ne⟩ :=
    exec_shoup_tail3_mem (addrVal := roBase + 4128 + 128 * k) (fz := fun j => z5 (fwdZ5Blk j)) (fzb := fun j => z5b (fwdZ5Blk j))
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip191)
      (fetch_windowUnredPtr 1338) decodeUnredPtr_192 (fetch_windowUnredPtr 1348) decodeUnredPtr_193
      (fetch_windowUnredPtr 1354) decodeUnredPtr_194
      (eaNat_base_disp t191 _ 1 (128 * k) 2101664 (by rw [hr191_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inl rfl) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl]; unfold roBase; omega) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl, hm191_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (t191.mem.readLE _ 64) 32 j = _; rw [hm191_eq]; have h := rodata_load64_elem hro (off := 4064 + 64 * p) (by unfold roLen; omega) (ro_fwd_z5 p (by omega)) j hj
          simpa only [p, z4, z4b, z5, z5b, z6, z6b, z7, z7b, show 4064 + 64 * (2 * k + 1) = 4128 + 128 * k by omega, Nat.add_assoc] using h)
      (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hB5 (hz191_ne 4 (by decide) (by decide) (by decide))) hQ5
      (Zmm32.of_zmm_eq hz1 (by rw [hz191_ne 1 (by decide) (by decide) (by decide), hz186_ne 1 (by decide), hz185_ne 1 (by decide), hz184_keep 1 (by omega), hz172_keep 1 (by omega)]))
  obtain ⟨t195, ht195, hrip195, hm195, hr195, hk195, hz195_6, hz195_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip194) (fetch_windowUnredPtr 1360) decodeUnredPtr_195 rfl
  obtain ⟨t196, ht196, hrip196, hm196, hr196, hk196, hz196_4, hz196_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip195) (fetch_windowUnredPtr 1366) decodeUnredPtr_196 rfl
  have hA5_at194 : Zmm32 t194 8 a5 := Zmm32.of_zmm_eq hA5 (by rw [hz194_ne 8 (by decide) (by decide) (by decide), hz191_ne 8 (by decide) (by decide) (by decide)])
  have hLo5 : Zmm32 t196 6 lo5 := fun j hj => by
    rw [hz196_ne 6 (by decide), hz195_6, lane32_add _ _ _ _ _ hT5 hA5_at194 j hj]; congr 1; exact BitVec.add_comm _ _
  have hHi5 : Zmm32 t196 4 hi5 := fun j hj => by
    rw [hz196_4, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hA5_at194 (hz195_ne 8 (by decide))) (Zmm32.of_zmm_eq hT5 (hz195_ne 4 (by decide))) j hj]; rfl
  have hz196_keep : ∀ m, m < 4 ∨ m = 5 ∨ m = 7 ∨ m = 10 ∨ m = 11 → t196.zmm m = t172.zmm m := fun m hm => by
    rcases hm with h | rfl | rfl | rfl | rfl
    · rw [hz196_ne m (by omega), hz195_ne m (by omega), hz194_ne m (by omega) (by omega) (by omega),
          hz191_ne m (by omega) (by omega) (by omega), hz186_ne m (by omega), hz185_ne m (by omega), hz184_keep m (Or.inl h)]
    all_goals rw [hz196_ne _ (by decide), hz195_ne _ (by decide), hz194_ne _ (by decide) (by decide) (by decide),
                  hz191_ne _ (by decide) (by decide) (by decide), hz186_ne _ (by decide), hz185_ne _ (by decide), hz184_keep _ (by decide)]
  have hm196_eq : t196.mem = s0.mem := by rw [hm196, hm195, hm194, hm191_eq]
  have hr196_eq : t196.regs = s0.regs := by rw [hr196, hr195, hr194, hr191_eq]
  refine ⟨t196, ?_, rip_norm hrip196, hm196_eq, hr196_eq, ?_, hLo5, hHi5,
    Zmm32.of_zmm_eq hZB6 (hz196_keep 10 (by omega)),
    Zmm32.of_zmm_eq hZB7 (hz196_keep 11 (by omega))⟩
  · simpa only [unredPass2Short1ATrace, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc, show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl] using
      ht169.trans ht170 |>.trans ht171 |>.trans ht172 |>.trans ht173 |>.trans ht174 |>.trans ht179
      |>.trans ht182 |>.trans ht183 |>.trans ht184 |>.trans ht185 |>.trans ht186 |>.trans ht191
      |>.trans ht194 |>.trans ht195 |>.trans ht196
  · intro m hm; rw [hz196_keep m (by omega), hz172_keep m hm]

private theorem unred_pass2_l3b_short1_a
    (s0 : State) (k : Nat) (f : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseUnredPtr + 1091))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 (4 * k))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz4 : Zmm32 s0 4 (fun j => fwdL2 f (64 * k + 32 + j)))
    (hz6 : Zmm32 s0 6 (fun j => fwdL2 f (64 * k + 48 + j))) :
    ∃ s1, ExecTo 39 s0 s1 (unredPass2L3bShort1ATrace k) ∧
      s1.rip = BitVec.ofNat 64 (baseUnredPtr + 1372) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m, m < 4 ∨ m = 5 ∨ m = 7 → s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 6 (fwdS5Lo (fun b => mlDsaZetaStd (32 + 4 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (32 + 4 * (2 * k + 1) + b))
        (fwdS4Lo (fun b => mlDsaZetaStd (16 + 2 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k + 1) + b)) (fun j => fwdL3 f (64 * k + 32 + j)) (fun j => fwdL3 f (64 * k + 32 + (16 + j))))
        (fwdS4Hi (fun b => mlDsaZetaStd (16 + 2 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k + 1) + b)) (fun j => fwdL3 f (64 * k + 32 + j)) (fun j => fwdL3 f (64 * k + 32 + (16 + j))))) ∧
      Zmm32 s1 4 (fwdS5Hi (fun b => mlDsaZetaStd (32 + 4 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (32 + 4 * (2 * k + 1) + b))
        (fwdS4Lo (fun b => mlDsaZetaStd (16 + 2 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k + 1) + b)) (fun j => fwdL3 f (64 * k + 32 + j)) (fun j => fwdL3 f (64 * k + 32 + (16 + j))))
        (fwdS4Hi (fun b => mlDsaZetaStd (16 + 2 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (16 + 2 * (2 * k + 1) + b)) (fun j => fwdL3 f (64 * k + 32 + j)) (fun j => fwdL3 f (64 * k + 32 + (16 + j))))) ∧
      Zmm32 s1 10 (fun j => mlDsaZetaBar (64 + 8 * (2 * k + 1) + fwdZ6Blk j)) ∧
      Zmm32 s1 11 (fun j => mlDsaZetaBar (128 + 16 * (2 * k + 1) + fwdZ7Blk j)) := by
  obtain ⟨sM, htL, hripM, hmM, hrM, hzM, hL3_2, hL3_3⟩ :=
    unred_pass2_l3b s0 k f hk hrip hr0 hro hz0 hz1 hz4 hz6
  obtain ⟨s1, htS, hrip1, hm1, hr1', hz1', hLo5, hHi5, hZB6, hZB7⟩ :=
    unred_pass2_short1_a sM k (fun j => fwdL3 f (64 * k + 32 + j)) (fun j => fwdL3 f (64 * k + 32 + (16 + j))) hk hripM
      (by rw [hrM, hr1]) (by rw [hmM]; exact hro)
      (by unfold ZmmHi32Mask; rw [hzM 0 (by omega)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (hzM 1 (by omega)))
      hL3_2 (fun j hj => by simpa only [show 64 * k + 32 + (16 + j) = 64 * k + 48 + j by omega] using hL3_3 j hj)
  exact ⟨s1, htL.trans htS, hrip1, hm1.trans hmM, hr1'.trans hrM, fun m hm => (hz1' m hm).trans (hzM m hm), hLo5, hHi5, hZB6, hZB7⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
/-- Second short pair: layers 6 and 7, unshuffle into ZMM8 and ZMM6. -/
private theorem unred_pass2_l3b_short1_b
    (s0 : State) (k : Nat) (lo5 hi5 : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseUnredPtr + 1372))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz2 : Zmm32 s0 2 fwdPermt2dLo)
    (hz3 : Zmm32 s0 3 fwdPermt2dHi)
    (hLo5 : Zmm32 s0 6 lo5)
    (hHi5 : Zmm32 s0 4 hi5)
    (hZB6 : Zmm32 s0 10 (fun j => mlDsaZetaBar (64 + 8 * (2 * k + 1) + fwdZ6Blk j)))
    (hZB7 : Zmm32 s0 11 (fun j => mlDsaZetaBar (128 + 16 * (2 * k + 1) + fwdZ7Blk j))) :
    ∃ s1, ExecTo 28 s0 s1 (unredPass2L3bShort1BTrace k) ∧
      s1.rip = BitVec.ofNat 64 (baseUnredPtr + 1557) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m, m < 4 ∨ m = 5 ∨ m = 7 → s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 8 (fun j => permt2d_32F fwdPermt2dLo
        (fwdS7Lo (fun b => mlDsaZetaStd (128 + 16 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (128 + 16 * (2 * k + 1) + b))
          (fwdS6Lo (fun b => mlDsaZetaStd (64 + 8 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k + 1) + b)) lo5 hi5)
          (fwdS6Hi (fun b => mlDsaZetaStd (64 + 8 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k + 1) + b)) lo5 hi5))
        (fwdS7Hi (fun b => mlDsaZetaStd (128 + 16 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (128 + 16 * (2 * k + 1) + b))
          (fwdS6Lo (fun b => mlDsaZetaStd (64 + 8 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k + 1) + b)) lo5 hi5)
          (fwdS6Hi (fun b => mlDsaZetaStd (64 + 8 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k + 1) + b)) lo5 hi5)) j) ∧
      Zmm32 s1 6 (fun j => permt2d_32F fwdPermt2dHi
        (fwdS7Lo (fun b => mlDsaZetaStd (128 + 16 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (128 + 16 * (2 * k + 1) + b))
          (fwdS6Lo (fun b => mlDsaZetaStd (64 + 8 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k + 1) + b)) lo5 hi5)
          (fwdS6Hi (fun b => mlDsaZetaStd (64 + 8 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k + 1) + b)) lo5 hi5))
        (fwdS7Hi (fun b => mlDsaZetaStd (128 + 16 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (128 + 16 * (2 * k + 1) + b))
          (fwdS6Lo (fun b => mlDsaZetaStd (64 + 8 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k + 1) + b)) lo5 hi5)
          (fwdS6Hi (fun b => mlDsaZetaStd (64 + 8 * (2 * k + 1) + b)) (fun b => mlDsaZetaBar (64 + 8 * (2 * k + 1) + b)) lo5 hi5)) j) := by
  let p := 2 * k + 1
  let z6 : Nat → BitVec 32 := fun b => mlDsaZetaStd (64 + 8 * p + b)
  let z6b : Nat → BitVec 32 := fun b => mlDsaZetaBar (64 + 8 * p + b)
  let z7 : Nat → BitVec 32 := fun b => mlDsaZetaStd (128 + 16 * p + b)
  let z7b : Nat → BitVec 32 := fun b => mlDsaZetaBar (128 + 16 * p + b)
  let t196 := s0
  let t172 := s0
  have hrip196 : t196.rip = BitVec.ofNat 64 (baseUnredPtr + 1366 + 6) := hrip
  have hm196_eq : t196.mem = s0.mem := rfl
  have hr196_eq : t196.regs = s0.regs := rfl
  have hz196_keep : ∀ m, m < 4 ∨ m = 5 ∨ m = 7 ∨ m = 10 ∨ m = 11 → t196.zmm m = t172.zmm m := fun _ _ => rfl
  have hz172_keep : ∀ m, m < 4 ∨ m = 5 ∨ m = 7 → t172.zmm m = s0.zmm m := fun _ _ => rfl
  let a6 := unpckl64_32F lo5 hi5
  let b6 := unpckh64_32F lo5 hi5
  let t6 : Nat → BitVec 32 := fun j => shoupMul (b6 j) (z6 (fwdZ6Blk j)) (z6b (fwdZ6Blk j))
  let lo6 := fwdS6Lo z6 z6b lo5 hi5
  let hi6 := fwdS6Hi z6 z6b lo5 hi5
  obtain ⟨t197, ht197, hrip197, hm197, hr197, hk197, hz197_8, hz197_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip196) (fetch_windowUnredPtr 1372) decodeUnredPtr_197 rfl
  obtain ⟨t198, ht198, hrip198, hm198, hr198, hk198, hz198_4, hz198_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip197) (fetch_windowUnredPtr 1378) decodeUnredPtr_198 rfl
  have hA6 : Zmm32 t198 8 a6 := fun j hj => by rw [hz198_ne 8 (by decide), hz197_8]; exact lane32_unpckl64 _ _ _ _ _ hLo5 hHi5 j hj
  have hB6 : Zmm32 t198 4 b6 := fun j hj => by rw [hz198_4]; exact lane32_unpckh64 _ _ _ _ _ (Zmm32.of_zmm_eq hLo5 (hz197_ne 6 (by decide))) (Zmm32.of_zmm_eq hHi5 (hz197_ne 4 (by decide))) j hj
  obtain ⟨t203, ht203, hrip203, hm203, hr203, hk203, hQ6, hz203_ne⟩ :=
    exec_shoup_qhat5 (fzb := fun j => z6b (fwdZ6Blk j)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip198)
      (fetch_windowUnredPtr 1384) decodeUnredPtr_199 (fetch_windowUnredPtr 1390) decodeUnredPtr_200
      (fetch_windowUnredPtr 1397) decodeUnredPtr_201 (fetch_windowUnredPtr 1403) decodeUnredPtr_202
      (fetch_windowUnredPtr 1410) decodeUnredPtr_203
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB6 (Zmm32.of_zmm_eq hZB6 (by rw [hz198_ne 10 (by decide), hz197_ne 10 (by decide), hz196_keep 10 (by omega)])).toEven
      (fun j hj => by congr 1; unfold fwdZ6Blk; rw [show (2 * j + 1) / 2 = 2 * j / 2 by omega])
      (by unfold ZmmHi32Mask; rw [hz198_ne 0 (by decide), hz197_ne 0 (by decide), hz196_keep 0 (by omega), hz172_keep 0 (by omega)]; exact hz0)
  have hm203_eq : t203.mem = s0.mem := by rw [hm203, hm198, hm197, hm196_eq]
  have hr203_eq : t203.regs = s0.regs := by rw [hr203, hr198, hr197, hr196_eq]
  obtain ⟨t206, ht206, hrip206, hm206, hr206, hk206, hT6, hz206_ne⟩ :=
    exec_shoup_tail3_mem (addrVal := roBase + 5152 + 128 * k) (fz := fun j => z6 (fwdZ6Blk j)) (fzb := fun j => z6b (fwdZ6Blk j))
      (by decide) (by decide) (by decide) (by decide) (rip_norm hrip203)
      (fetch_windowUnredPtr 1417) decodeUnredPtr_204 (fetch_windowUnredPtr 1427) decodeUnredPtr_205
      (fetch_windowUnredPtr 1433) decodeUnredPtr_206
      (eaNat_base_disp t203 _ 1 (128 * k) 2102688 (by rw [hr203_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inl rfl) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl]; unfold roBase; omega) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl, hm203_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (t203.mem.readLE _ 64) 32 j = _; rw [hm203_eq]; have h := rodata_load64_elem hro (off := 5088 + 64 * p) (by unfold roLen; omega) (ro_fwd_z6 p (by omega)) j hj
          simpa only [p, z6, z6b, z7, z7b, show 5088 + 64 * (2 * k + 1) = 5152 + 128 * k by omega, Nat.add_assoc] using h)
      (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hB6 (hz203_ne 4 (by decide) (by decide) (by decide))) hQ6
      (Zmm32.of_zmm_eq hz1 (by rw [hz203_ne 1 (by decide) (by decide) (by decide), hz198_ne 1 (by decide), hz197_ne 1 (by decide), hz196_keep 1 (by omega), hz172_keep 1 (by omega)]))
  obtain ⟨t207, ht207, hrip207, hm207, hr207, hk207, hz207_6, hz207_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip206) (fetch_windowUnredPtr 1439) decodeUnredPtr_207 rfl
  obtain ⟨t208, ht208, hrip208, hm208, hr208, hk208, hz208_4, hz208_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip207) (fetch_windowUnredPtr 1445) decodeUnredPtr_208 rfl
  have hA6_at206 : Zmm32 t206 8 a6 := Zmm32.of_zmm_eq hA6 (by rw [hz206_ne 8 (by decide) (by decide) (by decide), hz203_ne 8 (by decide) (by decide) (by decide)])
  have hLo6 : Zmm32 t208 6 lo6 := fun j hj => by
    rw [hz208_ne 6 (by decide), hz207_6, lane32_add _ _ _ _ _ hT6 hA6_at206 j hj]; congr 1; exact BitVec.add_comm _ _
  have hHi6 : Zmm32 t208 4 hi6 := fun j hj => by
    rw [hz208_4, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hA6_at206 (hz207_ne 8 (by decide))) (Zmm32.of_zmm_eq hT6 (hz207_ne 4 (by decide))) j hj]; rfl
  have hz208_keep : ∀ m, m < 4 ∨ m = 5 ∨ m = 7 ∨ m = 11 → t208.zmm m = t172.zmm m := fun m hm => by
    rcases hm with h | rfl | rfl | rfl
    · rw [hz208_ne m (by omega), hz207_ne m (by omega), hz206_ne m (by omega) (by omega) (by omega),
          hz203_ne m (by omega) (by omega) (by omega), hz198_ne m (by omega), hz197_ne m (by omega), hz196_keep m (Or.inl h)]
    all_goals rw [hz208_ne _ (by decide), hz207_ne _ (by decide), hz206_ne _ (by decide) (by decide) (by decide),
                  hz203_ne _ (by decide) (by decide) (by decide), hz198_ne _ (by decide), hz197_ne _ (by decide), hz196_keep _ (by decide)]
  have hm208_eq : t208.mem = s0.mem := by rw [hm208, hm207, hm206, hm203_eq]
  have hr208_eq : t208.regs = s0.regs := by rw [hr208, hr207, hr206, hr203_eq]
  let a7 := shufps_32F 136 lo6 hi6
  let b7 := shufps_32F 221 lo6 hi6
  let t7 : Nat → BitVec 32 := fun j => shoupMul (b7 j) (z7 (fwdZ7Blk j)) (z7b (fwdZ7Blk j))
  let lo7 := fwdS7Lo z7 z7b lo6 hi6
  let hi7 := fwdS7Hi z7 z7b lo6 hi6
  obtain ⟨t209, ht209, hrip209, hm209, hr209, hk209, hz209_8, hz209_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip208) (fetch_windowUnredPtr 1451) decodeUnredPtr_209 rfl
  have hB7 : Zmm32 t209 8 b7 := fun j hj => by rw [hz209_8]; exact lane32_shufps 221 _ _ _ _ _ hLo6 hHi6 j hj
  obtain ⟨t214, ht214, hrip214, hm214, hr214, hk214, hE240, hO240, hz214_ne⟩ :=
    exec_shoup_qhat5_vec (fzb := fun j => z7b (fwdZ7Blk j)) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (rip_norm hrip209)
      (fetch_windowUnredPtr 1458) decodeUnredPtr_210 (fetch_windowUnredPtr 1464) decodeUnredPtr_211
      (fetch_windowUnredPtr 1471) decodeUnredPtr_212 (fetch_windowUnredPtr 1478) decodeUnredPtr_213
      (fetch_windowUnredPtr 1484) decodeUnredPtr_214
      (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide)
      hB7 (Zmm32.of_zmm_eq hZB7 (by rw [hz209_ne 11 (by decide), hz208_keep 11 (by omega)]))
  have hm214_eq : t214.mem = s0.mem := by rw [hm214, hm209, hm208_eq]
  have hr214_eq : t214.regs = s0.regs := by rw [hr214, hr209, hr208_eq]
  obtain ⟨t218, ht218, hrip218, hm218, hr218, hk218, hT7, hz218_ne⟩ :=
    exec_shoup_tail4_mem_interleaved (addrVal := roBase + 6176 + 128 * k) (fz := fun j => z7 (fwdZ7Blk j)) (fzb := fun j => z7b (fwdZ7Blk j))
      (by decide) (by decide) (by decide) (by decide) (by decide) (rip_norm hrip214)
      (fetch_windowUnredPtr 1491) decodeUnredPtr_215 (fetch_windowUnredPtr 1501) decodeUnredPtr_216
      (fetch_windowUnredPtr 1508) decodeUnredPtr_217 (fetch_windowUnredPtr 1514) decodeUnredPtr_218
      (eaNat_base_disp t214 _ 1 (128 * k) 2103712 (by rw [hr214_eq, hr1]) (by omega) |>.trans (by unfold roBase; omega))
      (Or.inl rfl) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl]; unfold roBase; omega) (by rw [show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl, hm214_eq, Nat.add_assoc]; exact hro.accessible (by unfold roLen; omega))
      (by intro j hj; change elem (t214.mem.readLE _ 64) 32 j = _; rw [hm214_eq]; have h := rodata_load64_elem hro (off := 6112 + 64 * p) (by unfold roLen; omega) (ro_fwd_z7 p (by omega)) j hj
          simpa only [p, z6, z6b, z7, z7b, show 6112 + 64 * (2 * k + 1) = 6176 + 128 * k by omega, Nat.add_assoc] using h)
      (Or.inl ⟨rfl, rfl⟩) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (Zmm32.of_zmm_eq hB7 (hz214_ne 8 (by decide) (by decide) (by decide) (by decide))) hE240 hO240
      (by unfold ZmmHi32Mask; rw [hz214_ne 0 (by decide) (by decide) (by decide) (by decide), hz209_ne 0 (by decide), hz208_keep 0 (by omega), hz172_keep 0 (by omega)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (by rw [hz214_ne 1 (by decide) (by decide) (by decide) (by decide), hz209_ne 1 (by decide), hz208_keep 1 (by omega), hz172_keep 1 (by omega)]))
  obtain ⟨t219, ht219, hrip219, hm219, hr219, hk219, hz219_4, hz219_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip218) (fetch_windowUnredPtr 1520) decodeUnredPtr_219 rfl
  obtain ⟨t220, ht220, hrip220, hm220, hr220, hk220, hz220_6, hz220_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip219) (fetch_windowUnredPtr 1527) decodeUnredPtr_220 rfl
  obtain ⟨t221, ht221, hrip221, hm221, hr221, hk221, hz221_4, hz221_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip220) (fetch_windowUnredPtr 1533) decodeUnredPtr_221 rfl
  have hA7 : Zmm32 t219 4 a7 := fun j hj => by
    rw [hz219_4]; exact lane32_shufps 136 _ _ _ _ _
      (Zmm32.of_zmm_eq hLo6 (by rw [hz218_ne 6 (by decide) (by decide) (by decide) (by decide), hz214_ne 6 (by decide) (by decide) (by decide) (by decide), hz209_ne 6 (by decide)]))
      (Zmm32.of_zmm_eq hHi6 (by rw [hz218_ne 4 (by decide) (by decide) (by decide) (by decide), hz214_ne 4 (by decide) (by decide) (by decide) (by decide), hz209_ne 4 (by decide)])) j hj
  have hLo7 : Zmm32 t221 6 lo7 := fun j hj => by
    rw [hz221_ne 6 (by decide), hz220_6, lane32_add _ _ _ _ _ (Zmm32.of_zmm_eq hT7 (hz219_ne 8 (by decide))) hA7 j hj]; congr 1; exact BitVec.add_comm _ _
  have hHi7 : Zmm32 t221 4 hi7 := fun j hj => by
    rw [hz221_4, lane32_sub _ _ _ _ _ (Zmm32.of_zmm_eq hA7 (hz220_ne 4 (by decide))) (Zmm32.of_zmm_eq hT7 (by rw [hz220_ne 8 (by decide), hz219_ne 8 (by decide)])) j hj]; rfl
  obtain ⟨t222, ht222, hrip222, hm222, hr222, hk222, hz222_8, hz222_ne⟩ :=
    exec_evex_mov_rr (by decide) (by decide) (rip_norm hrip221) (fetch_windowUnredPtr 1539) decodeUnredPtr_222
  obtain ⟨t223, ht223, hrip223, hm223, hr223, hk223, hz223_8, hz223_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip222) (fetch_windowUnredPtr 1545) decodeUnredPtr_223 rfl
  obtain ⟨t224, ht224, hrip224, hm224, hr224, hk224, hz224_6, hz224_ne⟩ :=
    exec_evex_op_rr (by decide) (by decide) (rip_norm hrip223) (fetch_windowUnredPtr 1551) decodeUnredPtr_224 rfl
  have hz224_keep : ∀ m, m < 4 ∨ m = 5 ∨ m = 7 → t224.zmm m = s0.zmm m := fun m hm => by
    rcases hm with h | rfl | rfl
    · rw [hz224_ne m (by omega), hz223_ne m (by omega), hz222_ne m (by omega), hz221_ne m (by omega),
          hz220_ne m (by omega), hz219_ne m (by omega), hz218_ne m (by omega) (by omega) (by omega) (by omega),
          hz214_ne m (by omega) (by omega) (by omega) (by omega), hz209_ne m (by omega),
          hz208_keep m (Or.inl h), hz172_keep m (Or.inl h)]
    all_goals rw [hz224_ne _ (by decide), hz223_ne _ (by decide), hz222_ne _ (by decide), hz221_ne _ (by decide),
                  hz220_ne _ (by decide), hz219_ne _ (by decide), hz218_ne _ (by decide) (by decide) (by decide) (by decide),
                  hz214_ne _ (by decide) (by decide) (by decide) (by decide), hz209_ne _ (by decide),
                  hz208_keep _ (by decide), hz172_keep _ (by decide)]
  have hOutLo : Zmm32 t224 8 (fun j => permt2d_32F fwdPermt2dLo lo7 hi7 j) := fun j hj => by
    rw [hz224_ne 8 (by decide), hz223_8]
    exact lane32_permt2d _ _ _ lo7 fwdPermt2dLo hi7 (fun j hj => by rw [hz222_8]; exact hLo7 j hj) (Zmm32.of_zmm_eq hz2 (by rw [hz222_ne 2 (by decide), hz221_ne 2 (by decide), hz220_ne 2 (by decide), hz219_ne 2 (by decide), hz218_ne 2 (by decide) (by decide) (by decide) (by decide), hz214_ne 2 (by decide) (by decide) (by decide) (by decide), hz209_ne 2 (by decide), hz208_keep 2 (by omega), hz172_keep 2 (by omega)])) (Zmm32.of_zmm_eq hHi7 (hz222_ne 4 (by decide))) j hj
  have hOutHi : Zmm32 t224 6 (fun j => permt2d_32F fwdPermt2dHi lo7 hi7 j) := fun j hj => by
    rw [hz224_6]
    exact lane32_permt2d _ _ _ lo7 fwdPermt2dHi hi7 (Zmm32.of_zmm_eq hLo7 (by rw [hz223_ne 6 (by decide), hz222_ne 6 (by decide)])) (Zmm32.of_zmm_eq hz3 (by rw [hz223_ne 3 (by decide), hz222_ne 3 (by decide), hz221_ne 3 (by decide), hz220_ne 3 (by decide), hz219_ne 3 (by decide), hz218_ne 3 (by decide) (by decide) (by decide) (by decide), hz214_ne 3 (by decide) (by decide) (by decide) (by decide), hz209_ne 3 (by decide), hz208_keep 3 (by omega), hz172_keep 3 (by omega)])) (Zmm32.of_zmm_eq hHi7 (by rw [hz223_ne 4 (by decide), hz222_ne 4 (by decide)])) j hj
  refine ⟨t224, ?_, rip_norm hrip224, by rw [hm224, hm223, hm222, hm221, hm220, hm219, hm218, hm214_eq],
          by rw [hr224, hr223, hr222, hr221, hr220, hr219, hr218, hr214_eq], ?_, ?_, ?_⟩
  · simpa only [unredPass2L3bShort1BTrace, List.cons_append, List.nil_append, List.append_assoc, Nat.add_assoc, show (if 0 ≠ 0 then 0 / 8 else 64) = 64 from rfl] using ht197.trans ht198 |>.trans ht203
      |>.trans ht206 |>.trans ht207 |>.trans ht208 |>.trans ht209 |>.trans ht214 |>.trans ht218
      |>.trans ht219 |>.trans ht220 |>.trans ht221 |>.trans ht222 |>.trans ht223 |>.trans ht224
  · exact hz224_keep
  · exact hOutLo
  · exact hOutHi


private theorem unred_pass2_l3b_short1
    (s0 : State) (k : Nat) (f : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseUnredPtr + 1091))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 (4 * k))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz2 : Zmm32 s0 2 fwdPermt2dLo)
    (hz3 : Zmm32 s0 3 fwdPermt2dHi)
    (hz4 : Zmm32 s0 4 (fun j => fwdL2 f (64 * k + 32 + j)))
    (hz6 : Zmm32 s0 6 (fun j => fwdL2 f (64 * k + 48 + j))) :
    ∃ s1, ExecTo 67 s0 s1 (unredPass2L3bShort1Trace k) ∧
      s1.rip = BitVec.ofNat 64 (baseUnredPtr + 1557) ∧ s1.mem = s0.mem ∧ s1.regs = s0.regs ∧
      (∀ m, m < 4 ∨ m = 5 ∨ m = 7 → s1.zmm m = s0.zmm m) ∧
      Zmm32 s1 8 (fun j => scalarFwdNtt256Unreduced f (64 * k + 32 + j)) ∧
      Zmm32 s1 6 (fun j => scalarFwdNtt256Unreduced f (64 * k + 48 + j)) := by
  let p := 2 * k + 1
  let z4 : Nat → BitVec 32 := fun b => mlDsaZetaStd (16 + 2 * p + b)
  let z4b : Nat → BitVec 32 := fun b => mlDsaZetaBar (16 + 2 * p + b)
  let z5 : Nat → BitVec 32 := fun b => mlDsaZetaStd (32 + 4 * p + b)
  let z5b : Nat → BitVec 32 := fun b => mlDsaZetaBar (32 + 4 * p + b)
  let z6 : Nat → BitVec 32 := fun b => mlDsaZetaStd (64 + 8 * p + b)
  let z6b : Nat → BitVec 32 := fun b => mlDsaZetaBar (64 + 8 * p + b)
  let z7 : Nat → BitVec 32 := fun b => mlDsaZetaStd (128 + 16 * p + b)
  let z7b : Nat → BitVec 32 := fun b => mlDsaZetaBar (128 + 16 * p + b)
  let lo0 : Nat → BitVec 32 := fun j => fwdL3 f (64 * k + 32 + j)
  obtain ⟨sM, htA, hripM, hmM, hrM, hzM, hLo5, hHi5, hZB6, hZB7⟩ :=
    unred_pass2_l3b_short1_a s0 k f hk hrip hr0 hr1 hro hz0 hz1 hz4 hz6
  obtain ⟨s1, htB, hrip1, hm1, hr1', hz1', h8, h6⟩ :=
    unred_pass2_l3b_short1_b sM k _ _ hk hripM (by rw [hrM, hr1]) (by rw [hmM]; exact hro)
      (by unfold ZmmHi32Mask; rw [hzM 0 (by omega)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (hzM 1 (by omega))) (Zmm32.of_zmm_eq hz2 (hzM 2 (by omega)))
      (Zmm32.of_zmm_eq hz3 (hzM 3 (by omega)))
      hLo5 hHi5 hZB6 hZB7
  obtain ⟨hShort1, hShort2⟩ := fwdShortPair_defs_eq z4 z4b z5 z5b z6 z6b z7 z7b lo0
  refine ⟨s1, ?_, hrip1, hm1.trans hmM, hr1'.trans hrM, fun m hm => (hz1' m hm).trans (hzM m hm), ?_, ?_⟩
  · exact htA.trans htB
  · intro j hj
    rw [h8 j hj]; dsimp only; rw [unreduced_eq_layers]
    apply congrArg BitVec.toNat
    exact (hShort1 j hj).trans (by
      have hs := fwdL3_slice32 f p j (by omega)
      simpa only [p, lo0, show 32 * (2 * k + 1) = 64 * k + 32 by omega, z4, z4b, z5, z5b, z6, z6b, z7, z7b] using hs.symm)
  · intro j hj
    rw [h6 j hj]; dsimp only; rw [unreduced_eq_layers]
    apply congrArg BitVec.toNat
    exact (hShort2 j hj).trans (by
      have hs := fwdL3_slice32 f p (16 + j) (by omega)
      simpa only [p, lo0, show 32 * (2 * k + 1) = 64 * k + 32 by omega, show 64 * k + 32 + (16 + j) = 64 * k + 48 + j by omega, z4, z4b, z5, z5b, z6, z6b, z7, z7b] using hs.symm)

/-- Store both pairs directly, with no reduction, and test the public loop counter. -/
private theorem unred_pass2_stores_branch
    (s0 : State) (Pout k : Nat) (f : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseUnredPtr + 1557))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 (4 * k))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hz7  : Zmm32 s0 7  (fun j => scalarFwdNtt256Unreduced f (64 * k + j)))
    (hz5 : Zmm32 s0 5 (fun j => scalarFwdNtt256Unreduced f (64 * k + 16 + j)))
    (hz8  : Zmm32 s0 8  (fun j => scalarFwdNtt256Unreduced f (64 * k + 32 + j)))
    (hz6  : Zmm32 s0 6  (fun j => scalarFwdNtt256Unreduced f (64 * k + 48 + j)))
    (hDone : ∀ c < 4 * k, MemChunk32 s0.mem Pout c (fun j => scalarFwdNtt256Unreduced f (16 * c + j)))
    (hRest : ∀ c < 16, 4 * (k + 1) ≤ c → MemChunk32 s0.mem Pout c (fun j => fwdL1 f (16 * c + j))) :
    ∃ s1, ExecTo 8 s0 s1 (unredPass2StoresBranchTrace Pout k) ∧
      s1.rip = BitVec.ofNat 64 (if k + 1 < 4 then baseUnredPtr + 448 else baseUnredPtr + 1606) ∧
      OutOnlyMod s0.mem s1.mem Pout ∧
      s1.regs 0 = BitVec.ofNat 64 (4 * (k + 1)) ∧
      s1.regs 1 = BitVec.ofNat 64 (128 * (k + 1)) ∧
      (∀ r, r ≠ 0 → r ≠ 1 → s1.regs r = s0.regs r) ∧
      (∀ m < 4, s1.zmm m = s0.zmm m) ∧
      (∀ c < 4 * (k + 1), MemChunk32 s1.mem Pout c (fun j => scalarFwdNtt256Unreduced f (16 * c + j))) ∧
      (∀ c < 16, 4 * (k + 1) ≤ c → MemChunk32 s1.mem Pout c (fun j => fwdL1 f (16 * c + j))) := by
  obtain ⟨t225, ht225, hrip225, hm225, hr225, hk225, hz225⟩ :=
    exec_evex_store64 (addrVal := Pout + 256 * k) (by decide) (by decide) hrip (fetch_windowUnredPtr 1557) decodeUnredPtr_225
      (eaNat_base_idx_scale1_disp s0 _ 6 1 Pout (128 * k) 0 hrsi hr1 (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (accessible_sub _ hPout_r (by omega) (by omega)) (accessible_sub _ hPout_w (by omega) (by omega))
  obtain ⟨t226, ht226, hrip226, hm226, hr226, hk226, hz226⟩ :=
    exec_evex_store64 (addrVal := Pout + 256 * k + 64) (by decide) (by decide) (rip_norm hrip225) (fetch_windowUnredPtr 1564) decodeUnredPtr_226
      (eaNat_base_idx_scale1_disp t225 _ 6 1 Pout (128 * k) 64 (by rw [hr225, hrsi]) (by rw [hr225, hr1]) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm225, accessible_writeLE]; exact accessible_sub _ hPout_r (by omega) (by omega)) (by rw [hm225, accessible_writeLE]; exact accessible_sub _ hPout_w (by omega) (by omega))
  obtain ⟨t227, ht227, hrip227, hm227, hr227, hk227, hz227⟩ :=
    exec_evex_store64 (addrVal := Pout + 256 * k + 128) (by decide) (by decide) (rip_norm hrip226) (fetch_windowUnredPtr 1572) decodeUnredPtr_227
      (eaNat_base_idx_scale1_disp t226 _ 6 1 Pout (128 * k) 128 (by rw [hr226, hr225, hrsi]) (by rw [hr226, hr225, hr1]) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm226, accessible_writeLE, hm225, accessible_writeLE]; exact accessible_sub _ hPout_r (by omega) (by omega)) (by rw [hm226, accessible_writeLE, hm225, accessible_writeLE]; exact accessible_sub _ hPout_w (by omega) (by omega))
  obtain ⟨t228, ht228, hrip228, hm228, hr228, hk228, hz228⟩ :=
    exec_evex_store64 (addrVal := Pout + 256 * k + 192) (by decide) (by decide) (rip_norm hrip227) (fetch_windowUnredPtr 1580) decodeUnredPtr_228
      (eaNat_base_idx_scale1_disp t227 _ 6 1 Pout (128 * k) 192 (by rw [hr227, hr226, hr225, hrsi]) (by rw [hr227, hr226, hr225, hr1]) (by omega) |>.trans (by omega))
      (fun h => by cases h) (by omega) (by rw [hm227, accessible_writeLE, hm226, accessible_writeLE, hm225, accessible_writeLE]; exact accessible_sub _ hPout_r (by omega) (by omega)) (by rw [hm227, accessible_writeLE, hm226, accessible_writeLE, hm225, accessible_writeLE]; exact accessible_sub _ hPout_w (by omega) (by omega))
  obtain ⟨t229, ht229, hrip229, hm229, hk229, hr229_1, hr229_ne, hz229⟩ :=
    exec_sub64_imm (by decide) (by decide) (rip_norm hrip228) (fetch_windowUnredPtr 1588) decodeUnredPtr_229
  have hr229_1v : t229.regs 1 = BitVec.ofNat 64 (128 * (k + 1)) := by
    rw [hr229_1, hr228, hr227, hr226, hr225, hr1]; exact bv64_sub_neg128 k hk
  obtain ⟨t230, ht230, hrip230, hm230, hk230, hr230_0, hr230_ne, hz230⟩ :=
    exec_add64_imm (by decide) (by decide) (rip_norm hrip229) (fetch_windowUnredPtr 1592) decodeUnredPtr_230
  have hr230_0v : t230.regs 0 = BitVec.ofNat 64 (4 * (k + 1)) := by
    rw [hr230_0, hr229_ne 0 (by decide), hr228, hr227, hr226, hr225, hr0]
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨t232, ht232, hrip232, hm232, hr232, hk232, hz232⟩ :=
    exec_cmp64_jne (target := baseUnredPtr + 448) (by decide) (by decide) (by decide)
      (rip_norm hrip230) (fetch_windowUnredPtr 1596) decodeUnredPtr_231 (fetch_windowUnredPtr 1600) decodeUnredPtr_232 (by decide)
  have hrip232_eq : t232.rip = BitVec.ofNat 64 (if k + 1 < 4 then baseUnredPtr + 448 else baseUnredPtr + 1606) := by
    rw [hrip232, hr230_0v]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hm232_eq : t232.mem = (((s0.mem.writeLE (Pout + 64 * (4 * k)) 64 (s0.zmm 7)).writeLE (Pout + 64 * (4 * k + 1)) 64 (s0.zmm 5)).writeLE (Pout + 64 * (4 * k + 2)) 64 (s0.zmm 8)).writeLE (Pout + 64 * (4 * k + 3)) 64 (s0.zmm 6) := by
    rw [hm232, hm230, hm229, hm228, hm227, hm226, hm225, hz227 6, hz226 6, hz225 6, hz226 8, hz225 8, hz225 5]
    simp only [show 64 * (4 * k) = 256 * k by omega, show 64 * (4 * k + 1) = 256 * k + 64 by omega,
               show 64 * (4 * k + 2) = 256 * k + 128 by omega, show 64 * (4 * k + 3) = 256 * k + 192 by omega, Nat.add_assoc]
  refine ⟨t232, ?_, hrip232_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [unredPass2StoresBranchTrace, List.cons_append, List.nil_append, List.append_assoc] using ht225.trans ht226 |>.trans ht227 |>.trans ht228 |>.trans ht229 |>.trans ht230 |>.trans ht232
  · rw [hm232_eq]
    exact (((OutOnlyMod.refl s0.mem Pout).of_write64 (by omega)).of_write64 (by omega)).of_write64 (by omega) |>.of_write64 (by omega)
  · rw [hr232]; exact hr230_0v
  · rw [hr232, hr230_ne 1 (by decide)]; exact hr229_1v
  · intro r h0 h1; rw [hr232, hr230_ne r h0, hr229_ne r h1, hr228, hr227, hr226, hr225]
  · intro m hm; rw [hz232 m, hz230 m, hz229 m, hz228 m, hz227 m, hz226 m, hz225 m]
  · intro c hc; rw [hm232_eq]
    by_cases hlt : c < 4 * k
    · exact memChunk32_of_write_disjoint (by omega) (memChunk32_of_write_disjoint (by omega)
        (memChunk32_of_write_disjoint (by omega) (memChunk32_of_write_disjoint (by omega) (hDone c hlt))))
    · have hcases : c = 4 * k ∨ c = 4 * k + 1 ∨ c = 4 * k + 2 ∨ c = 4 * k + 3 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact memChunk32_of_write_disjoint (by omega) (memChunk32_of_write_disjoint (by omega)
          (memChunk32_of_write_disjoint (by omega) (by simpa only [show 16 * (4 * k) = 64 * k by omega] using memChunk32_of_write64_zmm hz7)))
      · exact memChunk32_of_write_disjoint (by omega) (memChunk32_of_write_disjoint (by omega)
          (by simpa only [show 16 * (4 * k + 1) = 64 * k + 16 by omega] using memChunk32_of_write64_zmm hz5))
      · exact memChunk32_of_write_disjoint (by omega)
          (by simpa only [show 16 * (4 * k + 2) = 64 * k + 32 by omega] using memChunk32_of_write64_zmm hz8)
      · simpa only [show 16 * (4 * k + 3) = 64 * k + 48 by omega] using memChunk32_of_write64_zmm hz6
  · intro c hc hge; rw [hm232_eq]
    exact memChunk32_of_write_disjoint (by omega) (memChunk32_of_write_disjoint (by omega)
      (memChunk32_of_write_disjoint (by omega) (memChunk32_of_write_disjoint (by omega) (hRest c hc hge))))

private theorem unred_pass2_iter
    (s0 : State) (Pout k : Nat) (f : Nat → BitVec 32) (hk : k < 4)
    (hrip : s0.rip = BitVec.ofNat 64 (baseUnredPtr + 448))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 (4 * k))
    (hr1 : s0.regs 1 = BitVec.ofNat 64 (128 * k))
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hro : RodataLoaded s0.mem)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz2 : Zmm32 s0 2 fwdPermt2dLo)
    (hz3 : Zmm32 s0 3 fwdPermt2dHi)
    (hDone : ∀ c < 4 * k, MemChunk32 s0.mem Pout c (fun j => scalarFwdNtt256Unreduced f (16 * c + j)))
    (hRest : ∀ c < 16, 4 * k ≤ c → MemChunk32 s0.mem Pout c (fun j => fwdL1 f (16 * c + j))) :
    ∃ s1, ExecTo 168 s0 s1 (unredPass2IterTrace Pout k) ∧
      s1.rip = BitVec.ofNat 64 (if k + 1 < 4 then baseUnredPtr + 448 else baseUnredPtr + 1606) ∧
      OutOnlyMod s0.mem s1.mem Pout ∧
      s1.regs 0 = BitVec.ofNat 64 (4 * (k + 1)) ∧
      s1.regs 1 = BitVec.ofNat 64 (128 * (k + 1)) ∧
      (∀ r, r ≠ 0 → r ≠ 1 → s1.regs r = s0.regs r) ∧
      (∀ m < 4, s1.zmm m = s0.zmm m) ∧
      (∀ c < 4 * (k + 1), MemChunk32 s1.mem Pout c (fun j => scalarFwdNtt256Unreduced f (16 * c + j))) ∧
      (∀ c < 16, 4 * (k + 1) ≤ c → MemChunk32 s1.mem Pout c (fun j => fwdL1 f (16 * c + j))) := by
  obtain ⟨s1, ht1, hrip1, hm1, hr1_eq, hz1_lt4, h7, h5, h4, h6⟩ :=
    unred_pass2_l2_l3a s0 Pout k f hk hrip hr0 hr1 hrsi hPout_hi hPout_r hro hz0 hz1 (fun c hc => hRest (4 * k + c) (by omega) (by omega))
  obtain ⟨s2, ht2, hrip2, hm2, hr2_eq, hz2_keep, h7_out, h5_out⟩ :=
    unred_pass2_short0 s1 k f hk hrip1 (by rw [hr1_eq, hr1]) (by rw [hm1]; exact hro)
      (by unfold ZmmHi32Mask; rw [hz1_lt4 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (hz1_lt4 1 (by decide))) (Zmm32.of_zmm_eq hz2 (hz1_lt4 2 (by decide)))
      (Zmm32.of_zmm_eq hz3 (hz1_lt4 3 (by decide)))
      h7 h5
  obtain ⟨s3, ht3, hrip3, hm3, hr3_eq, hz3_keep, h8_out, h6_out⟩ :=
    unred_pass2_l3b_short1 s2 k f hk hrip2 (by rw [hr2_eq, hr1_eq, hr0]) (by rw [hr2_eq, hr1_eq, hr1])
      (by rw [hm2, hm1]; exact hro)
      (by unfold ZmmHi32Mask; rw [hz2_keep 0 (by omega), hz1_lt4 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (by rw [hz2_keep 1 (by omega), hz1_lt4 1 (by decide)]))
      (Zmm32.of_zmm_eq hz2 (by rw [hz2_keep 2 (by omega), hz1_lt4 2 (by decide)]))
      (Zmm32.of_zmm_eq hz3 (by rw [hz2_keep 3 (by omega), hz1_lt4 3 (by decide)]))
      (Zmm32.of_zmm_eq h4 (hz2_keep 4 (by omega))) (Zmm32.of_zmm_eq h6 (hz2_keep 6 (by omega)))
  obtain ⟨s4, ht4, hrip4, hm4, hr4_0, hr4_1, hr4_ne, hz4_lt4, hDone4, hRest4⟩ :=
    unred_pass2_stores_branch s3 Pout k f hk hrip3
      (by rw [hr3_eq, hr2_eq, hr1_eq, hr0]) (by rw [hr3_eq, hr2_eq, hr1_eq, hr1])
      (by rw [hr3_eq, hr2_eq, hr1_eq, hrsi]) hPout_hi (by rw [hm3, hm2, hm1]; exact hPout_r) (by rw [hm3, hm2, hm1]; exact hPout_w)
      (Zmm32.of_zmm_eq h7_out (hz3_keep 7 (by omega))) (Zmm32.of_zmm_eq h5_out (hz3_keep 5 (by omega)))
      h8_out h6_out (by rw [hm3, hm2, hm1]; exact hDone) (fun c hc hge => by rw [hm3, hm2, hm1]; exact hRest c hc (by omega))
  refine ⟨s4, ?_, hrip4, by rw [← hm1, ← hm2, ← hm3]; exact hm4, hr4_0, hr4_1, ?_, ?_, hDone4, hRest4⟩
  · simpa only [unredPass2IterTrace, List.append_assoc] using ht1.trans ht2 |>.trans ht3 |>.trans ht4
  · intro r h0 h1; rw [hr4_ne r h0 h1, hr3_eq, hr2_eq, hr1_eq]
  · intro m hm; rw [hz4_lt4 m hm, hz3_keep m (by omega), hz2_keep m (by omega), hz1_lt4 m hm]

private theorem unred_pass2_loop
    (s0 : State) (Pout : Nat) (f : Nat → BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 (baseUnredPtr + 448))
    (hr0 : s0.regs 0 = BitVec.ofNat 64 0)
    (hr1 : s0.regs 1 = BitVec.ofNat 64 0)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hro : RodataLoaded s0.mem)
    (hPout_ro : Pout + 1024 ≤ roBase ∨ roBase + roLen ≤ Pout)
    (hz0 : ZmmHi32Mask s0 0)
    (hz1 : Zmm32 s0 1 (fun _ => negQ32))
    (hz2 : Zmm32 s0 2 fwdPermt2dLo)
    (hz3 : Zmm32 s0 3 fwdPermt2dHi)
    (hArr : MemArray32 s0.mem Pout (fwdL1 f)) :
    ∃ s1, ExecTo 672 s0 s1
      (unredPass2IterTrace Pout 0 ++ unredPass2IterTrace Pout 1 ++
       unredPass2IterTrace Pout 2 ++ unredPass2IterTrace Pout 3) ∧
      s1.rip = BitVec.ofNat 64 (baseUnredPtr + 1606) ∧
      OutOnlyMod s0.mem s1.mem Pout ∧
      (∀ r, r ≠ 0 → r ≠ 1 → s1.regs r = s0.regs r) ∧
      MemArray32 s1.mem Pout (scalarFwdNtt256Unreduced f) := by
  obtain ⟨s1, ht1, hrip1, hm1, hr1_0, hr1_1, hr1_ne, hz1_lt4, hD1, hR1⟩ :=
    unred_pass2_iter s0 Pout 0 f (by decide) hrip hr0 hr1 hrsi hPout_hi hPout_r hPout_w hro
      hz0 hz1 hz2 hz3 (fun _ h => by omega) (fun c hc _ => hArr c hc)
  obtain ⟨s2, ht2, hrip2, hm2, hr2_0, hr2_1, hr2_ne, hz2_lt4, hD2, hR2⟩ :=
    unred_pass2_iter s1 Pout 1 f (by decide) (by simpa using hrip1) hr1_0 hr1_1
      (by rw [hr1_ne 6 (by decide) (by decide), hrsi]) hPout_hi
      (by rw [hm1.1]; exact hPout_r) (by rw [hm1.1]; exact hPout_w) (hm1.rodata hro hPout_ro)
      (by unfold ZmmHi32Mask; rw [hz1_lt4 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (hz1_lt4 1 (by decide))) (Zmm32.of_zmm_eq hz2 (hz1_lt4 2 (by decide)))
      (Zmm32.of_zmm_eq hz3 (hz1_lt4 3 (by decide)))
      hD1 hR1
  obtain ⟨s3, ht3, hrip3, hm3, hr3_0, hr3_1, hr3_ne, hz3_lt4, hD3, hR3⟩ :=
    unred_pass2_iter s2 Pout 2 f (by decide) (by simpa using hrip2) hr2_0 hr2_1
      (by rw [hr2_ne 6 (by decide) (by decide), hr1_ne 6 (by decide) (by decide), hrsi]) hPout_hi
      (by rw [hm2.1, hm1.1]; exact hPout_r) (by rw [hm2.1, hm1.1]; exact hPout_w) ((hm1.trans hm2).rodata hro hPout_ro)
      (by unfold ZmmHi32Mask; rw [hz2_lt4 0 (by decide), hz1_lt4 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (by rw [hz2_lt4 1 (by decide), hz1_lt4 1 (by decide)]))
      (Zmm32.of_zmm_eq hz2 (by rw [hz2_lt4 2 (by decide), hz1_lt4 2 (by decide)]))
      (Zmm32.of_zmm_eq hz3 (by rw [hz2_lt4 3 (by decide), hz1_lt4 3 (by decide)]))
      hD2 hR2
  obtain ⟨s4, ht4, hrip4, hm4, _, _, hr4_ne, _, hD4, _⟩ :=
    unred_pass2_iter s3 Pout 3 f (by decide) (by simpa using hrip3) hr3_0 hr3_1
      (by rw [hr3_ne 6 (by decide) (by decide), hr2_ne 6 (by decide) (by decide), hr1_ne 6 (by decide) (by decide), hrsi]) hPout_hi
      (by rw [hm3.1, hm2.1, hm1.1]; exact hPout_r) (by rw [hm3.1, hm2.1, hm1.1]; exact hPout_w) ((hm1.trans hm2 |>.trans hm3).rodata hro hPout_ro)
      (by unfold ZmmHi32Mask; rw [hz3_lt4 0 (by decide), hz2_lt4 0 (by decide), hz1_lt4 0 (by decide)]; exact hz0)
      (Zmm32.of_zmm_eq hz1 (by rw [hz3_lt4 1 (by decide), hz2_lt4 1 (by decide), hz1_lt4 1 (by decide)]))
      (Zmm32.of_zmm_eq hz2 (by rw [hz3_lt4 2 (by decide), hz2_lt4 2 (by decide), hz1_lt4 2 (by decide)]))
      (Zmm32.of_zmm_eq hz3 (by rw [hz3_lt4 3 (by decide), hz2_lt4 3 (by decide), hz1_lt4 3 (by decide)]))
      hD3 hR3
  refine ⟨s4, ?_, by simpa using hrip4, hm1.trans hm2 |>.trans hm3 |>.trans hm4, ?_, fun c hc => hD4 c hc⟩
  · simpa only [List.append_assoc] using ht1.trans ht2 |>.trans ht3 |>.trans ht4
  · intro r h0 h1; rw [hr4_ne r h0 h1, hr3_ne r h0 h1, hr2_ne r h0 h1, hr1_ne r h0 h1]

/-! ## Epilogue: vzeroupper + ret 0 (2 steps) -/

private theorem unred_epilogue
    (s0 : State) (SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 (baseUnredPtr + 1606))
    (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ sF, ExecTo 2 s0 sF (unredEpilogueTrace SP) ∧
      sF.rip = BitVec.ofNat 64 0 ∧ sF.mem = s0.mem ∧
      sF.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ r, r ≠ 4 → sF.regs r = s0.regs r) := by
  obtain ⟨t233, ht233, hrip233, hm233, hr233⟩ :=
    exec_vzeroupper (by decide) (by decide) hrip (fetch_windowUnredPtr 1606) decodeUnredPtr_233
  have ht234 :=
    exec_ret0 (SP := SP) (by decide) (by decide) (rip_norm hrip233) (fetch_windowUnredPtr 1609) decodeUnredPtr_234
      (by rw [hr233, hrsp]) hSP_hi (by rw [hm233]; exact hSP_r) (by rw [hm233]; exact hra)
  refine ⟨(t233.setReg 4 (BitVec.ofNat 64 (SP + 8))).setRip 0#64, ht233.trans ht234, rfl, hm233, ?_, ?_⟩
  · simp [State.setRip, State.setReg]
  · intro r hr; simp [State.setRip, State.setReg, hr, hr233]

/-! ## Master execution theorem and headline correctness + CT-trace theorems -/

private theorem mldsa_ntt_unreduced_avx512_exec
    (s0 : State) (Pin Pout SP : Nat) (f : Nat → BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 baseUnred)
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPin_hi : Pin + 1024 ≤ 2 ^ 47)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPin_r : s0.mem.accessible Pin 1024 false = true)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hro : RodataLoaded s0.mem)
    (hdisj : Pin = Pout ∨ Pin + 1024 ≤ Pout ∨ Pout + 1024 ≤ Pin)
    (hPout_ro : Pout + 1024 ≤ roBase ∨ roBase + roLen ≤ Pout)
    (hPout_SP : SP + 8 ≤ Pout ∨ Pout + 1024 ≤ SP)
    (hArr : MemArray32 s0.mem Pin f)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ sF, ExecTo 890 s0 sF (unreducedNttExpectedTrace Pin Pout SP) ∧
      sF.rip = BitVec.ofNat 64 0 ∧
      MemArray32 sF.mem Pout (scalarFwdNtt256Unreduced f) ∧
      sF.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ addr, (addr < Pout ∨ Pout + 1024 ≤ addr) → sF.mem.bytes addr = s0.mem.bytes addr) ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), sF.regs r = s0.regs r) := by
  obtain ⟨sT, htT, hripT, hmT, hrT, _, _⟩ := unred_trampoline s0 hrip
  obtain ⟨sP1, htP1, hripP1, hmP1, hrP1_0, hrP1_ne, _, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7⟩ :=
    unred_pass1_prologue sT hripT (by rw [hmT]; exact hro)
  obtain ⟨sL1, htL1, hripL1, hmL1, hrL1_ne, hzL1_0, hzL1_1, hArrL1⟩ :=
    unred_pass1_loop sP1 Pin Pout f hripP1 hrP1_0
      (by rw [hrP1_ne 7 (by decide), hrT, hrdi]) (by rw [hrP1_ne 6 (by decide), hrT, hrsi])
      hPin_hi hPout_hi (by rw [hmP1, hmT]; exact hPin_r) (by rw [hmP1, hmT]; exact hPout_r) (by rw [hmP1, hmT]; exact hPout_w) hdisj
      hz0 hz1 hz2 hz3 hz4 hz5 hz6 hz7 (by rw [hmP1, hmT]; exact hArr)
  have hmL1_0 : OutOnlyMod s0.mem sL1.mem Pout := by rw [← hmT, ← hmP1]; exact hmL1
  obtain ⟨sP2, htP2, hripP2, hmP2, hrP2_0, hrP2_1, hrP2_ne, hzP2_0, hzP2_1, hzP2_2, hzP2_3⟩ :=
    unred_pass2_prologue sL1 hripL1 (hmL1_0.rodata hro hPout_ro) hzL1_0 hzL1_1
  obtain ⟨sL2, htL2, hripL2, hmL2, hrL2_ne, hArrL2⟩ :=
    unred_pass2_loop sP2 Pout f hripP2 hrP2_0 hrP2_1
      (by rw [hrP2_ne 6 (by decide) (by decide), hrL1_ne 6 (by decide), hrP1_ne 6 (by decide), hrT, hrsi])
      hPout_hi (by rw [hmP2, hmL1_0.1]; exact hPout_r) (by rw [hmP2, hmL1_0.1]; exact hPout_w)
      (by rw [hmP2]; exact hmL1_0.rodata hro hPout_ro) hPout_ro
      hzP2_0 hzP2_1 hzP2_2 hzP2_3 (by rw [hmP2]; exact hArrL1)
  have hmL2_0 : OutOnlyMod s0.mem sL2.mem Pout := hmL1_0.trans (by rw [← hmP2]; exact hmL2)
  obtain ⟨sF, htE, hripF, hmF, hrF4, hrF_ne⟩ :=
    unred_epilogue sL2 SP hripL2
      (by rw [hrL2_ne 4 (by decide) (by decide), hrP2_ne 4 (by decide) (by decide), hrL1_ne 4 (by decide), hrP1_ne 4 (by decide), hrT, hrsp])
      hSP_hi (by rw [hmL2_0.1]; exact hSP_r) (by rw [hmL2_0.readLE_disjoint hPout_SP]; exact hra)
  refine ⟨sF, ?_, hripF, by rw [hmF]; exact hArrL2, hrF4, fun addr haddr => by rw [hmF]; exact hmL2_0.2 addr haddr, ?_⟩
  · have hAll := htT.trans htP1 |>.trans htL1 |>.trans htP2 |>.trans htL2 |>.trans htE
    simpa only [unreducedNttExpectedTrace, unredPrologueTrace, List.cons_append, List.nil_append, List.append_assoc] using hAll
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rw [hrF_ne _ (by decide), hrL2_ne _ (by decide) (by decide), hrP2_ne _ (by decide) (by decide),
          hrL1_ne _ (by decide), hrP1_ne _ (by decide), hrT]

/-- **Headline binary correctness theorem for live-linked `mldsa_ntt_unreduced_avx512`
    (5-byte trampoline `0x204e38` + `ntt_raw_ptr::<false>` `0x205010` (1,610 bytes), 235 static instructions,
    890 dynamic instructions):**
    for any 256-coefficient polynomial `f` at `Pin` (supporting both out-of-place and in-place
    `Pin = Pout`), running `program.run 891 s0` returns cleanly with `Pout` holding the exact
    8-layer forward ML-DSA NTT `scalarFwdNtt256Unreduced f`, restoring `RSP` to `SP + 8`, preserving
    all callee-saved registers and all memory outside `[Pout, Pout + 1024)`. -/
theorem mldsa_ntt_unreduced_avx512_correct
    (s0 : State) (Pin Pout SP : Nat) (f : Nat → BitVec 32)
    (hrip : s0.rip = BitVec.ofNat 64 baseUnred)
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPin_hi : Pin + 1024 ≤ 2 ^ 47)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPin_r : s0.mem.accessible Pin 1024 false = true)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hro : RodataLoaded s0.mem)
    (hdisj : Pin = Pout ∨ Pin + 1024 ≤ Pout ∨ Pout + 1024 ≤ Pin)
    (hPout_ro : Pout + 1024 ≤ roBase ∨ roBase + roLen ≤ Pout)
    (hPout_SP : SP + 8 ≤ Pout ∨ Pout + 1024 ≤ SP)
    (hf : ∀ i < 256, BitVec.ofNat 32 (s0.mem.readLE (Pin + 4 * i) 4) = f i)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ sF, program.run 891 s0 = .ok (.returned sF) ∧
      (∀ i < 256, BitVec.ofNat 32 (sF.mem.readLE (Pout + 4 * i) 4) = scalarFwdNtt256Unreduced f i) ∧
      sF.regs 4 = BitVec.ofNat 64 (SP + 8) ∧
      (∀ addr, (addr < Pout ∨ Pout + 1024 ≤ addr) → sF.mem.bytes addr = s0.mem.bytes addr) ∧
      (∀ r ∈ ([3, 5, 12, 13, 14, 15] : List Nat), sF.regs r = s0.regs r) := by
  obtain ⟨sF, hex, hripF, hArrF, hrF4, hMemF, hcs⟩ :=
    mldsa_ntt_unreduced_avx512_exec s0 Pin Pout SP f hrip hrdi hrsi hrsp
      hPin_hi hPout_hi hSP_hi hPin_r hPout_r hPout_w hSP_r
      hro hdisj hPout_ro hPout_SP (memArray32_of_coeff_eq hf) hra
  exact ⟨sF, hex.finish_run hripF, coeff_eq_of_memArray32 hArrF, hrF4, hMemF, hcs⟩

/-- **Headline constant-time trace theorem for live-linked `mldsa_ntt_unreduced_avx512`:**
    coupled directly with live `Janus.Amd64.exec` / `execTrace` and `eaNat`, the full
    890-step PC + memory-address observation trace equals `unreducedNttExpectedTrace Pin Pout SP`,
    independent of all 256 input polynomial coefficients. -/
theorem mldsa_ntt_unreduced_avx512_ct_trace
    (s0 : State) (Pin Pout SP : Nat)
    (hrip : s0.rip = BitVec.ofNat 64 baseUnred)
    (hrdi : s0.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 Pout)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 SP)
    (hPin_hi : Pin + 1024 ≤ 2 ^ 47)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPin_r : s0.mem.accessible Pin 1024 false = true)
    (hPout_r : s0.mem.accessible Pout 1024 false = true)
    (hPout_w : s0.mem.accessible Pout 1024 true = true)
    (hSP_r : s0.mem.accessible SP 8 false = true)
    (hro : RodataLoaded s0.mem)
    (hdisj : Pin = Pout ∨ Pin + 1024 ≤ Pout ∨ Pout + 1024 ≤ Pin)
    (hPout_ro : Pout + 1024 ≤ roBase ∨ roBase + roLen ≤ Pout)
    (hPout_SP : SP + 8 ≤ Pout ∨ Pout + 1024 ≤ SP)
    (hra : s0.mem.readLE SP 8 = 0) :
    ∃ sF, execTrace 890 s0 = some (sF, unreducedNttExpectedTrace Pin Pout SP) := by
  let f : Nat → BitVec 32 := fun i => BitVec.ofNat 32 (s0.mem.readLE (Pin + 4 * i) 4)
  obtain ⟨sF, hex, _⟩ :=
    mldsa_ntt_unreduced_avx512_exec s0 Pin Pout SP f hrip hrdi hrsi hrsp
      hPin_hi hPout_hi hSP_hi hPin_r hPout_r hPout_w hSP_r
      hro hdisj hPout_ro hPout_SP (memArray32_of_coeff_eq (fun _ _ => rfl)) hra
  exact ⟨sF, hex.finish_trace⟩

/-- Two successful executions at the same public addresses have identical live PC
and memory-address observations, without relating the inputs or scratch registers. -/
theorem mldsa_ntt_unreduced_avx512_ct
    (s1 s2 : State) (Pin Pout SP : Nat)
    (hrip1 : s1.rip = BitVec.ofNat 64 baseUnred)
    (hrip2 : s2.rip = BitVec.ofNat 64 baseUnred)
    (hrdi1 : s1.regs 7 = BitVec.ofNat 64 Pin)
    (hrdi2 : s2.regs 7 = BitVec.ofNat 64 Pin)
    (hrsi1 : s1.regs 6 = BitVec.ofNat 64 Pout)
    (hrsi2 : s2.regs 6 = BitVec.ofNat 64 Pout)
    (hrsp1 : s1.regs 4 = BitVec.ofNat 64 SP)
    (hrsp2 : s2.regs 4 = BitVec.ofNat 64 SP)
    (hPin_hi : Pin + 1024 ≤ 2 ^ 47)
    (hPout_hi : Pout + 1024 ≤ 2 ^ 47)
    (hSP_hi : SP + 8 ≤ 2 ^ 47)
    (hPin_r1 : s1.mem.accessible Pin 1024 false = true)
    (hPin_r2 : s2.mem.accessible Pin 1024 false = true)
    (hPout_r1 : s1.mem.accessible Pout 1024 false = true)
    (hPout_r2 : s2.mem.accessible Pout 1024 false = true)
    (hPout_w1 : s1.mem.accessible Pout 1024 true = true)
    (hPout_w2 : s2.mem.accessible Pout 1024 true = true)
    (hSP_r1 : s1.mem.accessible SP 8 false = true)
    (hSP_r2 : s2.mem.accessible SP 8 false = true)
    (hro1 : RodataLoaded s1.mem)
    (hro2 : RodataLoaded s2.mem)
    (hdisj : Pin = Pout ∨ Pin + 1024 ≤ Pout ∨ Pout + 1024 ≤ Pin)
    (hPout_ro : Pout + 1024 ≤ roBase ∨ roBase + roLen ≤ Pout)
    (hPout_SP : SP + 8 ≤ Pout ∨ Pout + 1024 ≤ SP)
    (hra1 : s1.mem.readLE SP 8 = 0)
    (hra2 : s2.mem.readLE SP 8 = 0) :
    (execTrace 890 s1).map Prod.snd = (execTrace 890 s2).map Prod.snd := by
  obtain ⟨_, ht1⟩ := mldsa_ntt_unreduced_avx512_ct_trace s1 Pin Pout SP
    hrip1 hrdi1 hrsi1 hrsp1 hPin_hi hPout_hi
    hSP_hi hPin_r1 hPout_r1 hPout_w1 hSP_r1 hro1
    hdisj hPout_ro hPout_SP hra1
  obtain ⟨_, ht2⟩ := mldsa_ntt_unreduced_avx512_ct_trace s2 Pin Pout SP
    hrip2 hrdi2 hrsi2 hrsp2 hPin_hi hPout_hi
    hSP_hi hPin_r2 hPout_r2 hPout_w2 hSP_r2 hro2
    hdisj hPout_ro hPout_SP hra2
  rw [ht1, ht2]; rfl

end MldsaAvx512X86
