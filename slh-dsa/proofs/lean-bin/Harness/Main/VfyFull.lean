/-
The verifiers `slh_verify_with::<Shake, n>` for `n = 16, 24, 32` with every callee discharged
(`with_context`, `h_msg`, `fors_pk_from_sig`, `xmss_pk_from_sig`, the sponge helpers, the
allocator and the `mem*` routines), with the parameter structure read-only.
-/
import Harness.Main.VfyR16
import Harness.Main.VfyR24
import Harness.Main.VfyR32
import Harness.MemOpsProof
import Harness.Alloc.GrowOneU8
import Harness.Alloc.DoReserve
import Harness.Alloc.DoReserve1
import Harness.Alloc.GrowOne
import Harness.Shake.WithContext
import Harness.Shake.HMsg16Ok
import Harness.Shake.HMsg24Ok
import Harness.Shake.HMsg32Ok
import Harness.Shake.Start16Ok
import Harness.Shake.Start24Ok
import Harness.Shake.Start32Ok
import Harness.Shake.Thash16Ok
import Harness.Shake.Thash24Ok
import Harness.Shake.Thash32Ok
import Harness.Shake.ThashPair16Ok
import Harness.Shake.ThashPair24Ok
import Harness.Shake.ThashPair32Ok
import Harness.Shake.Fpk16Ok
import Harness.Shake.Fpk24Ok
import Harness.Shake.Fpk32Ok
import Harness.Shake.Xpk16Ok
import Harness.Shake.Xpk24Ok
import Harness.Shake.Xpk32Ok
open Arm64 ProofLib Harness.MemOps

namespace Harness.Main

/-- `with_context`, discharged. -/
theorem wc_full : subroutine_ok Harness.Text.textProg 0x232464#64 Harness.Shake.withContextSpec :=
  Harness.Shake.withContext_ok Harness.MemOpsProof.memcpy_ok
    (Harness.Alloc.goU8_ok Harness.MemOpsProof.memcpy_ok) (Harness.Alloc.dr1_ok Harness.MemOpsProof.memcpy_ok)

/-- `slh_verify_with::<Shake, 16>` (`0x2329d0`), unconditional. -/
theorem vfy16R_full : subroutine_ok Harness.Text.textProg 0x2329d0#64 Harness.Shake.Vfy16.vfy16SpecR :=
  have hms := Harness.MemOpsProof.memset_ok
  have hmc := Harness.MemOpsProof.memcpy_ok
  Harness.Shake.Vfy16.vfy16_okR wc_full (Harness.Shake.HMsg16.hMsg16_ok hms hmc)
    (Harness.Shake.Fpk16.fpk16_ok (Harness.Alloc.go_ok hmc) (Harness.Shake.Start16.start16_ok hms hmc)
      (Harness.Shake.Thash16.thash16_ok hms hmc) hmc)
    (Harness.Shake.Xpk16.xpk16_ok (Harness.Alloc.go_ok hmc) (Harness.Alloc.dr_ok hmc)
      (Harness.Shake.Start16.start16_ok hms hmc) (Harness.Shake.ThashPair16.thashPair16_ok hms hmc) hmc)

/-- `slh_verify_with::<Shake, 24>` (`0x232d38`), unconditional. -/
theorem vfy24R_full : subroutine_ok Harness.Text.textProg 0x232d38#64 Harness.Shake.Vfy24.vfy24SpecR :=
  have hms := Harness.MemOpsProof.memset_ok
  have hmc := Harness.MemOpsProof.memcpy_ok
  Harness.Shake.Vfy24.vfy24_okR Harness.MemOpsProof.memcmp_ok wc_full (Harness.Shake.HMsg24.hMsg24_ok hms hmc)
    (Harness.Shake.Fpk24.fpk24_ok (Harness.Alloc.go_ok hmc) (Harness.Shake.Start24.start24_ok hms hmc)
      (Harness.Shake.Thash24.thash24_ok hms hmc) hmc)
    (Harness.Shake.Xpk24.xpk24_ok (Harness.Alloc.go_ok hmc) (Harness.Alloc.dr_ok hmc)
      (Harness.Shake.Start24.start24_ok hms hmc) (Harness.Shake.ThashPair24.thashPair24_ok hms hmc) hmc)

/-- `slh_verify_with::<Shake, 32>` (`0x2330f8`), unconditional. -/
theorem vfy32R_full : subroutine_ok Harness.Text.textProg 0x2330f8#64 Harness.Shake.Vfy32.vfy32SpecR :=
  have hms := Harness.MemOpsProof.memset_ok
  have hmc := Harness.MemOpsProof.memcpy_ok
  Harness.Shake.Vfy32.vfy32_okR Harness.MemOpsProof.memcmp_ok wc_full (Harness.Shake.HMsg32.hMsg32_ok hms hmc)
    (Harness.Shake.Fpk32.fpk32_ok (Harness.Alloc.go_ok hmc) (Harness.Shake.Start32.start32_ok hms hmc)
      (Harness.Shake.Thash32.thash32_ok hms hmc) hmc)
    (Harness.Shake.Xpk32.xpk32_ok (Harness.Alloc.go_ok hmc) (Harness.Alloc.dr_ok hmc)
      (Harness.Shake.Start32.start32_ok hms hmc) (Harness.Shake.ThashPair32.thashPair32_ok hms hmc) hmc)

#print axioms vfy16R_full
#print axioms vfy24R_full
#print axioms vfy32R_full

end Harness.Main
