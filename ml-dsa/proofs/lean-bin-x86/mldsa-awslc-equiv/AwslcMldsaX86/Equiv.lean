/-
Direct ELF-to-ELF equivalence theorems between compiled AWS-LC ML-DSA x86-64 ELF
(AwslcMldsaX86.program) and compiled RustCrypto ML-DSA x86-64 ELF (MldsaX86.program),
under Janus x86-64 semantics.
-/
import AwslcMldsaX86.Proofs
import MldsaX86.Main
import MldsaX86.HighBits

namespace AwslcMldsaX86
open Janus.Amd64
open Janus.Arm64.Memory

/-- **ELF-to-ELF Equivalence: ML-DSA NTT Butterfly (sign & verify).**
For every `(u, v, zeta) : BitVec 32`, executing the compiled AWS-LC `mldsa-native` ELF
(`awslc_mldsa_butterfly`) and executing the compiled RustCrypto `ml-dsa` ELF
(`mldsa_butterfly`) produce bit-for-bit identical `out[0]`, `out[1]`, and `eax`. -/
theorem elf_equiv_mldsa_butterfly
    (s_aws s_rc : State) (u v zeta : BitVec 32) (P_aws SP_aws P_rc SP_rc : Nat)
    (hrip_aws : s_aws.rip = BitVec.ofNat 64 base_butterfly)
    (hu_aws : (s_aws.regs 7).truncate 32 = u)
    (hv_aws : (s_aws.regs 6).truncate 32 = v)
    (hz_aws : (s_aws.regs 2).truncate 32 = zeta)
    (hP_aws : s_aws.regs 1 = BitVec.ofNat 64 P_aws)
    (hSP_aws : s_aws.regs 4 = BitVec.ofNat 64 SP_aws)
    (hPacc_aws : s_aws.mem.accessible P_aws 8 true = true)
    (hSPacc_aws : s_aws.mem.accessible SP_aws 8 false = true)
    (hdisj_aws : P_aws + 8 ≤ SP_aws ∨ SP_aws + 8 ≤ P_aws)
    (hra_aws : s_aws.mem.readLE SP_aws 8 = 0)
    (hrip_rc : s_rc.rip = BitVec.ofNat 64 MldsaX86.base_butterfly)
    (hu_rc : (s_rc.regs 7).truncate 32 = u)
    (hv_rc : (s_rc.regs 6).truncate 32 = v)
    (hz_rc : (s_rc.regs 2).truncate 32 = zeta)
    (hP_rc : s_rc.regs 1 = BitVec.ofNat 64 P_rc)
    (hSP_rc : s_rc.regs 4 = BitVec.ofNat 64 SP_rc)
    (hPacc_rc : s_rc.mem.accessible P_rc 8 true = true)
    (hSPacc_rc : s_rc.mem.accessible SP_rc 8 false = true)
    (hdisj_rc : P_rc + 8 ≤ SP_rc ∨ SP_rc + 8 ≤ P_rc)
    (hra_rc : s_rc.mem.readLE SP_rc 8 = 0) :
    ∃ s1_aws s1_rc,
      AwslcMldsaX86.program.run 18 s_aws = .ok (.returned s1_aws) ∧
      MldsaX86.program.run 20 s_rc = .ok (.returned s1_rc) ∧
      (s1_aws.regs 0).truncate 32 = (s1_rc.regs 0).truncate 32 ∧
      BitVec.ofNat 32 (s1_aws.mem.readLE P_aws 4) = BitVec.ofNat 32 (s1_rc.mem.readLE P_rc 4) ∧
      BitVec.ofNat 32 (s1_aws.mem.readLE (P_aws + 4) 4) = BitVec.ofNat 32 (s1_rc.mem.readLE (P_rc + 4) 4) := by
  obtain ⟨s1_aws, hrun_aws, heax_aws, ho0_aws, ho1_aws, _, _, _⟩ :=
    awslc_butterfly_correct s_aws u v zeta P_aws SP_aws
      hrip_aws hu_aws hv_aws hz_aws hP_aws hSP_aws hPacc_aws hSPacc_aws hdisj_aws hra_aws
  obtain ⟨s1_rc, hrun_rc, heax_rc, ho0_rc, ho1_rc, _, _, _⟩ :=
    MldsaX86.mldsa_butterfly_correct s_rc u v zeta P_rc SP_rc
      hrip_rc hu_rc hv_rc hz_rc hP_rc hSP_rc hPacc_rc hSPacc_rc hdisj_rc hra_rc
  exact ⟨s1_aws, s1_rc, hrun_aws, hrun_rc, heax_aws.trans heax_rc.symm,
    ho0_aws.trans ho0_rc.symm, ho1_aws.trans ho1_rc.symm⟩

/-- **ELF-to-ELF Equivalence: ML-DSA-44 HighBits (sign & verify).**
Proves GCC's branchless shift-mask in AWS-LC's compiled ELF produces the exact same 32-bit
output as LLVM's `cmp; cmovb` in RustCrypto's compiled ELF for all `x : BitVec 32`. -/
theorem elf_equiv_mldsa_high_bits_44
    (s_aws s_rc : State) (x : BitVec 32) (SP_aws SP_rc : Nat)
    (hrip_aws : s_aws.rip = BitVec.ofNat 64 base_highBits44)
    (hx_aws : (s_aws.regs 7).truncate 32 = x)
    (hSP_aws : s_aws.regs 4 = BitVec.ofNat 64 SP_aws)
    (hSPacc_aws : s_aws.mem.accessible SP_aws 8 false = true)
    (hra_aws : s_aws.mem.readLE SP_aws 8 = 0)
    (hrip_rc : s_rc.rip = BitVec.ofNat 64 MldsaX86.base_highBits44)
    (hx_rc : (s_rc.regs 7).truncate 32 = x)
    (hSP_rc : s_rc.regs 4 = BitVec.ofNat 64 SP_rc)
    (hSPacc_rc : s_rc.mem.accessible SP_rc 8 false = true)
    (hra_rc : s_rc.mem.readLE SP_rc 8 = 0) :
    ∃ s1_aws s1_rc,
      AwslcMldsaX86.program.run 12 s_aws = .ok (.returned s1_aws) ∧
      MldsaX86.program.run 11 s_rc = .ok (.returned s1_rc) ∧
      (s1_aws.regs 0).truncate 32 = (s1_rc.regs 0).truncate 32 := by
  obtain ⟨s1_aws, hrun_aws, heax_aws, _, _, _⟩ :=
    awslc_high_bits_44_correct s_aws x SP_aws hrip_aws hx_aws hSP_aws hSPacc_aws hra_aws
  obtain ⟨s1_rc, hrun_rc, heax_rc, _, _, _⟩ :=
    MldsaX86.mldsa_high_bits_44_correct s_rc x SP_rc hrip_rc hx_rc hSP_rc hSPacc_rc hra_rc
  exact ⟨s1_aws, s1_rc, hrun_aws, hrun_rc, heax_aws.trans heax_rc.symm⟩

/-- **ELF-to-ELF Equivalence: ML-DSA-65/87 HighBits (sign & verify).** -/
theorem elf_equiv_mldsa_high_bits_6587
    (s_aws s_rc : State) (x : BitVec 32) (SP_aws SP_rc : Nat)
    (hrip_aws : s_aws.rip = BitVec.ofNat 64 base_highBits6587)
    (hx_aws : (s_aws.regs 7).truncate 32 = x)
    (hSP_aws : s_aws.regs 4 = BitVec.ofNat 64 SP_aws)
    (hSPacc_aws : s_aws.mem.accessible SP_aws 8 false = true)
    (hra_aws : s_aws.mem.readLE SP_aws 8 = 0)
    (hrip_rc : s_rc.rip = BitVec.ofNat 64 MldsaX86.base_highBits6587)
    (hx_rc : (s_rc.regs 7).truncate 32 = x)
    (hSP_rc : s_rc.regs 4 = BitVec.ofNat 64 SP_rc)
    (hSPacc_rc : s_rc.mem.accessible SP_rc 8 false = true)
    (hra_rc : s_rc.mem.readLE SP_rc 8 = 0) :
    ∃ s1_aws s1_rc,
      AwslcMldsaX86.program.run 9 s_aws = .ok (.returned s1_aws) ∧
      MldsaX86.program.run 10 s_rc = .ok (.returned s1_rc) ∧
      (s1_aws.regs 0).truncate 32 = (s1_rc.regs 0).truncate 32 := by
  obtain ⟨s1_aws, hrun_aws, heax_aws, _, _, _⟩ :=
    awslc_high_bits_6587_correct s_aws x SP_aws hrip_aws hx_aws hSP_aws hSPacc_aws hra_aws
  obtain ⟨s1_rc, hrun_rc, heax_rc, _, _, _⟩ :=
    MldsaX86.mldsa_high_bits_6587_correct s_rc x SP_rc hrip_rc hx_rc hSP_rc hSPacc_rc hra_rc
  exact ⟨s1_aws, s1_rc, hrun_aws, hrun_rc, heax_aws.trans heax_rc.symm⟩

end AwslcMldsaX86
