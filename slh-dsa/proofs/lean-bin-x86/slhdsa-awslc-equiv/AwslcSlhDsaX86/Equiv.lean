/-
Direct ELF-to-ELF equivalence theorems between compiled AWS-LC PR #3878 SLH-DSA SHAKE C ELF
(awsProgram) and compiled RustCrypto slh-dsa ELF (rcProgram), under Janus x86-64 semantics.
-/
import AwslcSlhDsaX86.Proofs

namespace AwslcSlhDsaX86
open Janus.Amd64
open Janus.Arm64.Memory

/-- **ELF-to-ELF Equivalence: SLH-DSA WOTS+ ADRS Encoding (sign & verify).**
For any `(layer, tree, kp, chain, hash)` and shared initial memory `m0`, executing the compiled
AWS-LC PR #3878 x86-64 ELF (`awslc_slhdsa_adrs_wots`) and executing the compiled RustCrypto
`slh-dsa` x86-64 ELF (`rc_slhdsa_adrs_wots`) produce identical final memory across all 32 ADRS
bytes (and identical unchanged memory outside `[P, P + 32)`). -/
theorem elf_equiv_slhdsa_adrs_wots
    (s_aws s_rc : State) (P SP_aws SP_rc : Nat)
    (layer : BitVec 32) (tree : BitVec 64) (kp chain hash : BitVec 32)
    (hmem_eq : s_aws.mem = s_rc.mem)
    (hrip_aws : s_aws.rip = BitVec.ofNat 64 base_aws_wots)
    (hP_aws : s_aws.regs 7 = BitVec.ofNat 64 P)
    (hlayer_aws : (s_aws.regs 6).truncate 32 = layer)
    (htree_aws : s_aws.regs 2 = tree)
    (hkp_aws : (s_aws.regs 1).truncate 32 = kp)
    (hchain_aws : (s_aws.regs 8).truncate 32 = chain)
    (hhash_aws : (s_aws.regs 9).truncate 32 = hash)
    (hSP_aws : s_aws.regs 4 = BitVec.ofNat 64 SP_aws)
    (hPacc_aws : s_aws.mem.accessible P 32 true = true)
    (hSPacc_aws : s_aws.mem.accessible SP_aws 8 false = true)
    (hdisj_aws : P + 32 ≤ SP_aws ∨ SP_aws + 8 ≤ P)
    (hra_aws : s_aws.mem.readLE SP_aws 8 = 0)
    (hrip_rc : s_rc.rip = BitVec.ofNat 64 base_rc_wots)
    (hP_rc : s_rc.regs 7 = BitVec.ofNat 64 P)
    (hlayer_rc : (s_rc.regs 6).truncate 32 = layer)
    (htree_rc : s_rc.regs 2 = tree)
    (hkp_rc : (s_rc.regs 1).truncate 32 = kp)
    (hchain_rc : (s_rc.regs 8).truncate 32 = chain)
    (hhash_rc : (s_rc.regs 9).truncate 32 = hash)
    (hSP_rc : s_rc.regs 4 = BitVec.ofNat 64 SP_rc)
    (hPacc_rc : s_rc.mem.accessible P 32 true = true)
    (hSPacc_rc : s_rc.mem.accessible SP_rc 8 false = true)
    (hdisj_rc : P + 32 ≤ SP_rc ∨ SP_rc + 8 ≤ P)
    (hra_rc : s_rc.mem.readLE SP_rc 8 = 0) :
    ∃ s1_aws s1_rc,
      awsProgram.run 14 s_aws = .ok (.returned s1_aws) ∧
      rcProgram.run 14 s_rc = .ok (.returned s1_rc) ∧
      s1_aws.mem = s1_rc.mem := by
  obtain ⟨s1_aws, hrun_aws, hm_aws, _⟩ :=
    aws_adrs_wots_correct s_aws P SP_aws layer tree kp chain hash
      hrip_aws hP_aws hlayer_aws htree_aws hkp_aws hchain_aws hhash_aws
      hSP_aws hPacc_aws hSPacc_aws hdisj_aws hra_aws
  obtain ⟨s1_rc, hrun_rc, hm_rc, _⟩ :=
    rc_adrs_wots_correct s_rc P SP_rc layer tree kp chain hash
      hrip_rc hP_rc hlayer_rc htree_rc hkp_rc hchain_rc hhash_rc
      hSP_rc hPacc_rc hSPacc_rc hdisj_rc hra_rc
  exact ⟨s1_aws, s1_rc, hrun_aws, hrun_rc, by rw [hm_aws, hm_rc, hmem_eq]⟩

/-- **ELF-to-ELF Equivalence: SLH-DSA FORS ADRS Encoding (sign & verify).** -/
theorem elf_equiv_slhdsa_adrs_fors
    (s_aws s_rc : State) (P SP_aws SP_rc : Nat)
    (tree : BitVec 64) (kp height idx : BitVec 32)
    (hmem_eq : s_aws.mem = s_rc.mem)
    (hrip_aws : s_aws.rip = BitVec.ofNat 64 base_aws_fors)
    (hP_aws : s_aws.regs 7 = BitVec.ofNat 64 P)
    (htree_aws : s_aws.regs 6 = tree)
    (hkp_aws : (s_aws.regs 2).truncate 32 = kp)
    (hheight_aws : (s_aws.regs 1).truncate 32 = height)
    (hidx_aws : (s_aws.regs 8).truncate 32 = idx)
    (hSP_aws : s_aws.regs 4 = BitVec.ofNat 64 SP_aws)
    (hPacc_aws : s_aws.mem.accessible P 32 true = true)
    (hSPacc_aws : s_aws.mem.accessible SP_aws 8 false = true)
    (hdisj_aws : P + 32 ≤ SP_aws ∨ SP_aws + 8 ≤ P)
    (hra_aws : s_aws.mem.readLE SP_aws 8 = 0)
    (hrip_rc : s_rc.rip = BitVec.ofNat 64 base_rc_fors)
    (hP_rc : s_rc.regs 7 = BitVec.ofNat 64 P)
    (htree_rc : s_rc.regs 6 = tree)
    (hkp_rc : (s_rc.regs 2).truncate 32 = kp)
    (hheight_rc : (s_rc.regs 1).truncate 32 = height)
    (hidx_rc : (s_rc.regs 8).truncate 32 = idx)
    (hSP_rc : s_rc.regs 4 = BitVec.ofNat 64 SP_rc)
    (hPacc_rc : s_rc.mem.accessible P 32 true = true)
    (hSPacc_rc : s_rc.mem.accessible SP_rc 8 false = true)
    (hdisj_rc : P + 32 ≤ SP_rc ∨ SP_rc + 8 ≤ P)
    (hra_rc : s_rc.mem.readLE SP_rc 8 = 0) :
    ∃ s1_aws s1_rc,
      awsProgram.run 12 s_aws = .ok (.returned s1_aws) ∧
      rcProgram.run 12 s_rc = .ok (.returned s1_rc) ∧
      s1_aws.mem = s1_rc.mem := by
  obtain ⟨s1_aws, hrun_aws, hm_aws, _⟩ :=
    aws_adrs_fors_correct s_aws P SP_aws tree kp height idx
      hrip_aws hP_aws htree_aws hkp_aws hheight_aws hidx_aws
      hSP_aws hPacc_aws hSPacc_aws hdisj_aws hra_aws
  obtain ⟨s1_rc, hrun_rc, hm_rc, _⟩ :=
    rc_adrs_fors_correct s_rc P SP_rc tree kp height idx
      hrip_rc hP_rc htree_rc hkp_rc hheight_rc hidx_rc
      hSP_rc hPacc_rc hSPacc_rc hdisj_rc hra_rc
  exact ⟨s1_aws, s1_rc, hrun_aws, hrun_rc, by rw [hm_aws, hm_rc, hmem_eq]⟩

end AwslcSlhDsaX86
