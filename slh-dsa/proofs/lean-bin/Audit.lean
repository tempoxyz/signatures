import KeccakBin
import Harness

-- Standalone keccak-driver.elf binary proof
#print axioms KeccakBin.Code.permuteCode_eq_elf
#print axioms KeccakBin.Data.rcTable_eq_elf
#print axioms KeccakBin.Proof.permute_ok
#print axioms KeccakBin.SpecLink.keccakF_eq_spec

-- Harness ELF text, musl memory ops, Keccak permute, SHAKE256 sponge
#print axioms Harness.Text.textCode_eq_elf
#print axioms Harness.Text.textProg_hasWords
#print axioms Harness.MemOpsProof.memset_ok
#print axioms Harness.MemOpsProof.memcpy_ok
#print axioms Harness.MemOpsProof.memcmp_ok
#print axioms Harness.Permute.Proof.permute_ok
#print axioms Harness.Permute.Proof.keccakF_spec
#print axioms Harness.Sponge.Finish.finish_ok
#print axioms Harness.Sponge.finishRef_eq_spec
#print axioms Harness.Sponge.shake256_eq

-- SHAKE SLH-DSA subroutines (all 6 keygen, all 6 verify, 128s/128f sign)
#print axioms Harness.Shake.Kg16.kg16_ok
#print axioms Harness.Shake.Kg16.kg16_eq_spec
#print axioms Harness.Shake.Kg24.kg24_ok
#print axioms Harness.Shake.Kg24.kg24_eq_spec
#print axioms Harness.Shake.Kg32.kg32_ok
#print axioms Harness.Shake.Kg32.kg32_eq_spec
#print axioms Harness.Shake.Vfy16.vfy16_ok
#print axioms Harness.Shake.Vfy24.vfy24_ok
#print axioms Harness.Shake.Vfy32.vfy32_ok
#print axioms Harness.Shake.Sign16.sign16_ok
#print axioms Harness.Shake.Sign16.sign16_ok_128s
#print axioms Harness.Shake.Sign16.sign16_ok_128f

-- SHA-2 core primitives and SHA2-128s/128f keygen
#print axioms Harness.Sha2.Sched.sched_ok
#print axioms Harness.Sha2.SF256.sha256_from_ok
#print axioms Harness.Sha2.C512.c512_ok
#print axioms Harness.Sha2.SF.sf_ok
#print axioms Harness.Sha2.Mgf.mgf1_ok
#print axioms Harness.Sha2.Kg16Top.kg_ok
#print axioms Harness.Sha2.Kg16Top.kg_out_eq_spec

-- Whole-ELF ElfCorrect proofs (start -> harness_main -> exit 0, exact stdout)
#print axioms Harness.Main.keygen_correct_spec
#print axioms Harness.Main.keygen_correct_spec_128s
#print axioms Harness.Main.keygen_correct_spec_192f
#print axioms Harness.Main.keygen_correct_spec_192s
#print axioms Harness.Main.keygen_correct_spec_256f
#print axioms Harness.Main.keygen_correct_spec_256s
#print axioms Harness.Main.keygen_correct_spec_sha2_128s
#print axioms Harness.Main.keygen_correct_spec_sha2_128f
#print axioms Harness.Main.verify_correct_spec_128f
#print axioms Harness.Main.verify_correct_spec_128s
#print axioms Harness.Main.verify_correct_spec_192f
#print axioms Harness.Main.verify_correct_spec_192s
#print axioms Harness.Main.verify_correct_spec_256f
#print axioms Harness.Main.verify_correct_spec_256s
