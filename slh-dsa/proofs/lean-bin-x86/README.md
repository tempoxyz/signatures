# x86-64 Machine-Code Verification (`lean-bin-x86`)

Formal machine-code proofs and cross-ELF equivalence checks for compiled x86-64 Linux ELF
binaries built directly from `tempoxyz/signatures`'s `slh-dsa` crate, checked in Lean 4
(`v4.34.1`) against the pinned **Janus** x86-64 ISA semantics
([`Giulio2002/Janus`](https://github.com/Giulio2002/Janus) @ `119fcccaf1e89c5599a0507948c2ff8a45bd4e47`, MIT).

## Live `tempoxyz/signatures` `slh-dsa` Suites

| Directory | Target | ISA | Main proved theorems / checks |
|---|---|---|---|
| `slhdsa-rustcrypto/` | `slh_dsa::SigningKey::<Shake128s>::ct_eq` (`slhdsa_rustcrypto_sk_ct_eq`, 278 B, 82 insns, compiled directly from `slh-dsa`) | x86-64 scalar | `SlhDsaRustCrypto.{sk_ct_eq_correct, sk_ct_eq_trace, ct_trace_eq, sk_ct_eq_nonvacuous, ct_trace_eq_nonvacuous, runSym_sound, checkSym_ok}`, `CtTrace.runTrace_agrees_with_run` |
| `slhdsa-awslc-equiv/` | Compiled AWS-LC SLH-DSA SHAKE vs `tempoxyz/signatures` `slh-dsa` ADRS encoding ELFs + full `sign`/`verify` cross-ELF differential harness | x86-64 scalar | `AwslcSlhDsaX86.{elf_equiv_slhdsa_adrs_wots, elf_equiv_slhdsa_adrs_fors}` + live `sign_verify_equiv/` |
| `slhdsa-vg-equiv/` | Cross-ELF differential equivalence between `tempoxyz/signatures` `slh-dsa` and `pyca/verified-garbage` | x86-64 | Byte-exact keygen, deterministic `sign`, bidirectional `verify`, `verify_batch_each`, negative controls |

Run end-to-end verification:

```bash
python3 -I -B slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/check.py
python3 -I -B slh-dsa/proofs/lean-bin-x86/slhdsa-awslc-equiv/check.py
```
