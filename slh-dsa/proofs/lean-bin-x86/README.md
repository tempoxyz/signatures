# x86-64 Machine-Code Verification (`lean-bin-x86`)

Formal machine-code proofs of compiled x86-64 Linux ELF cryptographic binaries,
checked in Lean 4 (`v4.34.1`) against the pinned **Janus** x86-64 ISA semantics
([`Giulio2002/Janus`](https://github.com/Giulio2002/Janus) @ `119fcccaf1e89c5599a0507948c2ff8a45bd4e47`, MIT).

## Live RustCrypto `slh-dsa` ELF + Binary-Level CT Trace Suite

| Directory | Target | ISA | Main proved theorems |
|---|---|---|---|
| `slhdsa-rustcrypto/` | `slh_dsa::SigningKey::<Shake128s>::ct_eq` (`slhdsa_rustcrypto_sk_ct_eq`, 278 B, 82 insns, compiled directly from `slh-dsa` + `tempoxyz/sponges` `keccak/first-block`) | x86-64 scalar | `SlhDsaRustCrypto.{sk_ct_eq_correct, sk_ct_eq_trace, ct_trace_eq, sk_ct_eq_nonvacuous, ct_trace_eq_nonvacuous, runSym_sound, checkSym_ok}`, `CtTrace.runTrace_agrees_with_run` |

Run end-to-end verification (reproducible double-build, ELF/Code.lean binding, 3,029 native differential tests, `lake build`, axiom audit, and negative controls):

```bash
python3 -I -B slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/check.py
```

## Ported `rust-pq` Pinned Baseline Suites

The four suites below are ported `rust-pq` reference baselines whose verified ELF bytes
are checked into their respective `Code.lean` files; their `fixture/Cargo.toml` files declare
standalone `[workspace]` blocks so `cargo metadata` in the repository root never fails.

| Directory | Target | ISA | Main proved theorems |
|---|---|---|---|
| `keccak-permute/` | `slhdsa::shake256::permute` (1,382 B, 348 insns) | x86-64 scalar | `KeccakX86.{permute_correct, permute_nonvacuous}` |
| `sha256-shani/` | `rust_pq_sha256_compress` (835 B, 184 insns) | x86-64 + SHA-NI/SSE4.1 | `Sha256X86.{compress_correct, compress_nonvacuous}` |
| `slhdsa-harness/` | Freestanding SLH-DSA ELF, all 12 sets linked | x86-64 | `HarnessX86.Process.keygen_shake_{128,192,256}{s,f}`: exact Algorithm 18 output and exit 0; separate SHAKE and comparison contracts |
| `keccak-avx512/` | `slhdsa::shake256::stream_x86::absorb` (1,172 B, 180 EVEX insns; 1,005 live cases) | x86-64 + AVX-512F | `KeccakAvx.{absorb_correct, absorb_nonvacuous, runA_sound, aexec_sound, checkB_ok, eval_roundE25, E.norm_eval, prefix_steps, code_length, fetch_at}` |
