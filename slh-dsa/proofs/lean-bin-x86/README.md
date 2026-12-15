# x86-64 Machine-Code Verification (`lean-bin-x86`)

Formal machine-code proofs of compiled x86-64 Linux ELF cryptographic binaries from `rust/`,
checked in Lean 4 (`v4.34.1`) against the pinned **Janus** x86-64 ISA semantics
([`Giulio2002/Janus`](https://github.com/Giulio2002/Janus) @ `119fcccaf1e89c5599a0507948c2ff8a45bd4e47`, MIT).

Only [the linked harness](slhdsa-harness/README.md) proves process-level results:
**6/36 successful operation/parameter-set pairs** (all SHAKE keygens). The three
standalone kernel suites do not imply any additional process cases.

Each directory has a fail-closed `check.py`:
1. Reproducible double-build of a static, no-PIE `no_std` x86-64 ELF directly from `../../rust` (`rustc 1.99.0`),
   with its loaded image (every allocated section) pinned; paths are remapped and Rust crate
   disambiguators (checkout-path dependent, `.symtab` only) are elided, so any checkout path gives the same result.
2. Exact ELF / symbol / `.text` / `.rodata` byte binding against Lean `Code.lean`.
3. Shared spec import for the harness; source comparison for the standalone kernels.
4. Live execution test of the pinned ELF / bytes against FIPS references.
5. `lake build`, standard-axiom-only audit (zero `sorry`, `axiom`, `native_decide`, `bv_decide`), and negative controls.

## Verified suites (`python3 -I -B check.py` passing)

| Directory | Target | ISA | Main proved theorems |
|---|---|---|---|
| `keccak-permute/` | `slhdsa::shake256::permute` (1,382 B, 348 insns) | x86-64 scalar | `KeccakX86.{permute_correct, permute_nonvacuous}` |
| `sha256-shani/` | `rust_pq_sha256_compress` (835 B, 184 insns) | x86-64 + SHA-NI/SSE4.1 | `Sha256X86.{compress_correct, compress_nonvacuous}` |
| `slhdsa-harness/` | Freestanding SLH-DSA ELF, all 12 sets linked | x86-64 | `HarnessX86.Process.keygen_shake_{128,192,256}{s,f}`: exact Algorithm 18 output and exit 0; separate SHAKE and comparison contracts |
| `keccak-avx512/` | `slhdsa::shake256::stream_x86::absorb` (1,172 B, 180 EVEX insns; 1,005 live cases) | x86-64 + AVX-512F | `KeccakAvx.{absorb_correct, absorb_nonvacuous, runA_sound, aexec_sound, checkB_ok, eval_roundE25, E.norm_eval, prefix_steps, code_length, fetch_at}` |
