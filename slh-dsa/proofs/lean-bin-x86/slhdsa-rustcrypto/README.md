# RustCrypto `slh-dsa` x86-64 ELF Correctness & Constant-Time Trace Proof

Directly compiles a reproducible freestanding `no_std` static x86-64 Linux ELF from the
live RustCrypto `slh-dsa` crate (`slh-dsa = { path = "../../../..", default-features = false }`,
with `keccak` patched to `https://github.com/tempoxyz/sponges.git` branch `keccak/first-block`)
and verifies the compiled machine code of `slh_dsa::SigningKey::<Shake128s>::ct_eq`
(`slhdsa_rustcrypto_sk_ct_eq`, 278 bytes, 82 x86-64 instructions) in Lean 4 (`v4.34.1`)
against **Janus** (`119fccca`).

## Headline Theorems

- `SlhDsaRustCrypto.sk_ct_eq_correct`: exact 64-byte `SigningKey<Shake128s>` equality
  (`SK.seed || SK.prf || PK.seed || PK.root`), System V callee-saved register preservation
  (`rbx, rbp, r12, r13, r14, r15`), stack pointer restoration, and memory framing outside
  `[F, F + 16)`.
- `SlhDsaRustCrypto.ct_trace_eq`: binary-level constant-time architectural leakage trace
  equality over Janus `Amd64` (`CtTrace.runTrace`). For any two secret `SigningKey<Shake128s>`
  input pairs at identical public addresses `(F, A, B, ret)`, executing the compiled ELF
  emits identical `LeakEvent` traces (`rip`, `memReads`, `memWrites`, `shiftCounts`,
  `branchTaken`, `branchTarget`).
- `SlhDsaRustCrypto.CtTrace.runTrace_agrees_with_run`: proves `runTrace` is a
  semantics-preserving instrumentation of Janus `Program.run`.
- `SlhDsaRustCrypto.sk_ct_eq_nonvacuous` & `SlhDsaRustCrypto.ct_trace_eq_nonvacuous`:
  concrete witness states demonstrating satisfiability of all hypotheses.

## Run End-to-End Verification

```bash
python3 -I -B slh-dsa/proofs/lean-bin-x86/slhdsa-rustcrypto/check.py
```
