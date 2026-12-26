# AWS-LC PR #3878 vs RustCrypto `slh-dsa` (SHAKE) x86-64 ELF Equivalence

Proves and verifies binary-level equivalence between compiled AWS-LC SLH-DSA SHAKE (`aws/aws-lc` PR `#3878` `feat/slh-dsa-2-keccak` `f4d836f134d7`, built on `#3877`/`#3842`, plus `#3925` `c76b8a4cb7ea`) and RustCrypto `slh-dsa` (`pq/main`, with `--features parallel` and `verify_batch`).

## Scope

1. **Formal Lean 4 / Janus x86-64 ELF-to-ELF kernel theorems (`AwslcSlhDsaX86`):**
   - Compiles both freestanding x86-64 ELFs: AWS-LC C (`fixture_c/awslc_slhdsa_kernels.c`, GCC batched `bswap`s then stores) and RustCrypto Rust (`fixture_rs/src/main.rs`, LLVM interleaved `bswap` + store).
   - Proves direct ELF-to-ELF final-memory equivalence across all 32 ADRS bytes (and unchanged memory outside `[P, P + 32)`) under Janus x86-64 semantics with only `[propext, Quot.sound]`:
     - `AwslcSlhDsaX86.elf_equiv_slhdsa_adrs_wots` — FIPS 205 WOTS+ hash ADRS (type 0, sign & verify).
     - `AwslcSlhDsaX86.elf_equiv_slhdsa_adrs_fors` — FIPS 205 FORS tree ADRS (type 3, sign & verify).

2. **Live cross-ELF full `sign` & `verify` differential equivalence (`sign_verify_equiv/`):**
   - Links RustCrypto `slh-dsa` (`--features parallel` + `verify_batch`) against compiled AWS-LC PR `#3878` `libcrypto.a`.
   - Checks byte-exact keygen, byte-exact `sign_internal` (both deterministic and explicit `addrnd`), bidirectional `verify_internal`, `VerifyingKey::verify_batch` over AWS-LC-produced signatures, and mutated signature/message negative controls across `SLH-DSA-SHAKE-128s`, `SLH-DSA-SHAKE-192s`, and `SLH-DSA-SHAKE-256s`.
   - Note: full-binary symbolic execution of the entire multi-kilobyte `sign`/`verify` call graph is outside Janus's formal scope; formal theorems cover the compiled ADRS encoding kernels while `sign_verify_equiv` validates full end-to-end `sign`/`verify` binary interoperability.

## Reproduction

```bash
# 1. Run formal ELF-to-ELF proofs + reproducible ELF checks + axiom audit + negative control
python3 -I -B check.py

# 2. Run live cross-ELF sign/verify equivalence against a built aws-lc PR #3878 libcrypto.a
RUSTFLAGS="-L native=/path/to/aws-lc-slh-build/crypto -l static=crypto" \
  cargo run --release --manifest-path sign_verify_equiv/Cargo.toml
```
