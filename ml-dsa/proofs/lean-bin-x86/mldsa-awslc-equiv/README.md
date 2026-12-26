# AWS-LC vs RustCrypto `ml-dsa` x86-64 ELF Equivalence

Proves and verifies binary-level equivalence between compiled AWS-LC ML-DSA (`aws/aws-lc` `main` `3b08e1a90393` and PR `#3848` `7270d1faa8bd`) and RustCrypto `ml-dsa` (`pq/main`).

## Scope

1. **Formal Lean 4 / Janus x86-64 ELF-to-ELF kernel theorems (`AwslcMldsaX86`):**
   - Compiles AWS-LC `mldsa-native` arithmetic kernels (`reduce.h`, `rounding.h`) into a freestanding x86-64 ELF (`fixture/awslc_mldsa_kernels.c`) and imports the RustCrypto `ml-dsa` ELF proof suite (`MldsaX86`).
   - Proves direct ELF-to-ELF equivalence under Janus x86-64 semantics with only standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`):
     - `AwslcMldsaX86.elf_equiv_mldsa_butterfly` — NTT Cooley-Tukey butterfly (sign & verify) ∀ `u v zeta : BitVec 32`.
     - `AwslcMldsaX86.elf_equiv_mldsa_high_bits_44` — ML-DSA-44 `HighBits` (sign & verify), proving GCC branchless `sar 31; not; and` equals LLVM `cmp; cmovb` ∀ `x : BitVec 32`.
     - `AwslcMldsaX86.elf_equiv_mldsa_high_bits_6587` — ML-DSA-65/87 `HighBits` (sign & verify) ∀ `x : BitVec 32`.

2. **Live cross-ELF full `sign` & `verify` differential equivalence (`sign_verify_equiv/`):**
   - Links RustCrypto `ml-dsa` against compiled AWS-LC `libcrypto.a` (verified on both `aws/aws-lc` `main` `3b08e1a90393` and PR `#3848` `7270d1faa8bd`).
   - Checks byte-exact keygen, byte-exact deterministic `sign_internal`, bidirectional `verify_internal`, and mutated signature/message negative controls across `ML-DSA-44`, `ML-DSA-65`, and `ML-DSA-87` (16 cases each).
   - Note: full-binary symbolic execution of the entire multi-kilobyte `sign`/`verify` call graph is outside Janus's formal scope; formal theorems cover the compiled arithmetic kernels while `sign_verify_equiv` validates full end-to-end `sign`/`verify` binary interoperability.

## Reproduction

```bash
# 1. Run formal ELF-to-ELF proofs + reproducible ELF check + axiom audit + negative control
python3 -I -B check.py

# 2. Run live cross-ELF sign/verify equivalence against a built aws-lc libcrypto.a
RUSTFLAGS="-L native=/path/to/aws-lc-build/crypto -l static=crypto" \
  cargo run --release --manifest-path sign_verify_equiv/Cargo.toml
```
