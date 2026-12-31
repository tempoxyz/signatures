# `pyca/verified-garbage` vs RustCrypto `ml-dsa` Cross-ELF Equivalence

Verifies byte-exact keygen, deterministic `sign`, bidirectional `verify` (cached, cold, prepared-matrix, and `verify_encoded_batch`), and negative controls across ML-DSA-44, ML-DSA-65, and ML-DSA-87 (16 cases each) between RustCrypto `ml-dsa` (`pq/main`) and `pyca/verified-garbage` (`f1694e009055ecee724008fb2987ccd3696e1d6a`).

Unlike AWS-LC's standalone C arithmetic kernels (`mldsa-awslc-equiv/`), `verified-garbage` emits monolithic whole-operation AVX-512 `naked_asm!` functions rather than standalone scalar GPR symbols, so cross-implementation equivalence is validated at the full-operation ELF boundary.

```bash
cargo run --release --manifest-path Cargo.toml
```
