# `pyca/verified-garbage` vs RustCrypto `slh-dsa` Cross-ELF Equivalence

Verifies byte-exact keygen, deterministic `sign`, bidirectional `verify`, `verify_batch_each`, and negative controls across SLH-DSA-SHA2-128s, SLH-DSA-SHAKE-128s, SLH-DSA-SHAKE-128f, and SLH-DSA-SHAKE-256s between RustCrypto `slh-dsa` (`pq/main`) and `pyca/verified-garbage` (`f1694e009055ecee724008fb2987ccd3696e1d6a`).

```bash
cargo run --release --manifest-path Cargo.toml
```
