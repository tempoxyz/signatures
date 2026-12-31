# SLH-DSA Gate B — signing, key generation, cache and parallel signing

Lean v4.36.0, zero external dependencies, requires only the shared `proofs/Spec` package.
Standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); all 31 pinned theorems are
checked by `statements.json` (exact statements + SHA-256 definition-cone hashes).

```
lake build
python3 -I -B ml-dsa/proofs/scripts/verify_statements.py --project slh-dsa/proofs/lean-gate-b   --spec slh-dsa/proofs/lean-gate-b/statements.json --require-cone-hashes
```

## Modules

| Module | Content |
| --- | --- |
| `Lemmas` | hash output lengths, WOTS+ chain composition, base-2^b digit bounds, block extraction, generic Merkle reconstruction `climb_correct` |
| `SignCorrect` | `sign_correct` / `sign_verify_correct` for all 12 parameter sets (`wots_correct`, `xmss_correct`, `fors_correct`, `ht_correct`, encoding round-trips) |
| `RustModel` | functional transcription of `wots.rs`, `xmss.rs`, `fors.rs`, `hypertree.rs`, `util.rs`, `signing_key.rs`, `signature_encoding.rs` |
| `RefinesFips` | `keygen_refines_fips`, `sign_refines_fips`, `rust_sign_verifies` (batched `xmss_node`, 3-level auth fast path, `fors_node` batching for either `batch_fors_subtrees()`, top-root skip in `ht_sign`, `split_digest` masks) |
| `CacheModel` | transcription of `cache.rs` (flat buffers, `level_offset`, `lookup_auth_and_root`), `ht_sign_with_cache`, `try_sign_with_cache_and_context`, and `parallel_sign.rs` (jobs, ordered collect, reassembly) |
| `CacheAndParallel` | `cached_sign_eq_plain` (`layers <= D`), `parallel_sign_eq_plain`, cache soundness and the exact check below the top layer |

## Cache soundness and exact check (`cache.rs` / `ht_sign_with_cache`)

The shipped check is: `cache.pk_seed == pk_seed && cache.pk_root == pk_root`, then per cached layer
`computed == cached_root` and, at the top layer only, `computed == pk_root`.

- `cache_ok_verifies`: for any cache value, an `Ok` signature verifies. A bad cache can make cached
  signing fail but never makes it emit an invalid signature.
- Caught: wrong binding (`cache_rejects_wrong_binding`); a corrupted cached root with an intact path at
  any cached layer (`cache_rejects_corrupted_root`); at the top layer, any path that does not climb from
  the real WOTS+ leaf to PK.root (`cache_top_binding`).
- Exact check below the top layer (`cache_accepts_self_consistent_lower_layer`; concrete instance
  `cache_alt_lower_layer_accepted` for all 12 sets): below the top layer, `ht_sign_with_cache` checks
  `computed == cached_root`, which binds each lower cached layer to its own stored root rather than to
  `pk_root`. With `layers >= 2`, a `LookupWF` cache equal to the honest one except for one layer-(D-2)
  tree, whose level-0 authentication node is modified and whose stored root is replaced by the root the
  modified path climbs to, still satisfies the check: signing returns `Ok`, the signature verifies under
  `Spec.Fips205.verify`, and its bytes differ from the plain signature (they carry the modified
  authentication node). A cache with `layers <= 1` stores only the top layer, which is checked against
  `pk_root`.
- Scope: the model quantifies over arbitrary cache values; in `slh-dsa/src/cache.rs`,
  `HypertreeCache.layer_trees` is private and only constructed by `precompute`, which asserts
  `layers <= D`. `cache_top_binding` shows an accepted top-layer path climbs from the real WOTS+ leaf to
  PK.root; concluding that it is the honest path requires collision / second-preimage resistance of `H`,
  which is not formalized here.

## Trust boundary

See the module docs of `RustModel` and `CacheModel`: hash primitives and their batch forms compute
the FIPS 205 tweakable hashes elementwise; Rust address structs map field-for-field to `Spec.Fips205.Adrs`;
fixed-width integers are modeled as `Nat`; rayon's ordered `collect` is modeled as `List.map`.
