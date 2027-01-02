# Formal Verification Guidelines (`proofs/`)

These rules apply to all formal verification suites under `proofs/`, `ml-dsa/proofs/`, and `slh-dsa/proofs/`.

## 1. Extract Production Code — No Hand-Transcribed Rust Models
- Every Rust-refinement claim must quantify over a function extracted directly from production Rust by Charon + Aeneas (gated by live `extract.sh --check` in `proofs/suites.json` and CI) or lifted directly from the compiled ELF binary (`asm-verify` / Janus).
- Do not add parallel hand-transcribed Lean models of Rust functions (`RustModel.lean`, `CacheModel.lean`, manual decoder or loop mirrors).

## 2. Single Unified Production Rust Path — No New `#[cfg(aeneas)]`
- Do not add `#[cfg(aeneas)]` or `#[cfg(not(aeneas))]` branches in `ml-dsa/src` or `slh-dsa/src`.
- When Charon or Aeneas rejects valid production Rust, resolve it in priority order:
  1. Minimal upstreamable OCaml patch in `{ml-dsa,slh-dsa}/proofs/aeneas-patches/`.
  2. Clean, sound simplification of the single unified production Rust code path (zero new `unsafe`, no performance regression, `cargo test --all-features` and `cargo clippy --all-targets -- -D warnings` clean).
- If a blocker remains after exhausting (1) and (2), stop and document the exact Charon/Aeneas failure in `TRUSTED.md` rather than silently substituting a manual model or hiding unextracted code behind abstract component records.

## 3. Kernel & Soundness Hygiene
- Standard Lean axioms only: `{propext, Classical.choice, Quot.sound}`.
- Forbidden in proof trees: `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `bv_decide`, `implemented_by`, `extern`.
- Suites must build with zero warnings and pass `proofs/gate.py --suite <name>`, `proofs/check_spec_link.py`, `proofs/claims.py --check`, and `typos`.
- Zero-dependency suites must also pass independent second-kernel replay (`leanchecker --fresh` and `con-ron --verified`).

## 4. Review & Claim Discipline
- Claims in `proofs/HEADLINES.md`, `proofs/TRUST.md`, and `statements.json` must match the exact verified theorem statements and extraction boundaries.
- Reviewers must reject any hand-transcribed Rust model presented as refinement, any new `#[cfg(aeneas)]` branch, any Rust-refinement suite missing `extract_check` in `proofs/suites.json`, or any undischarged component hypothesis advertised as end-to-end refinement.
