# ML-DSA (FIPS 204) Formal Proof Suite

Formal verification and security proof stack for `ml-dsa` (FIPS 204: ML-DSA-44, ML-DSA-65,
ML-DSA-87), built on [VCVio](https://github.com/Verified-zkEVM/VCVio) (pinned in `vcvio.rev`
at `6924b5e880b4802677493ce9467a57871ff9d6fc`) and [Janus](https://github.com/Giulio2002/Janus).

## Directory Layout

| Directory | Lean Toolchain | Contents |
| --- | --- | --- |
| `lean/` | `v4.36.0` | Functional, AVX2-refinement, and constant-time Lean 4 proofs |
| `security/` | `v4.36.0` | Classical security model stack: concrete FIPS 204 `Link/` (`Primitives.Laws`, non-vacuity, completeness, perfect HVZK), `Reduction/` (EUF-CMA, ExpandA-ROM NMA, context-guarded SUF-CMA, BUFF MBS/S-CEO/S-DEO, multi-user & adaptive-corruption reductions), and `E2E/` headline theorems |
| `quantum/` | `v4.36.0` | Post-quantum QROM security stack over `VCVio.Quantum.*`: classical-in-quantum embedding, parallel QROM preimage bounds for `H` / `H_μ` / `ExpandA`, Fiat-Shamir-with-Abort quantum reprogramming bound, and post-quantum EUF-CMA lifting theorems for ML-DSA-44/65/87 |
| `lean-bin-x86/` | `v4.34.1` | Reproducible x86-64 ELF binary verification via Janus (`mldsa-ntt-x86/`: Montgomery reduction + Cooley-Tukey butterfly + 32-bit reduction) |

## Setup & Verification

```bash
# 1. Setup dependencies (or symlink pre-cloned repos under .tools/)
./security/scripts/setup-vcvio.sh
./lean-bin-x86/setup-janus.sh

# 2. Run fail-closed checks (forbidden-token scan + lake build + #print axioms audit)
./security/scripts/check.sh
./quantum/scripts/check.sh
python3 -I lean-bin-x86/mldsa-ntt-x86/check.py
```

## Trust Base

Every audited headline theorem across `security/`, `quantum/`, and `lean-bin-x86/` depends
only on Lean's standard axioms `[propext, Classical.choice, Quot.sound]` (or a subset), with
zero `sorry`, `admit`, custom `axiom`, `native_decide`, or `bv_decide`.
