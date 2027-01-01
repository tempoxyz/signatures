#!/usr/bin/env bash
# Regenerate Gate B, or compare against freshly translated ML-DSA MIR.
set -euo pipefail
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$SCRIPT_DIR"
proofs="$(cd .. && pwd)"
out="$proofs/lean-gate-b/MlDsaExtractGateB"
CHARON="${CHARON:-$proofs/.tools/aeneas/charon/bin/charon}"
AENEAS="${AENEAS:-$proofs/.tools/aeneas/bin/aeneas}"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$SCRIPT_DIR/target}"
export RUSTFLAGS='--cfg keccak_backend="soft" --cfg ml_dsa_backend="scalar"'
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

extract() {
  local pass="$1"
  shift
  local mir="$tmp/$pass/ml_dsa_extract_gate_b.llbc"
  mkdir -p "$tmp/$pass/out"
  "$CHARON" cargo --monomorphize \
    "${roots[@]}" \
    --lift-associated-types '*' \
    --treat-box-as-builtin \
    --reconstruct-fallible-operations \
    --reconstruct-panic-calls \
    --reconstruct-asserts \
    --reconstruct-matches \
    --hide-marker-traits \
    --hide-allocator \
    --remove-unused-self-clauses \
    --remove-adt-clauses \
    --unbind-item-vars \
    --deallocate-all-locals \
    --include ml_dsa --include module_lattice --include keccak --include shake --include digest --include signature \
    --opaque keccak::backends::soft::keccak_p_inline \
    --opaque ctutils \
    --opaque sponge_cursor \
    --opaque ml_dsa::ntt::kernel::avx2_cpuid \
    --opaque ml_dsa::ntt::kernel::avx512_cpuid \
    --opaque ml_dsa::ntt::kernel::avx512 \
    --opaque ml_dsa::ntt::kernel::avx2 \
    --opaque ml_dsa::sampling::avx2_cpuid \
    --opaque ml_dsa::sampling::rejection::avx2 \
    --opaque ml_dsa::sampling::parallel \
    --opaque ml_dsa::ntt::avx512_ntt \
    --opaque 'keccak::backends::soft::Backend::get_par_f1600_lanes' \
    --dest-file "$mir" \
    -- --lib --locked "$@"
  # Aeneas prunes foreign start points with no caller. Retain only the
  # explicitly requested private root; this does not change any MIR body.
  if [[ "$pass" == scalar ]]; then
    python3 -I -B - "$mir" <<'PYTHON'
import json
from pathlib import Path
import sys

path = Path(sys.argv[1])
crate = json.loads(path.read_bytes())
roots = [f["item_meta"] for f in crate["translated"]["fun_decls"]
         if f and f["item_meta"]["started_from"] and not f["item_meta"]["is_local"]]
expected = [{"Ident": [name, 0]} for name in ("ml_dsa", "sampling", "coeff_from_half_byte")]
if len(roots) != 1 or roots[0]["name"] != expected:
    sys.exit("Unexpected foreign Charon root")
roots[0]["is_local"] = True
path.write_text(json.dumps(crate, separators=(",", ":")))
PYTHON
  fi
  # The normal name printer uses the pinned monomorphization fallback for
  # SHAKE_PAD. Fail on any actual translation error or partial output.
  "$AENEAS" -backend lean -core-arch -feature-gates -split-files -no-progress-bar \
    -print-error-emitters -sequential -dest "$tmp/$pass/out" "$mir" 2>&1 | tee "$tmp/$pass/log"
  if grep -Eq 'Generated the partial file|[[:digit:]]mError' "$tmp/$pass/log"; then
    echo "Incomplete Aeneas translation for $pass" >&2
    exit 1
  fi
}

roots=(--start-from-pub)
case "${1:-}" in
  --probe)
    case "${2:-}" in
      keygen) set -- auto keygen keygen keygen65 keygen87 ;;
      sign) set -- auto sign sign sign65 sign87 ;;
      internal) set -- auto internal sign_internal sign_internal65 sign_internal87 ;;
      top) set -- auto keygen,sign,internal keygen sign sign_internal \
        keygen65 sign65 sign_internal65 keygen87 sign87 sign_internal87 ;;
      *) echo "Expected --probe keygen|sign|internal|top" >&2; exit 2 ;;
    esac
    source "$proofs/extract-gate-a/release.sh"
    release_probe "$@"
    exit ;;
  --check|"") ;;
  *) echo "Usage: $0 [--check | --probe keygen|sign|internal|top]" >&2; exit 2 ;;
esac

roots+=(--start-from ml_dsa::sampling::coeff_from_half_byte)
extract scalar
roots=(--start-from crate::encode --start-from crate::encode65 --start-from crate::encode87)
extract hints --features encode
python3 -I -B select.py "$tmp" "$out"
roots=(--start-from-pub)
extract top --features keygen,sign,internal
python3 -I -B entry.py "$tmp/top/out" "$tmp/Entry.lean"
for file in Types.lean Funs.lean Hints.lean Entry.lean; do
  if [[ "${1:-}" == --check ]]; then
    diff -u "$out/$file" "$tmp/$file"
  else
    cp "$tmp/$file" "$out/$file"
  fi
done
echo "Gate B: checked live kernels and open keygen/signing modules for ML-DSA-44/65/87."
