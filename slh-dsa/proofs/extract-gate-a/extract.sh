#!/usr/bin/env bash
# Rebuild the four decoder roots or probe an uncut SHAKE-128s release path.
set -euo pipefail
usage() {
  echo "Usage: $0 [--check | --probe verify|batch|batch_with_context|keygen|sign|parallel_sign]" >&2
  exit 2
}
case "$#:${1-}" in
  0:|1:--check|2:--probe) ;;
  *) usage ;;
esac
SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
cd "$SCRIPT_DIR"
proofs=$(cd .. && pwd)
out="$proofs/lean-gate-a/SlhDsaGateA"
export CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$SCRIPT_DIR/target}"
CHARON="${CHARON:-$proofs/.tools/aeneas/charon/bin/charon}"
AENEAS="${AENEAS:-$proofs/.tools/aeneas/bin/aeneas}"
unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mir="$tmp/slh_dsa_gate_a.llbc"
roots=(--start-from-pub)
include=()
features=()
if [[ ${1-} == --probe ]]; then
  # The verifier reaches f_many, h_many and f_chains. WOTS+ key generation
  # reaches t_many; use its existing public harness, not a copy of the kernel.
  include=(--include shake --include digest --include keccak --include sponge_cursor --include ctutils)
  case "$2" in
    verify) features=(--features verify) ;;
    batch|batch_with_context) features=(--features batch) ;;
    keygen|sign|parallel_sign)
      cd "$proofs/extract-gate-b"
      mir="$tmp/slh_dsa_gate_b.llbc"
      if [[ $2 == parallel_sign ]]; then
        features=(--features parallel)
        include+=(--include rayon)
      fi
      ;;
    *) usage ;;
  esac
  roots=(--start-from "crate::$2")
else
  # Give rustc a stable name for the local path dependency, before Charon
  # sees it. Charon already remaps its Cargo home to /cargo.
  export CARGO_ENCODED_RUSTFLAGS="--remap-path-prefix=$(cd "$proofs/../.." && pwd)=<repo>"
fi
"$CHARON" cargo --sysroot default --monomorphize --no-dedup-serialized-ast "${roots[@]}" \
  --lift-associated-types '*' --treat-box-as-builtin \
  --reconstruct-fallible-operations --reconstruct-panic-calls \
  --reconstruct-asserts --reconstruct-matches --hide-marker-traits \
  --hide-allocator --remove-unused-self-clauses --remove-adt-clauses \
  --unbind-item-vars --deallocate-all-locals \
  --include slh_dsa --include signature "${include[@]}" \
  --dest-file "$mir" -- --lib --locked --release "${features[@]}"
if [[ ${1-} == --probe ]]; then
  python3 -I -B "$SCRIPT_DIR/check_roots.py" "$mir" "$2"
fi
"$AENEAS" -backend lean -core-arch -feature-gates -split-files -no-progress-bar \
  -print-error-emitters -abort-on-error -sequential -dest "$tmp/out" "$mir"
if [[ ${1-} == --probe ]]; then
  # Diagnostic only: never install partial output in the decoder suite.
  echo "SLH-DSA: translated release probe $2 (not a Lean proof)."
  exit 0
fi
unset CARGO_ENCODED_RUSTFLAGS
units=("$tmp/out/"*.lean)
if [[ ${#units[@]} != 2 ]]; then
  echo "Unexpected decoder translation units" >&2
  exit 1
fi
for f in Types.lean Funs.lean; do
  if [[ ${1-} == --check ]]; then
    diff -u "$out/$f" "$tmp/out/$f"
  else
    cp "$tmp/out/$f" "$out"
  fi
done
echo "SLH-DSA Gate A: checked SHAKE-128s and SHA2-128s key and signature decoders."

# Extract the SHAKE lane operations from the library itself. Rustc records
# workspace-relative source spans for local items, so both files are used
# byte-for-byte, including the source comments.
cd "$proofs/.."
lanes="$tmp/slh_dsa_lanes.llbc"
"$CHARON" cargo --sysroot default --monomorphize --no-dedup-serialized-ast \
  --start-from crate::wots::chain --start-from crate::fors::index \
  --include core::convert::_::try_into \
  --start-from crate::hashes::shake::template \
  --start-from crate::hashes::shake::load --start-from crate::hashes::shake::store \
  --lift-associated-types '*' --treat-box-as-builtin \
  --reconstruct-fallible-operations --reconstruct-panic-calls \
  --reconstruct-asserts --reconstruct-matches --hide-marker-traits \
  --hide-allocator --remove-unused-self-clauses --remove-adt-clauses \
  --unbind-item-vars --deallocate-all-locals \
  --include slh_dsa --include signature --include shake --include digest \
  --include keccak --include sponge_cursor --include ctutils \
  --dest-file "$lanes" -- --lib --locked --release --no-default-features --features alloc
"$AENEAS" -backend lean -subdir SlhDsaGateA/Lanes -namespace slh_dsa_lanes \
  -core-arch -feature-gates -split-files -no-progress-bar -print-error-emitters \
  -abort-on-error -sequential -dest "$tmp/lanes" "$lanes"
for f in Types.lean Funs.lean; do
  fresh="$tmp/lanes/SlhDsaGateA/Lanes/$f"
  if [[ ${1-} == --check ]]; then
    diff -u "$out/Lanes/$f" "$fresh"
  else
    mkdir -p "$out/Lanes"
    cp "$fresh" "$out/Lanes/$f"
  fi
done
echo "SLH-DSA Gate A: checked release SHAKE lane operations."

# These additional release roots have a separate pin set from the decoder
# inventory. Check their statements and dependency cones in the same gate.
if [[ ${1-} == --check ]]; then
  (cd "$proofs/lean-gate-a" && lake build SlhDsaGateA.Lanes)
  python3 -I -B "$proofs/../../ml-dsa/proofs/scripts/verify_statements.py" \
    --project "$proofs/lean-gate-a" --spec "$out/Lanes/statements.json" --require-cone-hashes
fi
