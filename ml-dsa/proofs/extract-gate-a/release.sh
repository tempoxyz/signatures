# Shared by the two harnesses. The checked slices have narrower boundaries;
# these diagnostics must pass all reachable ML-DSA bodies through unchanged.
release_probe() (
  set -euo pipefail
  local backend=$1 features=$2 root
  shift 2
  unset RUSTFLAGS CARGO_ENCODED_RUSTFLAGS
  if [[ $backend != auto ]]; then
    export RUSTFLAGS="--cfg ml_dsa_backend=\"$backend\""
  fi
  local -a roots=()
  for root in "$@"; do roots+=(--start-from "crate::$root"); done
  mkdir -p "$tmp/out"
  "$CHARON" cargo --sysroot default --monomorphize --no-dedup-serialized-ast "${roots[@]}" \
    --lift-associated-types '*' --treat-box-as-builtin \
    --reconstruct-fallible-operations --reconstruct-panic-calls \
    --reconstruct-asserts --reconstruct-matches --hide-marker-traits \
    --hide-allocator --remove-unused-self-clauses --remove-adt-clauses \
    --unbind-item-vars --deallocate-all-locals \
    --include ml_dsa --include signature --include shake --include digest \
    --include keccak --include sponge_cursor --include ctutils --include module_lattice \
    --dest-file "$tmp/release.llbc" -- --lib --locked --release --features "$features"
  "$AENEAS" -backend lean -core-arch -feature-gates -split-files -no-progress-bar \
    -print-error-emitters -abort-on-error -sequential -dest "$tmp/out" "$tmp/release.llbc" \
    2>&1 | tee "$tmp/log"
  test -s "$tmp/out/Funs.lean"
  if grep -Eq 'Generated the partial file|Error\b' "$tmp/log"; then
    echo "Incomplete release translation: $*" >&2
    exit 1
  fi
  echo "Translated release roots: $* ($backend). Lean elaboration not checked."
)
