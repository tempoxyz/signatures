#!/bin/sh
# Negative self-tests verifying audit-lean-source.py rejects sorry, native_decide,
# bv_decide, custom axiom, @[implemented_by], unsafe, and Spec -> MlDsa imports.
set -eu

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
AUDITOR="$SCRIPT_DIR/audit-lean-source.py"

tmpdir="$(mktemp -d)"
trap 'rm -rf "$tmpdir"' EXIT

expect_fail() {
  name="$1"
  rel="$2"
  body="$3"
  case_dir="$tmpdir/$name"
  mkdir -p "$case_dir/$(dirname "$rel")"
  printf '%s
' "$body" > "$case_dir/$rel"
  if python3 -I "$AUDITOR" "$case_dir" >/dev/null 2>&1; then
    echo "FAIL: negative fixture '$name' was NOT rejected!" >&2
    exit 1
  fi
  echo "PASS: rejected negative fixture '$name'"
}

expect_fail "sorry"          "MlDsa/Bad.lean" "theorem t : True := by sorry"
expect_fail "native_decide"  "MlDsa/Bad.lean" "theorem t : 1 = 1 := by native_decide"
expect_fail "bv_decide"      "MlDsa/Bad.lean" "theorem t : True := by bv_decide"
expect_fail "custom_axiom"   "MlDsa/Bad.lean" "axiom fake : False"
expect_fail "implemented_by" "Spec/Bad.lean"  "@[implemented_by foo] def bar : Nat := 0"
expect_fail "csimp"          "MlDsa/Bad.lean" "@[csimp] theorem t : 1 = 1 := rfl"
expect_fail "unsafe_def"     "MlDsa/Bad.lean" "unsafe def bad : Nat := 0"
expect_fail "spec_imp_proof" "Spec/Bad.lean"  "import MlDsa.Proofs.Theorems"
expect_fail "ct_model_imp"   "Ct/Model.lean"  "import Ct.Theorems"

# Also verify clean fixture passes
clean_dir="$tmpdir/clean"
mkdir -p "$clean_dir/Spec"
printf '%s
' "-- sorry in comment is fine" "/- @[implemented_by x] -/" "def ok : Nat := 1" > "$clean_dir/Spec/Ok.lean"
python3 -I "$AUDITOR" "$clean_dir" >/dev/null
echo "PASS: accepted clean fixture (with commented tokens)"
