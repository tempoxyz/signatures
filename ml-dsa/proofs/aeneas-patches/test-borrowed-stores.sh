#!/usr/bin/env bash
# Exercise the positive recognizer and a pointer-offset near miss separately.
set -euo pipefail
proofs=$(cd "$(dirname "$0")/.." && pwd)
root=${AENEAS_ROOT:-"$proofs/.tools/aeneas"}
charon=${CHARON:-"$root/charon/bin/charon"}
aeneas=${AENEAS:-"$root/bin/aeneas"}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cat > store.rs <<'RS'
#![no_std]
use core::arch::x86_64::{__m256i, _mm256_storeu_si256};

#[target_feature(enable = "avx")]
pub fn put(rows: &mut [[u64; 4]; 2], values: [__m256i; 2], i: usize) {
    unsafe { _mm256_storeu_si256(rows[i].as_mut_ptr().cast(), values[i]); }
}
RS
cat > offset.rs <<'RS'
#![no_std]
use core::arch::x86_64::{__m256i, _mm256_storeu_si256};

#[target_feature(enable = "avx")]
pub fn put(buf: &mut [u64; 8], v: __m256i) {
    unsafe { _mm256_storeu_si256(buf.as_mut_ptr().add(1).cast(), v); }
}
RS
for name in store offset; do
  "$charon" rustc --sysroot default --monomorphize --no-dedup-serialized-ast \
    --start-from-pub --lift-associated-types '*' --treat-box-as-builtin \
    --reconstruct-fallible-operations --reconstruct-panic-calls --reconstruct-asserts \
    --reconstruct-matches --hide-marker-traits --hide-allocator --remove-unused-self-clauses \
    --remove-adt-clauses --unbind-item-vars --deallocate-all-locals --dest-file "$name.llbc" \
    -- --edition=2024 --crate-type=lib -O "$name.rs"
  "$aeneas" -lean-mono -lean-borrowed-stores -core-arch -feature-gates -backend lean \
    -no-progress-bar -split-files -abort-on-error -sequential -dest "${name^}" "$name.llbc"
done
grep -q 'Mono.storeu256_u64' Store/Funs.lean
grep -q '_mm256_storeu_si256' Offset/Funs.lean
if grep -q 'Mono.storeu256_u64' Offset/Funs.lean; then
  echo 'unexpected lowering of offset store' >&2; exit 1
fi
export ELAN_TOOLCHAIN=$(cat "$root/backends/lean/lean-toolchain")
export LEAN_PATH="$tmp:$(cd "$root/backends/lean" && lake env printenv LEAN_PATH)"
# The positive program must elaborate without *any* external adapters.
for f in Types Funs; do lean -DwarningAsError=true -o "Store/$f.olean" "Store/$f.lean"; done
cat > Tests.lean <<'LEAN'
import Store.Funs
open Aeneas Aeneas.Std Result
abbrev Reg := CoreArch.core.core_arch.x86.__m256i
abbrev Words := Array U64 4#usize
def row (v : Reg) : Words := Array.make 4#usize
  [⟨CoreArch.Raw.getLane v.bits 64 0⟩, ⟨CoreArch.Raw.getLane v.bits 64 1⟩,
   ⟨CoreArch.Raw.getLane v.bits 64 2⟩, ⟨CoreArch.Raw.getLane v.bits 64 3⟩]

example (okAvx : target_feature_enabled "avx" = true) (a b : Words) (x y : Reg) :
    store.put (Array.make 2#usize [a,b]) (Array.make 2#usize [x,y]) 1#usize =
      ok (Array.make 2#usize [a,row y]) := by
  have ea : Array.index_mut_usize (Array.make 2#usize [a,b]) 1#usize =
      ok (b, fun w => Std.Array.set (Array.make 2#usize [a,b]) 1#usize w) := by
    unfold Array.index_mut_usize
    rw [show Array.index_usize (Array.make 2#usize [a,b]) 1#usize = ok b from rfl,bind_tc_ok]
  have eb : Array.index_usize (Array.make 2#usize [x,y]) 1#usize = ok y := rfl
  simp [store.put,okAvx,massert,ea,eb,lift,Array.to_slice_mut,Mono.storeu256_u64,
    TargetFeature.require,Array.from_slice,row,Std.Array.set]
  rfl

example (okAvx : target_feature_enabled "avx" = true) (s : Slice U64) (hs : s.val.length < 4) (v : Reg) :
    Mono.storeu256_u64 s v = fail .undef := by
  simp [Mono.storeu256_u64,TargetFeature.require,okAvx,show ¬ 4 ≤ s.val.length by omega]

example (okAvx : target_feature_enabled "avx" = true) (s : Slice U64) (hs : 4 ≤ s.val.length) (v : Reg) :
    ∃ t, Mono.storeu256_u64 s v = ok t ∧ t.val = (row v).val ++ s.val.drop 4 := by
  simp [Mono.storeu256_u64,TargetFeature.require,okAvx,hs,row]

example (noAvx : target_feature_enabled "avx" = false) (s : Slice U64) (v : Reg) :
    Mono.storeu256_u64 s v = fail .undef := by
  simp [Mono.storeu256_u64,TargetFeature.require,noAvx]
LEAN
lean -DwarningAsError=true Tests.lean
