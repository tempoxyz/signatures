#!/usr/bin/env bash
# Differential test for the monomorphized LE view, zipped words, and the
# split_at_mut head / ChunksExactMut tail. Run with the patched Lean library
# built and sponge-cursor 0.1.0 in the Cargo registry (or set CURSOR_SRC).
set -euo pipefail
proofs=$(cd "$(dirname "$0")/.." && pwd)
root=${AENEAS_ROOT:-"$proofs/.tools/aeneas"}
charon=${CHARON:-"$root/charon/bin/charon"}
aeneas=${AENEAS:-"$root/bin/aeneas"}
src=${CURSOR_SRC:-"${CARGO_HOME:-$HOME/.cargo}/registry/src/index.crates.io-1949cf8c6b5b557f/sponge-cursor-0.1.0/src"}
test -f "$src/lib.rs"
test -f "$src/u64_le_utils.rs"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
charon_rustc() {
  "$charon" rustc --sysroot default --monomorphize --no-dedup-serialized-ast \
    --start-from-pub --lift-associated-types '*' --treat-box-as-builtin \
    --reconstruct-fallible-operations --reconstruct-panic-calls \
    --reconstruct-asserts --reconstruct-matches --hide-marker-traits \
    --hide-allocator --remove-unused-self-clauses --remove-adt-clauses \
    --unbind-item-vars --deallocate-all-locals --dest-file "$1.llbc" \
    -- --edition=2024 --crate-type=lib -O -Aunused_variables "$1.rs"
}

cat >cursor.rs <<RS
#![no_std]
#![allow(dead_code, invalid_doc_attributes)]
#[path="$src/u64_le_utils.rs"]
mod utils;
pub fn absorb_partial(s: &mut [u64; 3], i: usize, b: &[u8]) { utils::absorb_partial::<3,16>(s,i,b) }
pub fn squeeze_partial(s: &[u64; 3], i: usize, b: &mut [u8]) { utils::squeeze_read_partial::<3,16>(s,i,b) }
pub fn absorb_full(s: &mut [u64; 3], b: &[u8;16]) { utils::absorb_full(s,b) }
pub fn squeeze_full(s: &[u64; 3], b: &mut [u8;16]) { utils::squeeze_read_full(s,b) }
RS

cat >cycle.rs <<RS
#![no_std]
#![allow(dead_code, invalid_doc_attributes)]
#[allow(dead_code,unused_attributes)]
#[path="$src/lib.rs"]
mod cursor;
pub fn go(c: &mut cursor::SpongeCursor<16>, s: &mut [u64;3], f: fn(&mut [u64;3]), b:&mut [u8]) {c.squeeze_read_u64_le(s,f,b)}
pub fn step(s: &mut [u64; 3]) {
    s[0] += 1;
    s[1] ^= s[0];
    s[2] ^= 0xa5;
}
RS

cat >ref.rs <<RS
#[allow(dead_code,unused_attributes,invalid_doc_attributes)]
#[path="cycle.rs"]
mod cycle;
#[allow(dead_code,unused_attributes,invalid_doc_attributes)]
#[path="$src/lib.rs"]
mod production;
#[allow(dead_code,unused_attributes)]
#[path="cursor.rs"]
mod cursor;
fn line(b: &[u8]) {
    for x in b { print!("{x:02x}"); }
}
fn words(s: &[u64; 3]) {
    for x in s { line(&x.to_le_bytes()); }
}
fn main() {
    let s = [0x0706050403020100, 0xfedcba9876543210, 0x9988776655443322];
    let b = [0, 255, 16, 10, 170, 224, 99, 191, 210, 183, 42, 183, 125, 128, 67, 18];
    let mut a = s;
    cursor::absorb_full(&mut a, &b);
    words(&a);
    let mut out = [55u8; 16];
    cursor::squeeze_full(&s, &mut out);
    line(&out);
    for i in 0..=16 {
        for n in 0..=16-i {
            let mut a = s;
            cursor::absorb_partial(&mut a, i, &b[..n]);
            words(&a);
            let mut out = [55u8; 16];
            cursor::squeeze_partial(&s, i, &mut out[..n]);
            line(&out[..n]);
        }
    }
    println!();
    for pos in 0u8..16 {
        for n in [0, 1, 7, 9, 15, 16, 17, 31, 32, 33, 47, 63] {
            let mut c = production::SpongeCursor::<16>::new(pos).unwrap();
            let mut state = s;
            let mut out = [55u8; 63];
            c.squeeze_read_u64_le(&mut state, cycle::step, &mut out[..n]);
            line(&[c.raw_pos()]);
            words(&state);
            line(&out[..n]);
        }
    }
    println!();
}
RS

rustc --edition=2024 -O ref.rs -o reference
./reference >expected
charon_rustc cursor
charon_rustc cycle

# Do not install the external templates. Only two pre-existing standard
# operations are required; these are concrete, and no cursor operation is
# supplied by the harness. Compile the generated files unchanged.
export ELAN_TOOLCHAIN=$(cat "$root/backends/lean/lean-toolchain")
export LEAN_PATH="$tmp:$(cd "$root/backends/lean" && lake env printenv LEAN_PATH)"
for module in Cursor Cycle; do
  "$aeneas" -backend lean -checks -no-progress-bar -split-files -all-computable -print-error-emitters -sequential -dest "$module" "${module,,}.llbc" >"$module.aen" 2>&1 || { head -15 "$module.aen"; exit 1; }
  lean -o "$module/Types.olean" "$module/Types.lean"
  if [[ $module == Cycle ]]; then
    cat >Cycle/FunsExternal.lean <<'LEAN'
module
public import Cycle.Types
@[expose] public section
open Aeneas Aeneas.Std Result
namespace cycle
-- These are existing library operations outside the iterator translation,
-- as in SLH-DSA Gate B's FunsExternal. Invalid positions must fail.
def core.hint.unreachable_unchecked : Result Never := fail .undef
def U8.Insts.CoreConvertTryFromUsize.try_from :=
  Aeneas.Std.core.convert.num.ptr_try_from_impls.TryFromU8Usize.try_from
end cycle
LEAN
  else
    printf 'module\npublic import Cursor.Types\n' >Cursor/FunsExternal.lean
  fi
  lean -o "$module/FunsExternal.olean" "$module/FunsExternal.lean"
  lean -o "$module/Funs.olean" "$module/Funs.lean"
done

cat >Test.lean <<'LEAN'
import Cursor.Funs
import Cycle.Funs
open Aeneas Aeneas.Std Result

open cursor
def seqBytes (s : Array U64 3#usize) : List U8 :=
  s.val.flatMap fun w => (core.num.U64.to_le_bytes w).val
def sample (i n : Nat) : Result (List U8) := do
  let s := Array.make 3#usize [0x0706050403020100#u64, 0xfedcba9876543210#u64,
      0x9988776655443322#u64]
  let b := Array.make 16#usize [0#u8, 255#u8, 16#u8, 10#u8, 170#u8, 224#u8, 99#u8,
      191#u8, 210#u8, 183#u8, 42#u8, 183#u8, 125#u8, 128#u8, 67#u8, 18#u8]
  let dst := Array.repeat 16#usize 55#u8
  if i = 17 then
    let a ← absorb_full s b
    let y ← squeeze_full s dst
    ok (seqBytes a ++ y.val)
  else
    let len ← UScalar.tryMk .Usize n
    let offset ← UScalar.tryMk .Usize i
    let r := core.ops.range.RangeTo.mk len
    let input ← Mono.array_index_range_to b r
    let out ← Mono.array_index_range_to dst r
    let a ← absorb_partial s offset input
    let y ← squeeze_partial s offset out
    ok (seqBytes a ++ y.val)
def formatSample (i n : Nat) : String :=
  match (sample i n).match with
  | .ok l => String.ofList (l.flatMap fun (b : U8) =>
      [Nat.digitChar (b.val / 16), Nat.digitChar (b.val % 16)])
  | _ => "FAILED"
#eval IO.println (formatSample 17 0 ++ String.join ((List.range 17).map fun i =>
  String.join ((List.range (17-i)).map fun n => formatSample i n)))
def runCycle (pos n : Nat) : Result (List U8) := do
  let s := Array.make 3#usize [0x0706050403020100#u64, 0xfedcba9876543210#u64,
      0x9988776655443322#u64]
  let p ← UScalar.tryMk .U8 pos
  let len ← UScalar.tryMk .Usize n
  let out ← Mono.array_index_range_to (Array.repeat 63#usize 55#u8) ⟨len⟩
  let (c, a, y) ← cycle.go ⟨p⟩ s cycle.step out
  ok (c.pos :: (seqBytes a ++ y.val))
def cycleHex (pos n : Nat) : String :=
  match (runCycle pos n).match with
  | .ok l => String.ofList (l.flatMap fun (b : U8) =>
      [Nat.digitChar (b.val / 16), Nat.digitChar (b.val % 16)])
  | _ => "FAILED"
#eval IO.println (String.join ((List.range 16).map fun i =>
  String.join ([0, 1, 7, 9, 15, 16, 17, 31, 32, 33, 47, 63].map fun n => cycleHex i n)))
#eval IO.println (match (sample 15 2).match with | .vis .. => "bounds rejected" | _ => "FAILED")
LEAN
lean Test.lean >actual || { cat actual >&2; exit 1; }
{ cat expected; echo "bounds rejected"; } | cmp - actual

# Each of these also returns unit: changing just the view must be enough
# to prevent the lowering. Never execute invalid pointer examples in Rust.
reject_raw() {
  if "$aeneas" -backend lean -checks -sequential -no-progress-bar -dest "$1" \
      "$1.llbc" >"$1.log" 2>&1; then
    echo "unexpected translation: $1" >&2
    exit 1
  fi
  grep -q 'does not yet support dereferencing raw pointers' "$1.log"
}
for kind in too_long fractional wrong_type pointer_offset alias; do
  case $kind in
    too_long) expr='let v: &mut [u8; 32] = unsafe { &mut *s.as_mut_ptr().cast() }; v[0] ^= 1;' ;;
    fractional) expr='let v: &[u8; 9] = unsafe { &*s.as_ptr().cast() }; *out = v[0];' ;;
    wrong_type) expr='let v: &[u16; 8] = unsafe { &*s.as_ptr().cast() }; *out = v[0] as u8;' ;;
    pointer_offset) expr='let v: &[u8; 8] = unsafe { &*s.as_ptr().add(1).cast() }; *out = v[0];' ;;
    alias) expr='let v: &mut [u8; 16] = unsafe { &mut *s.as_mut_ptr().cast() }; s[0] = 1; v[0] ^= 1;' ;;
  esac
  echo "pub fn bad(s: &mut [u64; 3], out: &mut u8) { $expr }" >"$kind.rs"
  charon_rustc "$kind"
  reject_raw "$kind"
done
# Charon emits native byte order in the target metadata. A missing or
# non-LE guarantee cannot justify the LE lowering.
sed 's/"is_little_endian":true/"is_little_endian":false/g' cursor.llbc >big.llbc
grep -q '"is_little_endian":false' big.llbc
reject_raw big
# An early exit invalidates the exhausted-iterator rewrite. Use a private
# copy only for the negative control.
mkdir -p changed/src
cp "$src/../README.md" changed/
cp "$src/u64_le_utils.rs" changed/src/
sed '/for block in \&mut blocks {/a\            if block[0] == 1 { break; }' "$src/lib.rs" >changed/src/lib.rs
sed "s|$src/lib.rs|$PWD/changed/src/lib.rs|" cycle.rs >early.rs
charon_rustc early
if "$aeneas" -backend lean -checks -sequential -no-progress-bar -dest early \
    early.llbc >early.log 2>&1; then
  echo 'accepted a non-exhaustive iteration' >&2
  exit 1
fi
grep -q 'unsupported nested borrows' early.log
echo "PASS: full and 153 partial windows, 192 cursor runs, bounds and rejected shapes"
