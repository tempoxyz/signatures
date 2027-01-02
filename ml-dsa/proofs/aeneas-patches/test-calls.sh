#!/usr/bin/env bash
# Run against a patched checkout with its Lean library already built.
set -euo pipefail
proofs=$(cd "$(dirname "$0")/.." && pwd)
root=${AENEAS_ROOT:-"$proofs/.tools/aeneas"}
charon=${CHARON:-"$root/charon/bin/charon"}
aeneas=${AENEAS:-"$root/bin/aeneas"}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"

translate() {
  "$charon" rustc --preset=aeneas --start-from-pub --dest-file "$1.llbc" \
    -- --edition=2024 --crate-type=lib "$1.rs"
  "$aeneas" -backend lean -checks -no-progress-bar -sequential \
    -dest "$1" "$1.llbc"
}

cat >destructor.rs <<'RS'
struct Panics;
impl Drop for Panics {
    fn drop(&mut self) { panic!("destructor ran"); }
}
pub fn run() { core::mem::drop(Panics); }
RS
cat >panic.rs <<'RS'
mod destructor;
fn main() { destructor::run(); }
RS
rustc --edition=2024 panic.rs -o panic
if ./panic 2>panic.log; then echo "Rust did not panic" >&2; exit 1; fi
grep -Fq 'destructor ran' panic.log
if translate destructor >drop.log 2>&1; then
  echo "unexpected explicit drop translation" >&2; exit 1
fi
grep -Fq 'Unsupported explicit core::mem::drop' drop.log
test -z "$(find . -name '*.lean' -print -quit)"

cat >borrow.rs <<'RS'
pub fn escape(f: fn(&mut u64) -> &mut u64, x: &mut u64) { *f(x) = 7; }
RS
if translate borrow >borrow.log 2>&1; then
  echo "unexpected translation of a borrowed result" >&2; exit 1
fi
grep -Fq 'Unsupported borrows in function pointer signature' borrow.log

cat >callbacks.rs <<'RS'
type State = [u64; 2];
pub fn drop(b: bool) -> Option<u64> { b.then_some(42) }

fn left(s: &mut State) { *s = [3, 5]; }
fn right(s: &mut State) { *s = [7, 11]; }
fn select(b: bool) -> fn(&mut State) { if b { left } else { right } }
fn invoke<const N: usize>(f: fn(&mut [u64; N]), s: &mut [u64; N]) { f(s); }
fn transfer(src: &State, dst: &mut State) { *dst = *src; }
fn get_transfer() -> fn(&State, &mut State) { transfer }
pub fn roundtrip(b: bool) -> State {
    let mut tmp = [0, 0];
    invoke(select(b), &mut tmp);
    let mut dst = [1, 1];
    get_transfer()(&tmp, &mut dst);
    dst
}

fn set(s: &mut State, x: u64, n: usize) { assert!(n != 0); *s = [x, 13]; }
fn get_set() -> fn(&mut State, u64, usize) { set }
pub fn checked(x: u64, n: usize) -> State {
    let mut dst = [0, 1];
    get_set()(&mut dst, x, n);
    dst
}

pub fn process(f: fn(&mut [u64; 2]), state: &mut [u64; 2], data: &[u8]) -> usize {
    let (first, rest) = data.split_at(1);
    state[0] = first[0] as u64;
    f(state);
    let blocks = rest.chunks_exact(2);
    let tail = blocks.remainder();
    for block in blocks {
        state[1] = block[0] as u64;
        f(state);
    }
    tail.len()
}
RS
cat >main.rs <<'RS'
mod callbacks;
fn main() {
    assert_eq!(callbacks::drop(true), Some(42));
    let mut state = [0, 0];
    assert_eq!(callbacks::process(|s| s[0] += 1, &mut state, &[5, 7, 9]), 0);
    assert_eq!(state, [7, 7]);
    for [x, y] in [callbacks::roundtrip(true), callbacks::roundtrip(false),
                   callbacks::checked(17, 1)] {
        println!("{x} {y}");
    }
}
RS
rustc --edition=2024 main.rs -o reference
./reference >states
{
  read -r a b
  read -r c d
  read -r e f
} <states
translate callbacks
cp callbacks/Callbacks.lean Check.lean
cat >>Check.lean <<LEAN

example : callbacks.drop true = ok (some 42#u64) := by
  simp [callbacks.drop, core.bool.Bool.then_some]
example : callbacks.roundtrip true = ok (Array.make 2#usize [$a#u64, $b#u64]) := by
  simp [callbacks.roundtrip, callbacks.select, callbacks.invoke, callbacks.left,
        callbacks.get_transfer, callbacks.transfer]
example : callbacks.roundtrip false = ok (Array.make 2#usize [$c#u64, $d#u64]) := by
  simp [callbacks.roundtrip, callbacks.select, callbacks.invoke, callbacks.right,
        callbacks.get_transfer, callbacks.transfer]
example : callbacks.checked 17#u64 1#usize = ok (Array.make 2#usize [$e#u64, $f#u64]) := by
  simp [callbacks.checked, callbacks.get_set, callbacks.set, massert]
example : callbacks.checked 17#u64 0#usize = fail assertionFailure := by
  simp [callbacks.checked, callbacks.get_set, callbacks.set, massert]
LEAN
# Change only the expected state, not the generated definitions.
sed "/^example : callbacks.roundtrip true/s/\[$a#u64, $b#u64\]/[$b#u64, $a#u64]/" \
  Check.lean >Wrong.lean
cd "$root/backends/lean"
lake env lean "$tmp/Check.lean"
if lake env lean "$tmp/Wrong.lean" >"$tmp/wrong.log" 2>&1; then
  echo "unexpected proof of swapped output" >&2; exit 1
fi
grep -Fq 'unsolved goals' "$tmp/wrong.log"
echo "PASS: rejected explicit drop and swapped state; checked Rust states and assertion failure"
