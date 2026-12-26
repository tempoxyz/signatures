//! Freestanding SLH-DSA executable for Linux AArch64.
//!
//! stdin: `op ‖ set ‖ payload`, where `set` indexes `SETS` below and
//!   op 0 (keygen): payload `SK.seed ‖ SK.prf ‖ PK.seed`; stdout `SK ‖ PK`.
//!   op 1 (sign):   payload `SK ‖ addrnd ‖ |ctx| ‖ ctx ‖ M`; stdout the signature.
//!   op 2 (verify): payload `PK ‖ SIG ‖ |ctx| ‖ ctx ‖ M`; stdout one byte, 1 or 0.
//! Exit status 0 on success, 2 for malformed input, 3 for oversize input, 4 when the
//! heap is exhausted, 101 on a panic.
#![no_std]
#![no_main]

extern crate alloc;

use core::alloc::{GlobalAlloc, Layout};
use core::arch::{asm, global_asm};
use core::cell::UnsafeCell;

const IN_CAP: usize = 1 << 20;
const HEAP_CAP: usize = 16 << 20;

global_asm!(
    ".section .text._start,\"ax\",@progbits",
    ".globl _start",
    "_start:",
    "mov x29, xzr",
    "mov x30, xzr",
    "bl {main}",
    "1: b 1b",
    main = sym harness_main,
);

fn sys_read(buf: &mut [u8]) -> isize {
    let ret: isize;
    // SAFETY: read(0, buf, len) writes at most `len` bytes into `buf`.
    unsafe {
        asm!("svc #0", inlateout("x0") 0isize => ret, in("x1") buf.as_mut_ptr(),
             in("x2") buf.len(), in("x8") 63usize, options(nostack));
    }
    ret
}

fn sys_write(buf: &[u8]) -> isize {
    let ret: isize;
    // SAFETY: write(1, buf, len) only reads `buf`.
    unsafe {
        asm!("svc #0", inlateout("x0") 1isize => ret, in("x1") buf.as_ptr(),
             in("x2") buf.len(), in("x8") 64usize, options(nostack, readonly));
    }
    ret
}

fn exit(code: i32) -> ! {
    // SAFETY: exit_group does not return.
    unsafe {
        asm!("svc #0", in("x0") code as isize, in("x8") 94usize, options(noreturn, nostack));
    }
}

/// Bump allocator over a static arena; `dealloc` is a no-op.
struct Bump {
    arena: UnsafeCell<[u8; HEAP_CAP]>,
    next: UnsafeCell<usize>,
}
// SAFETY: the executable is single-threaded.
unsafe impl Sync for Bump {}

unsafe impl GlobalAlloc for Bump {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: single-threaded; `next` is only touched here.
        let next = unsafe { &mut *self.next.get() };
        let base = self.arena.get() as usize;
        let start = (base + *next + layout.align() - 1) & !(layout.align() - 1);
        let end = start - base + layout.size();
        if end > HEAP_CAP {
            exit(4);
        }
        *next = end;
        start as *mut u8
    }
    unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
}

#[global_allocator]
static HEAP: Bump = Bump { arena: UnsafeCell::new([0; HEAP_CAP]), next: UnsafeCell::new(0) };

struct Input(UnsafeCell<[u8; IN_CAP]>);
// SAFETY: the executable is single-threaded.
unsafe impl Sync for Input {}
static INPUT: Input = Input(UnsafeCell::new([0; IN_CAP]));

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    exit(101)
}

fn write_all(mut buf: &[u8]) {
    while !buf.is_empty() {
        let n = sys_write(buf);
        if n <= 0 {
            exit(5);
        }
        buf = &buf[n as usize..];
    }
}

/// `|ctx| ‖ ctx ‖ M` split into `(ctx, M)`.
fn ctx_msg(rest: &[u8]) -> (&[u8], &[u8]) {
    let Some((&len, rest)) = rest.split_first() else { exit(2) };
    let Some((ctx, m)) = rest.split_at_checked(len as usize) else { exit(2) };
    (ctx, m)
}

macro_rules! dispatch {
    ($op:expr, $set:expr, $payload:expr; $($i:literal => $name:ident),*) => {
        match $set {
            $($i => {
                use slhdsa::sets::$name as s;
                use s::params::{N, PK_BYTES, SEED_BYTES, SK_BYTES};
                match $op {
                    0 => {
                        let Ok(seeds) = <&[u8; SEED_BYTES]>::try_from($payload) else { exit(2) };
                        let mut sk = [0u8; SK_BYTES];
                        let mut pk = [0u8; PK_BYTES];
                        s::api::keygen(seeds, &mut sk, &mut pk);
                        write_all(&sk);
                        write_all(&pk);
                    }
                    1 => {
                        let Some((sk, rest)) = $payload.split_first_chunk::<SK_BYTES>() else { exit(2) };
                        let Some((addrnd, rest)) = rest.split_first_chunk::<N>() else { exit(2) };
                        let (ctx, m) = ctx_msg(rest);
                        let Some(sig) = s::api::sign(m, ctx, sk, addrnd) else { exit(2) };
                        write_all(&sig);
                    }
                    2 => {
                        let Some((pk, rest)) = $payload.split_first_chunk::<PK_BYTES>() else { exit(2) };
                        let Some((sig, rest)) = rest.split_at_checked(s::params::SIG_BYTES) else { exit(2) };
                        let (ctx, m) = ctx_msg(rest);
                        write_all(&[s::api::verify(m, sig, ctx, pk) as u8]);
                    }
                    _ => exit(2),
                }
            })*
            _ => exit(2),
        }
    };
}

extern "C" fn harness_main() -> ! {
    // SAFETY: single-threaded; this is the only reference to the input buffer.
    let input = unsafe { &mut *INPUT.0.get() };
    let mut len = 0;
    loop {
        if len == IN_CAP {
            exit(3);
        }
        let n = sys_read(&mut input[len..]);
        if n < 0 {
            exit(5);
        }
        if n == 0 {
            break;
        }
        len += n as usize;
    }
    let input = &input[..len];
    let Some((&op, rest)) = input.split_first() else { exit(2) };
    let Some((&set, payload)) = rest.split_first() else { exit(2) };
    dispatch!(op, set, payload;
        0 => sha2_128s, 1 => sha2_128f, 2 => sha2_192s, 3 => sha2_192f, 4 => sha2_256s, 5 => sha2_256f,
        6 => shake_128s, 7 => shake_128f, 8 => shake_192s, 9 => shake_192f, 10 => shake_256s, 11 => shake_256f);
    exit(0)
}
