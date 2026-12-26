//! Freestanding SLH-DSA executable for Linux x86-64 (all twelve FIPS 205 parameter sets).
//!
//! stdin: `op ‖ set ‖ payload`, where `set` indexes the sets in `harness_main` and
//!   op 0 (keygen): payload `SK.seed ‖ SK.prf ‖ PK.seed`; stdout `SK ‖ PK`.
//!   op 1 (sign):   payload `SK ‖ addrnd ‖ |ctx| ‖ ctx ‖ M`; stdout the signature.
//!   op 2 (verify): payload `PK ‖ SIG ‖ |ctx| ‖ ctx ‖ M`; stdout one byte, 1 or 0.
//! Exit status 0 on success, 2 for malformed input, 3 for oversize input, 4 when the
//! heap is exhausted, 5 on an I/O error, 101 on a panic.
#![no_std]
#![no_main]

extern crate alloc;

use core::alloc::{GlobalAlloc, Layout};
use core::arch::{asm, global_asm};
use core::cell::UnsafeCell;
use core::ffi::c_void;

const IN_CAP: usize = 1 << 20;
const HEAP_CAP: usize = 16 << 20;

// The kernel enters with `rsp` 16-byte aligned; `call` leaves the ABI's `rsp ≡ 8 (mod 16)`.
global_asm!(
    ".section .text._start,\"ax\",@progbits",
    ".globl _start",
    "_start:",
    "xor ebp, ebp",
    "call {main}",
    "ud2",
    main = sym harness_main,
);

fn sys_read(buf: &mut [u8]) -> isize {
    let ret: isize;
    // SAFETY: read(0, buf, len) writes at most `len` bytes into `buf`.
    unsafe {
        asm!("syscall", inlateout("rax") 0isize => ret, in("rdi") 0usize,
             in("rsi") buf.as_mut_ptr(), in("rdx") buf.len(),
             lateout("rcx") _, lateout("r11") _, options(nostack));
    }
    ret
}

fn sys_write(buf: &[u8]) -> isize {
    let ret: isize;
    // SAFETY: write(1, buf, len) only reads `buf`.
    unsafe {
        asm!("syscall", inlateout("rax") 1isize => ret, in("rdi") 1usize,
             in("rsi") buf.as_ptr(), in("rdx") buf.len(),
             lateout("rcx") _, lateout("r11") _, options(nostack, readonly));
    }
    ret
}

fn exit(code: i32) -> ! {
    // SAFETY: exit (60) does not return; the executable is single-threaded.
    unsafe {
        asm!("syscall", in("rax") 60usize, in("rdi") code as isize, options(noreturn, nostack));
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

// The memory routines the compiler calls. Volatile byte accesses keep each one a plain byte
// loop: LLVM neither vectorizes it nor rewrites it into a call to itself, and the Lean
// proofs (`HarnessX86.Mem*`) cover exactly these loops.

/// # Safety
/// `dst` and `src` are valid for `n` bytes and do not overlap.
#[no_mangle]
pub unsafe extern "C" fn memcpy(dst: *mut c_void, src: *const c_void, n: usize) -> *mut c_void {
    let d = dst.cast::<u8>();
    let s = src.cast::<u8>();
    let mut i = 0;
    while i < n {
        // SAFETY: `i < n`, both regions are valid for `n` bytes.
        unsafe { d.add(i).write_volatile(s.add(i).read_volatile()) };
        i += 1;
    }
    dst
}

/// # Safety
/// `dst` is valid for `n` bytes.
#[no_mangle]
pub unsafe extern "C" fn memset(dst: *mut c_void, c: i32, n: usize) -> *mut c_void {
    let d = dst.cast::<u8>();
    let mut i = 0;
    while i < n {
        // SAFETY: `i < n`, the region is valid for `n` bytes.
        unsafe { d.add(i).write_volatile(c as u8) };
        i += 1;
    }
    dst
}

/// # Safety
/// `a` and `b` are valid for `n` bytes.
#[no_mangle]
pub unsafe extern "C" fn memcmp(a: *const c_void, b: *const c_void, n: usize) -> i32 {
    let a = a.cast::<u8>();
    let b = b.cast::<u8>();
    let mut i = 0;
    while i < n {
        // SAFETY: `i < n`, both regions are valid for `n` bytes.
        let (x, y) = unsafe { (a.add(i).read_volatile(), b.add(i).read_volatile()) };
        if x != y {
            return i32::from(x) - i32::from(y);
        }
        i += 1;
    }
    0
}

/// `bcmp` (equality-only `memcmp`): LLVM lowers `==` on byte arrays to it (`slh_verify`'s
/// root comparison).
///
/// # Safety
/// `a` and `b` are valid for `n` bytes.
#[no_mangle]
pub unsafe extern "C" fn bcmp(a: *const c_void, b: *const c_void, n: usize) -> i32 {
    // SAFETY: forwarded precondition.
    unsafe { memcmp(a, b, n) }
}

/// `slhdsa` calls `bcmp`, not `memcmp`; this reference keeps `memcmp` (part of the
/// harness's C runtime surface) in the linked executable.
#[used]
static KEEP_MEMCMP: unsafe extern "C" fn(*const c_void, *const c_void, usize) -> i32 = memcmp;

fn write_all(mut buf: &[u8]) {
    while !buf.is_empty() {
        let n = sys_write(buf);
        if n <= 0 {
            exit(5);
        }
        buf = &buf[n.unsigned_abs()..];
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
                        write_all(&[u8::from(s::api::verify(m, sig, ctx, pk))]);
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
        len += n.unsigned_abs();
    }
    let input = &input[..len];
    let Some((&op, rest)) = input.split_first() else { exit(2) };
    let Some((&set, payload)) = rest.split_first() else { exit(2) };
    dispatch!(op, set, payload;
        0 => sha2_128s, 1 => sha2_128f, 2 => sha2_192s, 3 => sha2_192f, 4 => sha2_256s, 5 => sha2_256f,
        6 => shake_128s, 7 => shake_128f, 8 => shake_192s, 9 => shake_192f, 10 => shake_256s, 11 => shake_256f);
    exit(0)
}
