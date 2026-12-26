//! Link musl 1.2.5's `memcpy`, `memset` and `memcmp`, unmodified, from the `libc.a` that
//! rustc 1.98.1 bundles for `aarch64-unknown-linux-musl`.
//!
//! arm64-semantics' `VerifiedLibraries.Musl` proves these exact instruction words (a strong
//! definition here replaces compiler_builtins' weak ones). The objects are extracted the way
//! `VerifiedLibraries/Musl/Implementation/build.sh` does it: `ld.lld -r` with the symbols
//! undefined, so only their archive members are pulled in. `build-harness.sh` pins the
//! resulting ELF by hash, so a different `libc.a` cannot pass unnoticed.
use std::{env, path::PathBuf, process::Command};

fn main() {
    let rustc = env::var("RUSTC").unwrap();
    let sysroot = String::from_utf8(
        Command::new(&rustc).args(["--print", "sysroot"]).output().unwrap().stdout,
    )
    .unwrap();
    let sysroot = PathBuf::from(sysroot.trim());
    let host = env::var("HOST").unwrap();
    let libc = sysroot.join("lib/rustlib/aarch64-unknown-linux-musl/lib/self-contained/libc.a");
    assert!(
        libc.exists(),
        "missing {} (rustup target add aarch64-unknown-linux-musl)",
        libc.display()
    );
    let lld = sysroot.join(format!("lib/rustlib/{host}/bin/gcc-ld/ld.lld"));
    let out = PathBuf::from(env::var("OUT_DIR").unwrap()).join("musl_mem.o");
    let status = Command::new(&lld)
        .args(["-r", "--undefined=memcpy", "--undefined=memset", "--undefined=memcmp"])
        .arg(&libc)
        .arg("-o")
        .arg(&out)
        .status()
        .unwrap();
    assert!(status.success(), "ld.lld -r failed");
    println!("cargo:rustc-link-arg={}", out.display());
    println!("cargo:rerun-if-changed=build.rs");
}
