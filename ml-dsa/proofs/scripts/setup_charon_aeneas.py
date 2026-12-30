#!/usr/bin/env python3
"""Ensure pinned Charon + patched Aeneas binaries exist under <proofs_dir>/.tools/aeneas.

Usage:
    python3 -I -B ml-dsa/proofs/scripts/setup_charon_aeneas.py --proofs-dir ml-dsa/proofs [--cache-dir ~/.cache/charon-aeneas] [--check]

Standardizes setup in stdlib-only Python 3:
- If <proofs_dir>/.tools/aeneas/{bin/aeneas,charon/bin/charon,charon/bin/charon-driver} already exist, verifies them.
- Otherwise restores from --cache-dir if populated, or builds pinned Charon (9e193f03) + patched Aeneas from source and populates --cache-dir.
- Always ensures the Charon runtime Rust toolchain (nightly-2026-09-17) is installed when not in --check mode.
"""
from __future__ import annotations

import argparse
import os
import pathlib
import shutil
import subprocess
import sys

CHARON_URL = "https://github.com/AeneasVerif/charon.git"
CHARON_REV = "9e193f0317dacc822cc864c1798b117c70dcf7df"
CHARON_TOOLCHAIN = "nightly-2026-09-17"


def run(cmd: list[str], cwd: pathlib.Path | None = None, env: dict[str, str] | None = None) -> None:
    print(f"+ {' '.join(cmd)}", flush=True)
    subprocess.run(cmd, cwd=cwd, env=env, check=True)


def bins_ready(aeneas_dir: pathlib.Path) -> bool:
    return all(
        os.access(p, os.X_OK)
        for p in (
            aeneas_dir / "bin" / "aeneas",
            aeneas_dir / "charon" / "bin" / "charon",
            aeneas_dir / "charon" / "bin" / "charon-driver",
        )
    )


def restore_from_cache(cache_dir: pathlib.Path, aeneas_dir: pathlib.Path) -> bool:
    cached = [
        (cache_dir / "aeneas", aeneas_dir / "bin" / "aeneas"),
        (cache_dir / "charon", aeneas_dir / "charon" / "bin" / "charon"),
        (cache_dir / "charon-driver", aeneas_dir / "charon" / "bin" / "charon-driver"),
    ]
    if not all(src.is_file() for src, _ in cached):
        return False
    for src, dst in cached:
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)
        dst.chmod(0o755)
    print(f"Restored Charon + Aeneas binaries from {cache_dir}", flush=True)
    return True


def save_to_cache(cache_dir: pathlib.Path, aeneas_dir: pathlib.Path) -> None:
    cache_dir.mkdir(parents=True, exist_ok=True)
    for src, name in (
        (aeneas_dir / "bin" / "aeneas", "aeneas"),
        (aeneas_dir / "charon" / "bin" / "charon", "charon"),
        (aeneas_dir / "charon" / "bin" / "charon-driver", "charon-driver"),
    ):
        dst = cache_dir / name
        shutil.copy2(src, dst)
        dst.chmod(0o755)
    print(f"Saved Charon + Aeneas binaries to {cache_dir}", flush=True)


def ensure_charon_toolchain() -> None:
    res = subprocess.run(
        ["rustup", "toolchain", "list"],
        text=True,
        capture_output=True,
        check=True,
    )
    if CHARON_TOOLCHAIN not in res.stdout:
        run(
            [
                "rustup",
                "toolchain",
                "install",
                CHARON_TOOLCHAIN,
                "--profile",
                "minimal",
                "--component",
                "rustc-dev,llvm-tools,rust-src,rustfmt",
            ]
        )


def build_from_source(aeneas_dir: pathlib.Path) -> None:
    ensure_charon_toolchain()
    charon_dir = aeneas_dir / "charon"
    if not (charon_dir / ".git").exists():
        if charon_dir.exists():
            shutil.rmtree(charon_dir)
        run(["git", "clone", "--quiet", CHARON_URL, str(charon_dir)])
    run(["git", "-C", str(charon_dir), "fetch", "--quiet", "origin", CHARON_REV])
    run(["git", "-C", str(charon_dir), "checkout", "--quiet", CHARON_REV])
    charon_env = os.environ.copy()
    charon_env.pop("RUSTFLAGS", None)
    charon_env.pop("CARGO_ENCODED_RUSTFLAGS", None)
    charon_env.pop("RUSTUP_TOOLCHAIN", None)
    charon_env["CARGO_PROFILE_RELEASE_DEBUG"] = "false"
    # Build only charon + charon-driver with --no-default-features --features rustc so
    # the optional minirust/miniutil workspace crates (which fail on nightly-2026-09-17
    # with an Unpin recursion overflow) are skipped.
    run(
        [
            "cargo",
            f"+{CHARON_TOOLCHAIN}",
            "build",
            "--release",
            "--locked",
            "--no-default-features",
            "--features",
            "rustc",
            "--bin",
            "charon",
            "--bin",
            "charon-driver",
        ],
        cwd=charon_dir / "charon",
        env=charon_env,
    )
    (charon_dir / "bin").mkdir(parents=True, exist_ok=True)
    for bin_name in ("charon", "charon-driver"):
        shutil.copy2(charon_dir / "charon" / "target" / "release" / bin_name, charon_dir / "bin" / bin_name)
        (charon_dir / "bin" / bin_name).chmod(0o755)

    # Build OCaml Aeneas binary using opam + dune.
    if shutil.which("opam") is None:
        run(["sudo", "apt-get", "update"])
        run(
            [
                "sudo",
                "apt-get",
                "install",
                "-y",
                "--no-install-recommends",
                "opam",
                "m4",
                "libgmp-dev",
                "pkg-config",
            ]
        )
    opam_root = pathlib.Path.home() / ".opam"
    if not opam_root.exists():
        run(["opam", "init", "--bare", "--disable-sandboxing", "--yes"])
    switches = subprocess.run(["opam", "switch", "list", "-s"], text=True, capture_output=True, check=True).stdout.splitlines()
    if "aeneas-5.3" not in switches:
        run(["opam", "switch", "create", "aeneas-5.3", "ocaml-base-compiler.5.3.0", "--yes"])

    opam_env_out = subprocess.run(
        ["opam", "env", "--switch=aeneas-5.3", "--set-switch", "--shell=sh"],
        text=True,
        capture_output=True,
        check=True,
    ).stdout
    env = os.environ.copy()
    for line in opam_env_out.splitlines():
        if "=" in line and not line.startswith("export "):
            k, v = line.split("=", 1)
            v = v.split(";")[0].strip().strip("'").strip('"')
            env[k.strip()] = v

    run(["opam", "install", "--yes", "dune", "menhir", "ocamlgraph", "ppx_deriving", "ppx_deriving_hash", "ppx_deriving_yojson", "ppxlib", "zarith", "visitors", "easy_logging", "logs", "calendar", "domainslib", "progress", "unionFind", "yojson", "core_unix"], env=env)
    run(["dune", "build"], cwd=charon_dir, env=env)
    run(["dune", "build"], cwd=aeneas_dir / "src", env=env)
    (aeneas_dir / "bin").mkdir(parents=True, exist_ok=True)
    shutil.copy2(aeneas_dir / "src" / "_build" / "default" / "main.exe", aeneas_dir / "bin" / "aeneas")
    (aeneas_dir / "bin" / "aeneas").chmod(0o755)


def main() -> int:
    ap = argparse.ArgumentParser(description="Setup pinned Charon + patched Aeneas binaries.")
    ap.add_argument("--proofs-dir", required=True, help="Path to ml-dsa/proofs or slh-dsa/proofs")
    ap.add_argument("--cache-dir", default=str(pathlib.Path.home() / ".cache" / "charon-aeneas"))
    ap.add_argument("--check", action="store_true", help="Fail if binaries are missing instead of building")
    args = ap.parse_args()

    proofs_dir = pathlib.Path(args.proofs_dir).resolve()
    aeneas_dir = proofs_dir / ".tools" / "aeneas"
    cache_dir = pathlib.Path(args.cache_dir).expanduser().resolve()

    if bins_ready(aeneas_dir):
        print(f"OK: Charon + Aeneas binaries ready under {aeneas_dir}")
        return 0
    if args.check:
        print(f"FAIL: Charon + Aeneas binaries missing under {aeneas_dir}", file=sys.stderr)
        return 1

    ensure_charon_toolchain()
    if not restore_from_cache(cache_dir, aeneas_dir):
        build_from_source(aeneas_dir)
        save_to_cache(cache_dir, aeneas_dir)

    if not bins_ready(aeneas_dir):
        print(f"FAIL: Charon + Aeneas binaries still missing after setup under {aeneas_dir}", file=sys.stderr)
        return 1
    print(f"OK: Charon + Aeneas binaries ready under {aeneas_dir}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
