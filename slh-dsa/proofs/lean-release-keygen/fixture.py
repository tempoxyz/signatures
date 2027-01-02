#!/usr/bin/env python3
"""Compare a deterministic Gate B key pair to an independent SHAKE-128s computation."""
import hashlib
import os
from pathlib import Path
import shutil
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SEED = bytes(range(48))


def reference():
    sk, pk = SEED[:16], SEED[32:]

    def digest(kind, pair, height, index, msg):
        addr = struct.pack(">8I", 6, 0, 0, 0, kind, pair, height, index)
        return hashlib.shake_256(pk + addr + msg).digest(16)

    def leaf(i):
        chains = bytearray()
        for j in range(35):
            x = digest(5, i, j, 0, sk)
            for r in range(15):
                x = digest(0, i, j, r, x)
            chains.extend(x)
        return digest(1, i, 0, 0, chains)

    level = [leaf(i) for i in range(512)]
    for height in range(1, 10):
        level = [digest(2, 0, height, i // 2, level[i] + level[i + 1])
                 for i in range(0, len(level), 2)]
    return SEED + level[0], pk + level[0]


def gate():
    sponges = Path(os.environ["SPONGES_DIR"]).resolve()
    rev = subprocess.check_output(["git", "-C", sponges, "rev-parse", "HEAD"], text=True)
    if rev.strip() != "af5e998942768da49ab1abc1f825842e049946a7":
        raise ValueError("unexpected sponges revision")
    subprocess.run(["git", "-C", sponges, "diff", "--quiet", "HEAD", "--", "keccak"], check=True)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        for name in ("Cargo.toml", "Cargo.lock"):
            shutil.copy(HERE.parent / "extract-gate-b" / name, root)
        shutil.copytree(HERE.parent / "extract-gate-b" / "src", root / "src")
        manifest = root / "Cargo.toml"
        manifest.write_text("\n".join(
            f'keccak = {{ path = "{sponges}/keccak" }}' if line.startswith("keccak = ")
            else line.replace('path = "../.."', f'path = "{HERE.parent.parent}"')
            for line in manifest.read_text().splitlines()) + "\n")
        (root / "src/main.rs").write_text("""
use slh_dsa::{Shake128s, SigningKey};
use std::io::{self, Write};
fn main() {
    let seed: [u8; 48] = core::array::from_fn(|i| i as u8);
    let key = slh_dsa_gate_b::keygen(seed[..16].try_into().unwrap(),
        seed[16..32].try_into().unwrap(), seed[32..].try_into().unwrap());
    let direct = SigningKey::<Shake128s>::from_seed(&seed.into());
    assert_eq!(key.to_bytes(), direct.to_bytes());
    io::stdout().write_all(&key.to_bytes()).unwrap();
    io::stdout().write_all(&key.as_ref().to_bytes()).unwrap();
}
""")
        env = dict(os.environ, CARGO_TARGET_DIR=str(root / "target"))
        subprocess.run(["cargo", "update", "--offline", "-p", "keccak"], cwd=root, env=env, check=True)
        return subprocess.check_output(["cargo", "run", "--offline", "--locked", "--release"],
                                       cwd=root, env=env)


if __name__ == "__main__":
    secret, public = reference()
    if gate() != secret + public:
        raise SystemExit("key pair mismatch")
    print("SHAKE-128s fixture matched; PK =", public.hex())
