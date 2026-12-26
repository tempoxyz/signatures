use std::io::{Read, Write};
use std::process::exit;

fn ctx_msg(rest: &[u8]) -> (&[u8], &[u8]) {
    let Some((&len, rest)) = rest.split_first() else { exit(2) };
    let Some((ctx, m)) = rest.split_at_checked(len as usize) else { exit(2) };
    (ctx, m)
}

macro_rules! dispatch {
    ($op:expr, $set:expr, $payload:expr, $out:expr; $($i:literal => $name:ident),*) => {
        match $set {
            $($i => {
                use slhdsa::$name as s;
                use s::params::{N, PK_BYTES, SEED_BYTES, SK_BYTES};
                match $op {
                    0 => {
                        let Ok(seeds) = <&[u8; SEED_BYTES]>::try_from($payload) else { exit(2) };
                        let mut sk = [0u8; SK_BYTES];
                        let mut pk = [0u8; PK_BYTES];
                        s::keygen(seeds, &mut sk, &mut pk);
                        $out.extend_from_slice(&sk);
                        $out.extend_from_slice(&pk);
                    }
                    1 => {
                        let Some((sk, rest)) = $payload.split_first_chunk::<SK_BYTES>() else { exit(2) };
                        let Some((addrnd, rest)) = rest.split_first_chunk::<N>() else { exit(2) };
                        let (ctx, m) = ctx_msg(rest);
                        let Some(sig) = s::sign(m, ctx, sk, addrnd) else { exit(2) };
                        $out.extend_from_slice(&sig);
                    }
                    2 => {
                        let Some((pk, rest)) = $payload.split_first_chunk::<PK_BYTES>() else { exit(2) };
                        let Some((sig, rest)) = rest.split_at_checked(s::params::SIG_BYTES) else { exit(2) };
                        let (ctx, m) = ctx_msg(rest);
                        $out.push(s::verify(m, sig, ctx, pk) as u8);
                    }
                    _ => exit(2),
                }
            })*
            _ => exit(2),
        }
    };
}

fn main() {
    let mut input = Vec::new();
    std::io::stdin().read_to_end(&mut input).unwrap();
    if input.len() >= 1 << 20 { exit(3) }
    let Some((&op, rest)) = input.split_first() else { exit(2) };
    let Some((&set, payload)) = rest.split_first() else { exit(2) };
    let mut out = Vec::new();
    dispatch!(op, set, payload, out;
        0 => sha2_128s, 1 => sha2_128f, 2 => sha2_192s, 3 => sha2_192f, 4 => sha2_256s, 5 => sha2_256f,
        6 => shake_128s, 7 => shake_128f, 8 => shake_192s, 9 => shake_192f, 10 => shake_256s, 11 => shake_256f);
    std::io::stdout().write_all(&out).unwrap();
}
