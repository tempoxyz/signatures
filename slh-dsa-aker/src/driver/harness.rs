//! Two-party test harness over Noise XX (`Noise_XX_25519_ChaChaPoly_BLAKE2s`)
//! authenticated channels with isolated per-party preprocessing dealers.
use crate::driver::dealer::Dealer;
use crate::driver::net::encrypted_chan_pair;
use crate::driver::party::{Clean, Party};
use crate::driver::prg::os_entropy;
use zeroize::Zeroizing;

/// Run two parties in parallel over fresh Noise XX authenticated channels with isolated `PartyDealer`s.
pub fn run_pair<T0, T1, F0, F1>(f0: F0, f1: F1) -> (T0, T1)
where
    T0: Send,
    T1: Send,
    F0: FnOnce(&mut Party<Clean>) -> T0 + Send,
    F1: FnOnce(&mut Party<Clean>) -> T1 + Send,
{
    let (d0, d1) = Dealer::fresh().split();
    let (c0, c1) = encrypted_chan_pair().expect("Noise XX channel handshake");
    let s0 = Zeroizing::new(os_entropy());
    let s1 = Zeroizing::new(os_entropy());
    let mut p0 = Party::new(Box::new(c0), d0, *s0);
    let mut p1 = Party::new(Box::new(c1), d1, *s1);
    std::thread::scope(|s| {
        let h0 = s.spawn(move || f0(&mut p0));
        let h1 = s.spawn(move || f1(&mut p1));
        (h0.join().unwrap(), h1.join().unwrap())
    })
}
