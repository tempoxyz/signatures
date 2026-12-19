//! Two-party test harness over ChaCha20-Poly1305 authenticated channels.
use crate::driver::dealer::Dealer;
use crate::driver::net::encrypted_chan_pair;
use crate::driver::party::Party;
use crate::driver::prg::os_entropy;
use std::sync::Arc;

/// Run two parties in parallel over fresh ChaCha20-Poly1305 authenticated channels.
pub fn run_pair<T0, T1, F0, F1>(f0: F0, f1: F1) -> (T0, T1)
where
    T0: Send,
    T1: Send,
    F0: FnOnce(&mut Party) -> T0 + Send,
    F1: FnOnce(&mut Party) -> T1 + Send,
{
    let dealer = Arc::new(Dealer::fresh());
    let session_key = os_entropy();
    let (c0, c1) = encrypted_chan_pair(&session_key).expect("encrypted channel init");
    let s0 = os_entropy();
    let s1 = os_entropy();
    let mut p0 = Party::new(0, Box::new(c0), dealer.clone(), s0);
    let mut p1 = Party::new(1, Box::new(c1), dealer, s1);
    std::thread::scope(|s| {
        let h0 = s.spawn(move || f0(&mut p0));
        let h1 = s.spawn(move || f1(&mut p1));
        (h0.join().unwrap(), h1.join().unwrap())
    })
}
