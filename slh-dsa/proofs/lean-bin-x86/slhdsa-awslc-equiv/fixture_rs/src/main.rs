#![no_std]
#![no_main]

use core::panic::PanicInfo;

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    loop {}
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn rc_slhdsa_adrs_wots(
    adrs: &mut [u8; 32],
    layer: u32,
    tree: u64,
    key_pair: u32,
    chain: u32,
    hash: u32,
) {
    adrs[0..4].copy_from_slice(&layer.to_be_bytes());
    adrs[4..8].copy_from_slice(&0u32.to_be_bytes());
    adrs[8..16].copy_from_slice(&tree.to_be_bytes());
    adrs[16..20].copy_from_slice(&0u32.to_be_bytes());
    adrs[20..24].copy_from_slice(&key_pair.to_be_bytes());
    adrs[24..28].copy_from_slice(&chain.to_be_bytes());
    adrs[28..32].copy_from_slice(&hash.to_be_bytes());
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn rc_slhdsa_adrs_fors(
    adrs: &mut [u8; 32],
    tree: u64,
    key_pair: u32,
    height: u32,
    index: u32,
) {
    adrs[0..4].copy_from_slice(&0u32.to_be_bytes());
    adrs[4..8].copy_from_slice(&0u32.to_be_bytes());
    adrs[8..16].copy_from_slice(&tree.to_be_bytes());
    adrs[16..20].copy_from_slice(&3u32.to_be_bytes());
    adrs[20..24].copy_from_slice(&key_pair.to_be_bytes());
    adrs[24..28].copy_from_slice(&height.to_be_bytes());
    adrs[28..32].copy_from_slice(&index.to_be_bytes());
}

#[unsafe(no_mangle)]
pub extern "C" fn _start() -> ! {
    loop {}
}
