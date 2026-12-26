use std::io::Read;
fn main() {
    let mut input = Vec::new();
    std::io::stdin().read_to_end(&mut input).unwrap();
    let mut out = [0u8; 64];
    slhdsa::shake256::shake256(&input, &mut out);
    for b in out { print!("{b:02x}"); }
    println!();
}
