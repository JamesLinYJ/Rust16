//! Minimal single-segment DOS `.COM` utility built with `rust16` (`link16 --com`).
#![no_std]
#![no_main]

use dos16::{env, println, raw};

dos16::entry!(main);

fn main() -> u8 {
    let (maj, min) = env::dos_version();
    let psp = raw::psp_seg();
    let ds = raw::ds_seg();
    let args = env::args();
    println!(
        "TINY_COM DOS {}.{:02} psp={:04x} ds={:04x} args={}",
        maj,
        min,
        psp,
        ds,
        args.len()
    );
    for (i, arg) in args.iter().enumerate() {
        println!("arg[{}]={}", i, arg);
    }
    if maj >= 2 && psp != 0 && ds != 0 {
        println!("TINY_COM PASS");
        0
    } else {
        println!("TINY_COM FAIL");
        1
    }
}
