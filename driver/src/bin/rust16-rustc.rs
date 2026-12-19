//! Standalone `rust16-rustc` single-file 16-bit DOS compiler driver entrypoint.

#![allow(dead_code)]

#[path = "../main.rs"]
mod cli;

use cli::{archive, builder, patch, paths, sha256, toolchain};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(cli::run_rustc_entrypoint(&args));
}
