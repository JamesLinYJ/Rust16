fn main() {
    println!("cargo:rerun-if-changed=build.rs");
    println!(
        "cargo:rustc-env=LEVEL={}",
        std::env::var("OPT_LEVEL").unwrap()
    );
}
