use std::{env, fs, path::PathBuf};

fn main() {
    let out_dir = PathBuf::from(env::var("OUT_DIR").expect("OUT_DIR"));
    fs::write(
        out_dir.join("generated.rs"),
        "pub const BUILD_RS_CODE: u16 = 777;\n",
    )
    .expect("write generated.rs");
    println!("cargo:rustc-check-cfg=cfg(has_build_rs)");
    println!("cargo:rustc-cfg=has_build_rs");
    println!("cargo:rerun-if-changed=build.rs");
}
