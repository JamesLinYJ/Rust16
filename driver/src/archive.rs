//! Write portable System V `ar` archives containing rustc's `.rmeta` member.
//! Pure-Rust replacement for `scripts/metadata-archive.py`.

use std::fs;
use std::path::{Path, PathBuf};

/// Maximum payload length representable in a 10-byte ASCII decimal SysV `ar` size field.
pub const MAX_AR_MEMBER_SIZE: usize = 9_999_999_999;

/// Pack a `.rmeta` file into a sibling `.rlib` System V `ar` archive.
pub fn pack_metadata_rlib(rmeta_path: &Path) -> Result<PathBuf, String> {
    let data = fs::read(rmeta_path)
        .map_err(|e| format!("reading metadata {}: {e}", rmeta_path.display()))?;
    if data.len() > MAX_AR_MEMBER_SIZE {
        return Err(format!(
            "metadata {} ({} bytes) exceeds System V ar 10-digit size field",
            rmeta_path.display(),
            data.len()
        ));
    }
    let archive = build_metadata_archive(&data);
    let rlib_path = rmeta_path.with_extension("rlib");
    fs::write(&rlib_path, &archive)
        .map_err(|e| format!("writing rlib {}: {e}", rlib_path.display()))?;
    Ok(rlib_path)
}

pub fn build_metadata_archive(data: &[u8]) -> Vec<u8> {
    assert!(
        data.len() <= MAX_AR_MEMBER_SIZE,
        "SysV ar member size {} exceeds 10-digit decimal field",
        data.len()
    );
    let header = format!(
        "!<arch>\n{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n",
        "lib.rmeta/",
        0,
        0,
        0,
        "644",
        data.len()
    );
    let mut out = Vec::with_capacity(header.len() + data.len() + 1);
    out.extend_from_slice(header.as_bytes());
    out.extend_from_slice(data);
    if !data.len().is_multiple_of(2) {
        out.push(b'\n');
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn archive_header_and_padding() {
        let even = build_metadata_archive(b"abcd");
        assert!(even.starts_with(
            b"!<arch>\nlib.rmeta/      0           0     0     644     4         `\n"
        ));
        assert_eq!(even.len(), 8 + 60 + 4);
        assert_eq!(&even[68..], b"abcd");

        let odd = build_metadata_archive(b"abc");
        assert_eq!(odd.len(), 8 + 60 + 3 + 1);
        assert_eq!(&odd[68..], b"abc\n");
    }
}
