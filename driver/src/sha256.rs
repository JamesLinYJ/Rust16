//! Pure-Rust FIPS 180-4 SHA-256 and minimal JSON string/array serialization.

const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

pub struct Sha256 {
    state: [u32; 8],
    buf: [u8; 64],
    buf_len: usize,
    total_len: u64,
}

impl Sha256 {
    pub fn new() -> Self {
        Self {
            state: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
                0x5be0cd19,
            ],
            buf: [0; 64],
            buf_len: 0,
            total_len: 0,
        }
    }

    pub fn update(&mut self, mut data: &[u8]) {
        self.total_len = self.total_len.wrapping_add(data.len() as u64);
        if self.buf_len > 0 {
            let take = (64 - self.buf_len).min(data.len());
            self.buf[self.buf_len..self.buf_len + take].copy_from_slice(&data[..take]);
            self.buf_len += take;
            data = &data[take..];
            if self.buf_len == 64 {
                let block = self.buf;
                self.compress(&block);
                self.buf_len = 0;
            }
        }
        while data.len() >= 64 {
            let mut block = [0u8; 64];
            block.copy_from_slice(&data[..64]);
            self.compress(&block);
            data = &data[64..];
        }
        if !data.is_empty() {
            self.buf[..data.len()].copy_from_slice(data);
            self.buf_len = data.len();
        }
    }

    pub fn finalize(mut self) -> [u8; 32] {
        let bit_len = self.total_len.wrapping_mul(8);
        self.update(&[0x80]);
        if self.buf_len > 56 {
            self.buf[self.buf_len..].fill(0);
            let block = self.buf;
            self.compress(&block);
            self.buf_len = 0;
        }
        self.buf[self.buf_len..56].fill(0);
        self.buf[56..64].copy_from_slice(&bit_len.to_be_bytes());
        let block = self.buf;
        self.compress(&block);

        let mut out = [0u8; 32];
        for (i, word) in self.state.iter().enumerate() {
            out[i * 4..i * 4 + 4].copy_from_slice(&word.to_be_bytes());
        }
        out
    }

    pub fn finalize_hex(self) -> String {
        let digest = self.finalize();
        let mut s = String::with_capacity(64);
        for b in digest {
            use std::fmt::Write;
            let _ = write!(&mut s, "{b:02x}");
        }
        s
    }

    fn compress(&mut self, block: &[u8; 64]) {
        let mut w = [0u32; 64];
        for i in 0..16 {
            w[i] = u32::from_be_bytes([
                block[i * 4],
                block[i * 4 + 1],
                block[i * 4 + 2],
                block[i * 4 + 3],
            ]);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16]
                .wrapping_add(s0)
                .wrapping_add(w[i - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.state;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = h
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(K[i])
                .wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);

            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }

        let vals = [a, b, c, d, e, f, g, h];
        for (dst, v) in self.state.iter_mut().zip(vals) {
            *dst = dst.wrapping_add(v);
        }
    }
}

pub fn json_string(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => {
                use std::fmt::Write;
                let _ = write!(&mut out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

pub fn json_string_array(items: &[String]) -> String {
    let mut out = String::from("[");
    for (i, item) in items.iter().enumerate() {
        if i > 0 {
            out.push(',');
        }
        out.push_str(&json_string(item));
    }
    out.push(']');
    out
}

fn parse_hex4(iter: &mut std::str::CharIndices<'_>) -> Option<u32> {
    let mut val = 0u32;
    for _ in 0..4 {
        let (_, ch) = iter.next()?;
        let digit = ch.to_digit(16)?;
        val = (val << 4) | digit;
    }
    Some(val)
}

fn parse_json_string_at(s: &str) -> Option<(String, usize)> {
    if !s.starts_with('"') {
        return None;
    }
    let mut iter = s[1..].char_indices();
    let mut out = String::new();
    while let Some((idx, ch)) = iter.next() {
        match ch {
            '"' => return Some((out, idx + 2)),
            '\\' => {
                let (_, esc) = iter.next()?;
                match esc {
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    '/' => out.push('/'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    'b' => out.push('\x08'),
                    'f' => out.push('\x0c'),
                    'u' => {
                        let code = parse_hex4(&mut iter)?;
                        if (0xD800..=0xDBFF).contains(&code) {
                            // High surrogate: decode UTF-16 surrogate pair `\uXXXX\uYYYY`.
                            let (_, slash) = iter.next()?;
                            let (_, u_ch) = iter.next()?;
                            if slash != '\\' || u_ch != 'u' {
                                return None;
                            }
                            let low = parse_hex4(&mut iter)?;
                            if !(0xDC00..=0xDFFF).contains(&low) {
                                return None;
                            }
                            let scalar = 0x10000 + (((code - 0xD800) << 10) | (low - 0xDC00));
                            out.push(char::from_u32(scalar)?);
                        } else {
                            out.push(char::from_u32(code)?);
                        }
                    }
                    other => out.push(other),
                }
            }
            other => out.push(other),
        }
    }
    None
}

// Delimiters are ASCII, so skipping an escaped byte never consumes part of
// a closing quote. Decode strings only when the caller requests their values.
fn skip_json_string(bytes: &[u8], mut i: usize) -> Option<usize> {
    debug_assert_eq!(bytes[i], b'"');
    i += 1;
    while let Some(&byte) = bytes.get(i) {
        i += 1;
        match byte {
            b'"' => return Some(i),
            b'\\' => i += 1,
            _ => {}
        }
    }
    None
}

fn skip_json_value(bytes: &[u8], mut i: usize) -> Option<usize> {
    while i < bytes.len() && bytes[i].is_ascii_whitespace() {
        i += 1;
    }
    if i >= bytes.len() {
        return None;
    }
    match bytes[i] {
        b'"' => skip_json_string(bytes, i),
        b'{' | b'[' => {
            let mut depth: usize = 0;
            while i < bytes.len() {
                match bytes[i] {
                    b'"' => {
                        i = skip_json_string(bytes, i)?;
                        continue;
                    }
                    b'{' | b'[' => depth += 1,
                    b'}' | b']' => {
                        depth -= 1;
                        if depth == 0 {
                            return Some(i + 1);
                        }
                    }
                    _ => {}
                }
                i += 1;
            }
            None
        }
        _ => {
            while i < bytes.len()
                && !matches!(bytes[i], b',' | b'}' | b']')
                && !bytes[i].is_ascii_whitespace()
            {
                i += 1;
            }
            Some(i)
        }
    }
}

/// Borrow a top-level JSON value. Skip nested values before comparing the
/// next key, so fields in Cargo's target object cannot shadow artifact fields.
fn json_field<'a>(json: &'a str, key: &str) -> Option<&'a str> {
    let mut rest = json.trim_start().strip_prefix('{')?.trim_start();
    loop {
        let (name, len) = parse_json_string_at(rest)?;
        rest = rest[len..].trim_start().strip_prefix(':')?.trim_start();
        let end = skip_json_value(rest.as_bytes(), 0)?;
        if name == key {
            return Some(&rest[..end]);
        }
        rest = rest[end..].trim_start().strip_prefix(',')?.trim_start();
    }
}

pub fn extract_json_string_field(json: &str, key: &str) -> Option<String> {
    parse_json_string_at(json_field(json, key)?).map(|(v, _)| v)
}

/// Borrow the values in an array, including nested objects such as resource
/// descriptions. The authoritative syntax check remains with the linker.
pub fn json_array_field<'a>(json: &'a str, key: &str) -> Option<Vec<&'a str>> {
    let mut rest = json_field(json, key)?.strip_prefix('[')?.trim_start();
    let mut items = Vec::new();
    while !rest.starts_with(']') {
        let end = skip_json_value(rest.as_bytes(), 0)?;
        if end == 0 {
            return None;
        }
        items.push(&rest[..end]);
        rest = rest[end..].trim_start();
        if !rest.starts_with(']') {
            rest = rest.strip_prefix(',')?.trim_start();
        }
    }
    Some(items)
}

pub fn extract_json_string_array_field(json: &str, key: &str) -> Option<Vec<String>> {
    json_array_field(json, key)?
        .into_iter()
        .map(|entry| parse_json_string_at(entry).map(|(val, _)| val))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha256_nist_vectors() {
        let empty = Sha256::new().finalize_hex();
        assert_eq!(
            empty,
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
        );

        let mut h = Sha256::new();
        h.update(b"abc");
        assert_eq!(
            h.finalize_hex(),
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );

        let mut h2 = Sha256::new();
        h2.update(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq");
        assert_eq!(
            h2.finalize_hex(),
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
        );
    }

    #[test]
    fn json_escaping_and_extraction() {
        let arr = json_string_array(&[
            r"-Ldependency=C:\Users\test-user\sysroot".into(),
            r#"--cfg=rust16_cpu="8086""#.into(),
        ]);
        assert_eq!(
            arr,
            r#"["-Ldependency=C:\\Users\\test-user\\sysroot","--cfg=rust16_cpu=\"8086\""]"#
        );

        let line = r#"{"reason":"compiler-artifact","executable":"C:\\foo\\bar\\prog.exe"}"#;
        assert_eq!(
            extract_json_string_field(line, "reason").as_deref(),
            Some("compiler-artifact")
        );
        assert_eq!(
            extract_json_string_field(line, "executable").as_deref(),
            Some(r"C:\foo\bar\prog.exe")
        );
        let null_line = r#"{"reason":"compiler-artifact","executable":null}"#;
        assert_eq!(extract_json_string_field(null_line, "executable"), None);
    }

    #[test]
    fn json_extraction_ignores_nested_and_string_decoy_keys() {
        // Decoy `"executable":` inside nested object AND inside an earlier string value!
        let tricky = r#"{"reason":"compiler-artifact","note":"decoy \"executable\":\"bad.exe\"","target":{"executable":"nested.exe","kinds":["bin"]},"executable" : "C:\\path with spaces\\real.exe"}"#;
        assert_eq!(
            extract_json_string_field(tricky, "executable").as_deref(),
            Some(r"C:\path with spaces\real.exe")
        );
        let only_nested = r#"{"reason":"compiler-artifact","target":{"executable":"nested.exe"}}"#;
        assert_eq!(extract_json_string_field(only_nested, "executable"), None);
        let surrogate = r#"{"executable":"C:\\\uD83D\uDE00\\app.exe"}"#;
        assert_eq!(
            extract_json_string_field(surrogate, "executable").as_deref(),
            Some("C:\\😀\\app.exe")
        );
        let cdylib = r#"{"reason":"compiler-artifact","executable":null,"filenames":["C:\\out\\vbesvga.so","C:\\out\\vbesvga.d"]}"#;
        assert_eq!(
            extract_json_string_array_field(cdylib, "filenames"),
            Some(vec![
                r"C:\out\vbesvga.so".into(),
                r"C:\out\vbesvga.d".into()
            ])
        );
    }
}
