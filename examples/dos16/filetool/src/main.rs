//! Real DOS CLI file utility built with `dos16`:
//!   FILETOOL create <FILE> <TEXT...>
//!   FILETOOL cat <FILE>
//!   FILETOOL wc <FILE>
//!   FILETOOL copy <SRC> <DST>
//!   FILETOOL ls [PATTERN]
//!   FILETOOL rm <FILE>
//!   FILETOOL mv <SRC> <DST>
//!   FILETOOL selftest
//!   FILETOOL panic
#![no_std]
#![no_main]

use dos16::fs::{self, DosError, File, SeekFrom};
use dos16::{env, eprintln, io, println};

dos16::entry!(main);

fn cmd_create(args: &env::Args) -> Result<u8, DosError> {
    let Some(path) = args.get(1) else {
        eprintln!("usage: filetool create <FILE> <TEXT...>");
        return Ok(2);
    };
    {
        let mut f = File::create(path)?;
        let mut i = 2usize;
        while i < args.len() {
            if i > 2 {
                f.write_all(b" ")?;
            }
            if let Some(part) = args.get(i) {
                f.write_all(part.as_bytes())?;
            }
            i += 1;
        }
        f.write_all(b"\r\n")?;
        // File drops here and auto-closes via INT 21h/3Eh.
    }
    let mut verify = File::open(path)?;
    let size = verify.file_size()?;
    println!("created {} ({} bytes)", path, size);
    Ok(0)
}

fn cmd_cat(args: &env::Args) -> Result<u8, DosError> {
    let Some(path) = args.get(1) else {
        eprintln!("usage: filetool cat <FILE>");
        return Ok(2);
    };
    let mut f = File::open(path)?;
    let out = io::stdout();
    let mut buf = [0u8; 256];
    loop {
        let n = f.read(&mut buf)?;
        if n == 0 {
            break;
        }
        out.write_all(&buf[..n])?;
    }
    Ok(0)
}

fn cmd_wc(args: &env::Args) -> Result<u8, DosError> {
    let Some(path) = args.get(1) else {
        eprintln!("usage: filetool wc <FILE>");
        return Ok(2);
    };
    let mut f = File::open(path)?;
    let mut buf = [0u8; 256];
    let mut lines = 0u32;
    let mut words = 0u32;
    let mut bytes = 0u32;
    let mut in_word = false;

    loop {
        let n = f.read(&mut buf)?;
        if n == 0 {
            break;
        }
        bytes += n as u32;
        for &b in &buf[..n] {
            if b == b'\n' {
                lines += 1;
            }
            let ws = matches!(b, b' ' | b'\t' | b'\r' | b'\n');
            if ws {
                in_word = false;
            } else if !in_word {
                in_word = true;
                words += 1;
            }
        }
    }
    println!("{} {} {} {}", lines, words, bytes, path);
    Ok(0)
}

fn cmd_copy(args: &env::Args) -> Result<u8, DosError> {
    let (Some(src), Some(dst)) = (args.get(1), args.get(2)) else {
        eprintln!("usage: filetool copy <SRC> <DST>");
        return Ok(2);
    };
    let mut total = 0u32;
    {
        let mut reader = File::open(src)?;
        let mut writer = File::create(dst)?;
        let mut buf = [0u8; 256];
        loop {
            let n = reader.read(&mut buf)?;
            if n == 0 {
                break;
            }
            writer.write_all(&buf[..n])?;
            total += n as u32;
        }
        // Both reader and writer close automatically on Drop here.
    }
    println!("copied {} bytes from {} to {}", total, src, dst);
    Ok(0)
}

fn cmd_ls(args: &env::Args) -> Result<u8, DosError> {
    let pattern = args.get(1).unwrap_or("*.*");
    let mut count = 0u16;
    for item in fs::read_dir(pattern)? {
        let entry = item?;
        let kind = if entry.is_dir() { "DIR" } else { "FILE" };
        println!("{:<12} {:>8} {}", entry.name(), entry.size(), kind);
        count += 1;
    }
    println!("total {} entries", count);
    Ok(0)
}

fn cmd_rm(args: &env::Args) -> Result<u8, DosError> {
    let Some(path) = args.get(1) else {
        eprintln!("usage: filetool rm <FILE>");
        return Ok(2);
    };
    fs::remove_file(path)?;
    println!("removed {}", path);
    Ok(0)
}

fn cmd_mv(args: &env::Args) -> Result<u8, DosError> {
    let (Some(src), Some(dst)) = (args.get(1), args.get(2)) else {
        eprintln!("usage: filetool mv <SRC> <DST>");
        return Ok(2);
    };
    fs::rename(src, dst)?;
    println!("renamed {} -> {}", src, dst);
    Ok(0)
}

fn cmd_selftest() -> Result<u8, DosError> {
    let src = "FT_SRC.TMP";
    let dst = "FT_DST.TMP";
    let ren = "FT_REN.TMP";
    let _ = fs::remove_file(src);
    let _ = fs::remove_file(dst);
    let _ = fs::remove_file(ren);

    let payload = b"first line\r\nsecond line here\r\n";
    {
        let mut f = File::create(src)?;
        f.write_all(payload)?;
        // Drop auto-closes `f`.
    }

    // Verify 0-byte write does NOT truncate an existing file at offset 0.
    {
        let mut f = File::open_mode(src, fs::OpenMode::ReadWrite)?;
        if f.write(&[])? != 0 {
            eprintln!("empty write returned non-zero");
            return Ok(9);
        }
        if f.file_size()? != payload.len() as u32 {
            eprintln!("empty write truncated file");
            return Ok(9);
        }
    }

    // Reopen, check size, seek, and verify exact bytes.
    let mut read_buf = [0u8; 64];
    {
        let mut f = File::open(src)?;
        let size = f.file_size()?;
        if size != payload.len() as u32 {
            eprintln!("size mismatch: got {} expected {}", size, payload.len());
            return Ok(10);
        }
        let pos = f.seek(SeekFrom::Start(6))?;
        if pos != 6 {
            eprintln!("seek failed: got {}", pos);
            return Ok(11);
        }
        let mut tail = [0u8; 4];
        let n = f.read_to_buf(&mut tail)?;
        if n != 4 || &tail != b"line" {
            eprintln!("seek read mismatch");
            return Ok(12);
        }
        f.seek(SeekFrom::Start(0))?;
        let n = f.read_to_buf(&mut read_buf)?;
        if n != payload.len() || &read_buf[..n] != payload {
            eprintln!("full read mismatch");
            return Ok(13);
        }
    }

    // Copy to second file and check moved + interleaved read_dir iterators.
    fs::write_file(dst, &read_buf[..payload.len()])?;
    let mut it1 = fs::read_dir("FT_*.TMP")?;
    let mut it2 = fs::read_dir("FT_*.TMP")?;
    let mut found_src = false;
    let mut found_dst = false;
    let mut count2 = 0u8;
    loop {
        let a = it1.next();
        let b = it2.next();
        if let Some(item) = a {
            let entry = item?;
            if entry.name() == src && entry.size() == payload.len() as u32 {
                found_src = true;
            }
            if entry.name() == dst && entry.size() == payload.len() as u32 {
                found_dst = true;
            }
        }
        if let Some(item) = b {
            let _ = item?;
            count2 += 1;
        }
        if a.is_none() && b.is_none() {
            break;
        }
    }
    if !found_src || !found_dst || count2 < 2 {
        eprintln!(
            "read_dir failed: src={} dst={} count2={}",
            found_src, found_dst, count2
        );
        return Ok(14);
    }

    // Rename dst -> ren, verify existence and delete both.
    fs::rename(dst, ren)?;
    if fs::exists(dst) || !fs::exists(ren) {
        eprintln!("rename verification failed");
        return Ok(15);
    }
    fs::remove_file(src)?;
    fs::remove_file(ren)?;
    if fs::exists(src) || fs::exists(ren) {
        eprintln!("remove_file verification failed");
        return Ok(16);
    }

    println!("FILETOOL SELFTEST PASS");
    Ok(0)
}

fn main() -> Result<u8, DosError> {
    let args = env::args();
    let Some(cmd) = args.get(0) else {
        eprintln!("usage: filetool <create|cat|wc|copy|ls|rm|mv|selftest|panic> [args...]");
        return Ok(2);
    };
    if cmd.eq_ignore_ascii_case("create") {
        cmd_create(&args)
    } else if cmd.eq_ignore_ascii_case("cat") {
        cmd_cat(&args)
    } else if cmd.eq_ignore_ascii_case("wc") {
        cmd_wc(&args)
    } else if cmd.eq_ignore_ascii_case("copy") {
        cmd_copy(&args)
    } else if cmd.eq_ignore_ascii_case("ls") {
        cmd_ls(&args)
    } else if cmd.eq_ignore_ascii_case("rm") {
        cmd_rm(&args)
    } else if cmd.eq_ignore_ascii_case("mv") {
        cmd_mv(&args)
    } else if cmd.eq_ignore_ascii_case("selftest") {
        cmd_selftest()
    } else if cmd.eq_ignore_ascii_case("panic") {
        panic!("deliberate filetool panic test ({})", 42u16);
    } else {
        eprintln!("unknown subcommand: {}", cmd);
        Ok(2)
    }
}
