use rust16::host_link::{IcfMode, LinkOptions, OutputFormat, link_files};
use rust16::hybrid::{HybridOptions, link_hybrid_files};
use rust16::win16_ne::{NeLinkOptions, link_ne_files};
use rust16::win386_le::{LeLinkOptions, link_le_files};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut opts = LinkOptions::default();
    let mut hybrid = false;
    let mut ne_mode = false;
    let mut le_mode = false;
    let mut def_path: Option<String> = None;
    let mut res_path: Option<String> = None;
    let mut hybrid_opts = HybridOptions::default();
    let mut inputs = Vec::new();
    let mut output: Option<String> = None;

    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "-o" => {
                i += 1;
                if i >= args.len() || output.is_some() {
                    eprintln!(
                        "link16 error 43: usage: rust16-link [--com] [--extended] [--split-dgroup] [--gc] [--stats] [--stats-top] [--min-stack N] [--stack-top OFFSET] OBJ... -o OUT | --hybrid PROG16.EXE PROG32.{{ELF|BIN}} -o OUT | --ne --def FILE.DEF [--res MANIFEST.JSON] OBJ... -o OUT | --le --def FILE.DEF [--res MANIFEST.JSON] VXD.ELF -o OUT"
                    );
                    std::process::exit(43);
                }
                output = Some(args[i].clone());
            }
            "--hybrid" => {
                hybrid = true;
            }
            "--ne" => {
                ne_mode = true;
            }
            "--le" => {
                le_mode = true;
            }
            "--def" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("link16 error 43: --def requires a .DEF file path");
                    std::process::exit(43);
                };
                def_path = Some(val.clone());
            }
            "--res" => {
                i += 1;
                let Some(val) = args.get(i) else {
                    eprintln!("link16 error 43: --res requires a res_manifest.json path");
                    std::process::exit(43);
                };
                res_path = Some(val.clone());
            }
            flag if flag.starts_with("--def=") => {
                def_path = Some(flag["--def=".len()..].to_string());
            }
            flag if flag.starts_with("--res=") => {
                res_path = Some(flag["--res=".len()..].to_string());
            }
            "--bss32" => {
                i += 1;
                let Some(val) = args.get(i).and_then(|s| s.parse::<u32>().ok()) else {
                    eprintln!("link16 error 43: --bss32 requires a u32 byte count");
                    std::process::exit(43);
                };
                hybrid_opts.bss32 = val;
            }
            "--xms-reserve-kb" => {
                i += 1;
                let Some(val) = args.get(i).and_then(|s| s.parse::<u16>().ok()) else {
                    eprintln!("link16 error 43: --xms-reserve-kb requires a u16 KiB count");
                    std::process::exit(43);
                };
                hybrid_opts.xms_reserve_kb = val;
            }
            "--com" => {
                opts.format = OutputFormat::Com;
            }
            "--extended" => {
                opts.force_extended = true;
            }
            "--split-dgroup" => {
                opts.split_dgroup = true;
            }
            "--gc" => {
                opts.gc = true;
            }
            "--icf" | "--icf=safe" => {
                opts.icf = IcfMode::Safe;
            }
            "--icf=all" => {
                opts.icf = IcfMode::All;
            }
            "--icf=none" | "--no-icf" => {
                opts.icf = IcfMode::None;
            }
            "--stats" => {
                opts.show_stats = true;
            }
            "--stats-top" => {
                opts.show_stats = true;
                opts.show_stats_top = true;
            }
            "--min-stack" => {
                i += 1;
                let Some(val) = args.get(i).and_then(|s| s.parse::<usize>().ok()) else {
                    eprintln!("link16 error 43: --min-stack requires a byte count");
                    std::process::exit(43);
                };
                opts.min_stack = val;
            }
            "--stack-top" => {
                i += 1;
                let parsed = args.get(i).and_then(|s| {
                    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
                        u16::from_str_radix(hex, 16).ok()
                    } else {
                        s.parse::<u16>().ok()
                    }
                });
                let Some(val) = parsed else {
                    eprintln!("link16 error 43: --stack-top requires a u16 offset");
                    std::process::exit(43);
                };
                opts.stack_top = Some(val);
            }
            flag if flag.starts_with('-') => {
                eprintln!("link16 error 43: unknown option '{flag}'");
                std::process::exit(43);
            }
            path => {
                if output.is_some() {
                    eprintln!("link16 error 43: unexpected argument '{path}' after -o");
                    std::process::exit(43);
                }
                inputs.push(path.to_string());
            }
        }
        i += 1;
    }

    let Some(out_path) = output else {
        eprintln!("link16 error 43: missing -o OUTPUT");
        std::process::exit(43);
    };

    let mode_count = usize::from(hybrid)
        + usize::from(ne_mode)
        + usize::from(le_mode)
        + usize::from(opts.format == OutputFormat::Com);
    if mode_count > 1 {
        eprintln!("link16 error 43: --com, --hybrid, --ne, and --le are mutually exclusive");
        std::process::exit(43);
    }

    if ne_mode {
        let Some(def) = def_path.as_deref() else {
            eprintln!("link16 error 43: --ne requires --def <file.def>");
            std::process::exit(43);
        };
        let ne_opts = NeLinkOptions {
            gc: opts.gc,
            icf: opts.icf,
            show_stats: opts.show_stats,
        };
        match link_ne_files(&inputs, def, res_path.as_deref(), &out_path, &ne_opts) {
            Ok(stats) => {
                if opts.show_stats {
                    eprintln!("{stats}");
                }
            }
            Err(err) => {
                eprintln!("{err}");
                std::process::exit(i32::from(err.code));
            }
        }
        return;
    }

    if le_mode {
        let Some(def) = def_path.as_deref() else {
            eprintln!("link16 error 43: --le requires --def <file.def>");
            std::process::exit(43);
        };
        if inputs.len() != 1 {
            eprintln!("link16 error 43: --le requires exactly one ELF32 input: <vxd.elf>");
            std::process::exit(43);
        }
        let le_opts = LeLinkOptions {
            show_stats: opts.show_stats,
        };
        match link_le_files(&inputs[0], def, res_path.as_deref(), &out_path, &le_opts) {
            Ok(stats) => {
                if opts.show_stats {
                    eprintln!("{stats}");
                }
            }
            Err(err) => {
                eprintln!("{err}");
                std::process::exit(i32::from(err.code));
            }
        }
        return;
    }

    if hybrid {
        if inputs.len() != 2 {
            eprintln!(
                "link16 error 43: --hybrid requires exactly two inputs: <prog16.exe> <prog32.elf|bin>"
            );
            std::process::exit(43);
        }
        match link_hybrid_files(&inputs[0], &inputs[1], &out_path, &hybrid_opts) {
            Ok(stats) => {
                if opts.show_stats {
                    eprintln!("{stats}");
                }
            }
            Err(err) => {
                eprintln!("{err}");
                std::process::exit(i32::from(err.code));
            }
        }
        return;
    }

    match link_files(&inputs, &out_path, &opts) {
        Ok(stats) => {
            if opts.show_stats {
                eprintln!("{stats}");
            }
            if opts.show_stats_top {
                eprint!("{}", stats.format_top());
            }
        }
        Err(err) => {
            eprintln!("{err}");
            std::process::exit(i32::from(err.code));
        }
    }
}
