#!/usr/bin/env python3
"""Compare native Rust results with real DOS programs, then report sizes and BIOS ticks.

Example after setup:
  python scripts/bench-general.py --levels 0 1 2 3 s z --cpus 8086 286 386 --repeat 3
Add --reference /other/tree/driver/target/release/rust16-rustc for a release baseline.
Add --pair-levels if the reference also supports every requested level.
Use --cycles max for a quick correctness-only run. All guest builds use --release
so changing the optimization level does not also change arithmetic checks.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import statistics
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
EXE = ".exe" if os.name == "nt" else ""
LEVELS = ["release", "0", "1", "2", "3", "s", "z"]
MODELS = {"8086": "8086", "8088": "8086_prefetch", "186": "286", "286": "286", "386": "386"}


def run(args, cwd, timeout=120, env=None):
    result = subprocess.run(args, cwd=cwd, capture_output=True, env=env, timeout=timeout)
    if result.returncode:
        details = (result.stdout + result.stderr).decode(errors="replace")
        raise RuntimeError(f"{args[0]} failed ({result.returncode}) at {cwd}\n{details[-3000:]}")
    return result


def oracle(source, scratch):
    exe = scratch / ("oracle" + EXE)
    run(["rustc", "--edition=2024", "-O", "-Coverflow-checks=yes", source, "-o", exe], scratch)
    values = run([exe], scratch).stdout.decode("ascii").split()
    names = re.findall(r"\bio::measure\(\s*(\w+)\s*,", source.read_text(encoding="utf-8"))
    if len(names) != len(values) or not values or len(set(names)) != len(names):
        raise ValueError("each io::measure(NAME, COUNT) must produce one unique result")
    return dict(zip(names, values))



def fixture_checksums(path):
    """Read the same kernel/checksum list used by the DOS integration test."""
    expected = {}
    for line in path.read_text(encoding="ascii").splitlines():
        pair = re.fullmatch(r"(\w+):\s+checksum=0x([0-9a-fA-F]+)", line)
        if not pair or pair[1] in expected:
            raise ValueError(f"invalid or duplicate checksum line {line!r} in {path}")
        expected[pair[1]] = pair[2].upper()
    if not expected:
        raise ValueError(f"empty checksum file {path}")
    return expected


def read_sample(text, expected, named, context):
    lines = text.splitlines()
    total = None
    if named:
        final = re.fullmatch(r"BENCH DONE total_ticks=(\d+)", lines.pop() if lines else "")
        if not final:
            raise ValueError(f"{context} missing benchmark total: {text!r}")
        total = int(final[1])
    if len(lines) != len(expected):
        raise ValueError(f"{context} unexpected output {text!r}")
    ticks = {}
    for (job, want), line in zip(expected.items(), lines):
        if named:
            pattern = rf"{re.escape(job)}:\s+checksum=0x([0-9a-fA-F]+)\s+ticks=(\d+)"
        else:
            pattern = r"([0-9a-fA-F]{8})\s+([0-9a-fA-F]{8})"
        match = re.fullmatch(pattern, line)
        if not match:
            raise ValueError(f"{context} malformed result for {job}: {line!r}")
        if match[1].upper() != want.upper():
            raise ValueError(f"{context} {job} returned {match[1]}, expected {want}")
        ticks[job] = int(match[2], 10 if named else 16)
        if ticks[job] > 0x1800B0:
            raise ValueError("BIOS clock wrapped during a sample, rerun the benchmark")
    if named and total != sum(ticks.values()):
        raise ValueError(f"{context} inconsistent benchmark total")
    return ticks


def build(source, compiler, cpu, level, name, scratch):
    path = scratch / name
    cmd = [compiler, source, "--cpu", cpu, "--release", "-o", path]
    if level != "release":
        cmd.extend(["--opt-level", level])
    env = dict(os.environ, RUST16_STATS="1")
    # Resolve both installations relative to their own compiler executable.
    for key in ("RUST16_ROOT", "RUST16_RUSTFLAGS", "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS"):
        env.pop(key, None)
    start = time.perf_counter()
    result = run(cmd, scratch, env=env)
    elapsed = time.perf_counter() - start
    log = result.stderr.decode(errors="replace")
    if level != "release" and f"[rust16-stats] opt-level={level} " not in log:
        raise RuntimeError(f"effective level {level} not confirmed on {cpu}\n{log[-1000:]}")
    settings = re.search(r"\[rust16-stats\] (opt-level=\S+[^\r\n]*)", log)
    return dict(bytes=path.stat().st_size, sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                build_ms=round(elapsed * 1000, 1),
                settings=settings[1] if settings else None, ticks=[])


def execute(args, scratch, cpu, programs, expected):
    scheduled = []
    for i in range(args.repeat):
        order = list(programs)
        if i % 2:
            order.reverse()
        scheduled.extend(order)
    commands = []
    for i, name in enumerate(scheduled):
        commands.extend([f"{name} >R{i}.TXT", f"if errorlevel 1 echo FAILED>>R{i}.TXT"])
    config = scratch / "DOSBOX.CNF"
    cycles = "max" if args.cycles == "max" else f"fixed {int(args.cycles)}"
    config.write_text(f"""[sdl]
output=surface
autolock=false
[dosbox]
machine=vgaonly
memsize=8
fastbioslogo=true
startbanner=false
[cpu]
core=normal
cputype={MODELS[cpu]}
cycles={cycles}
[mixer]
nosound=true
[midi]
mpu401=none
mididevice=none
[sblaster]
sbtype=none
[gus]
gus=false
[speaker]
pcspeaker=false
[pci]
voodoo=false
[dos]
xms=false
ems=false
umb=false
[autoexec]
@echo off
mount c "{scratch}"
c:
""" + "\n".join(commands) + "\nexit\n", encoding="utf-8")
    env = dict(os.environ, SDL_VIDEODRIVER="dummy", SDL_AUDIODRIVER="dummy")
    run([args.dosbox, "-conf", config, "-fastlaunch", "-nogui", "-silent", "-nopromptfolder",
         "-nolog"], scratch, timeout=60 * len(scheduled) + 30, env=env)
    for i, name in enumerate(scheduled):
        text = (scratch / f"R{i}.TXT").read_text(encoding="ascii").strip()
        ticks = read_sample(text, expected, bool(args.checksums), f"{cpu}/{name}")
        programs[name]["ticks"].append(ticks)
    for result in programs.values():
        if args.cycles == "max":
            del result["ticks"]  # Host-dependent turbo mode is for validation only.
            continue
        result["median"] = {
            job: statistics.median(row[job] for row in result["ticks"]) for job in expected
        }
        result["total_median"] = statistics.median(sum(row.values()) for row in result["ticks"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", type=Path,
                        default=ROOT / "driver" / "target" / "release" / ("rust16-rustc" + EXE))
    parser.add_argument("--reference", type=Path)
    parser.add_argument("--pair-levels", action="store_true",
                        help="build one matched reference at each level, checking effective flags")
    parser.add_argument("--source", type=Path, default=ROOT / "tests" / "fixtures" / "workloads.rs")
    parser.add_argument("--cpus", nargs="+", choices=MODELS, default=["8086", "286", "386"])
    parser.add_argument("--levels", nargs="+", choices=LEVELS, default=["release"])
    parser.add_argument("--checksums", type=Path,
                        help="use named DOS benchmark checksums instead of compiling a host oracle")
    parser.add_argument("--jobs", type=int, default=1, help="independent CPU model workers")
    parser.add_argument("--repeat", type=int, default=1)
    parser.add_argument("--cycles", default="1000")
    parser.add_argument("--dosbox", default=os.environ.get("DOSBOX_X") or shutil.which("dosbox-x"))
    parser.add_argument("--output", type=Path, help="also save every sample as JSON")
    args = parser.parse_args()
    if not args.dosbox:
        parser.error("set DOSBOX_X or use --dosbox")
    if args.pair_levels and not args.reference:
        parser.error("--pair-levels requires --reference")
    if args.jobs < 1:
        parser.error("--jobs must be a positive integer")
    if args.repeat < 1 or (args.cycles != "max" and
                           (not args.cycles.isdecimal() or int(args.cycles) < 1)):
        parser.error("repeat and fixed cycles must be positive integers")
    if Path(args.dosbox).is_file():
        args.dosbox = Path(args.dosbox).resolve()
    source = args.source.resolve()
    with tempfile.TemporaryDirectory(prefix="rust16-bench-") as temp:
        root = Path(temp).resolve()
        expected = fixture_checksums(args.checksums) if args.checksums else oracle(source, root)
        print("kernels:", *expected, flush=True)
        cpus = list(dict.fromkeys(args.cpus))
        workers = min(args.jobs, len(cpus))
        data = dict(source=source.name, source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                    oracle=args.checksums.name if args.checksums else "native rustc",
                    expected=expected, cycles=args.cycles, jobs=workers,
                    core="normal", repeat=args.repeat, order="alternating",
                    paired_levels=args.pair_levels, cpus={})

        def measure(cpu):
            d = root / cpu
            d.mkdir()
            runs = {}
            if args.reference and not args.pair_levels:
                runs["REF.EXE"] = build(source, args.reference.resolve(), cpu, "release", "REF.EXE", d)
            for lv in dict.fromkeys(args.levels):
                if args.pair_levels:
                    baseline = "REF.EXE" if lv == "release" else "R" + lv.upper() + ".EXE"
                    runs[baseline] = build(source, args.reference.resolve(), cpu, lv, baseline, d)
                name = "CURR.EXE" if lv == "release" else "O" + lv.upper() + ".EXE"
                runs[name] = build(source, args.compiler.resolve(), cpu, lv, name, d)
            execute(args, d, cpu, runs, expected)
            return runs

        with ThreadPoolExecutor(max_workers=workers) as pool:
            for cpu, runs in zip(cpus, pool.map(measure, cpus)):
                data["cpus"][cpu] = dict(model=MODELS[cpu], programs=runs)
                for label, row in runs.items():
                    suffix = ""
                    if args.cycles != "max":
                        suffix = f" ticks {list(row['median'].values())} total {row['total_median']}"
                    print(f"{cpu:>4} {label:>8}  {row['bytes']:>6} B verified{suffix}", flush=True)
        if args.output:
            args.output.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
