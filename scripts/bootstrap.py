#!/usr/bin/env python3
"""Rebuild the DOS compiler and linker twice and retain optional, hashable evidence."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from challenge import challenge

ROOT = Path(__file__).resolve().parents[1]
DIST = ROOT / "dist"
MODELS = {"8086": "8086", "8088": "8086_prefetch", "286": "286", "386": "386"}
PARTS = {"CC": "RUST16.EXE", "LD": "LINK16.EXE"}


def same(path, expected):
    actual = path.read_bytes()
    if actual != expected:
        raise ValueError(f"{path.name} differs from the reference ({len(actual)} vs {len(expected)} bytes)")


def host(tool, *args):
    exe = ROOT / "target" / "release" / (tool + (".exe" if os.name == "nt" else ""))
    if not exe.is_file():
        raise FileNotFoundError(f"Missing {tool}. Run cargo-rust16 setup --seed first.")
    subprocess.run([exe, *args], check=True, timeout=60)


def run_dosbox(d, emulator, cpu, commands):
    # A distinct empty drive prevents a stale executable or status marker from passing.
    lines = ["@echo off"]
    for command in commands:
        lines += [command, "if errorlevel 1 goto fail"]
    lines += ["echo PASS>DONE.TXT", "goto end", ":fail", "echo FAIL>DONE.TXT", ":end"]
    (d / "BUILD.BAT").write_bytes(("\r\n".join(lines) + "\r\n").encode("ascii"))
    config = d / "DOSBOX.CNF"
    config.write_text(f"""[sdl]
output=surface
autolock=false
[dosbox]
machine=vgaonly
memsize=1
fastbioslogo=true
startbanner=false
[cpu]
core=normal
cputype={MODELS[cpu]}
cycles=max
[mixer]
nosound=true
[midi]
mpu401=none
[sblaster]
sbtype=none
[dos]
xms=false
ems=false
umb=false
[autoexec]
@echo off
mount c .
c:
call BUILD.BAT
exit
""", encoding="ascii")
    env = dict(os.environ, SDL_VIDEODRIVER="dummy", SDL_AUDIODRIVER="dummy")
    subprocess.run(
        [emulator, "-conf", config, "-fastlaunch", "-nogui", "-silent", "-nopromptfolder", "-nolog"],
        cwd=d, env=env, check=True, timeout=150, stdout=subprocess.DEVNULL,
    )
    same(d / "DONE.TXT", b"PASS\r\n")


def bootstrap(d, cpu, emulator):
    for name in ["CC.RS", "LD.RS", "TRI.RS", "CRC.RS"]:
        shutil.copyfile(DIST / name, d / name)
    host("rust16-mkrt", d / "RT.OBJ")
    same(d / "RT.OBJ", (DIST / "RT.OBJ").read_bytes())
    # Stage 1 uses the host tools. Both subsequent stages run inside DOS.
    for part, exe in PARTS.items():
        obj = d / f"{part}1.OBJ"
        host("rust16-seed", f"-m{cpu}", d / f"{part}.RS", "-o", obj)
        host("rust16-link", obj, d / "RT.OBJ", "-o", d / f"{part}1.EXE")
        if cpu == "8086":
            same(obj, (DIST / f"{part}.OBJ").read_bytes())
            same(d / f"{part}1.EXE", (DIST / exe).read_bytes())

    commands = []
    for stage in (2, 3):
        for part in PARTS:
            commands += [
                f"CC{stage-1}.EXE -m{cpu} {part}.RS -o {part}{stage}.OBJ",
                f"LD{stage-1}.EXE {part}{stage}.OBJ RT.OBJ -o {part}{stage}.EXE",
            ]
    (d / "DATA.BIN").write_bytes(b"123456789")
    expected = {"TRI": b"78", "CRC": b"10673", "PROBE": challenge(d)}
    for stage, name, args in [(2, "TRI", ""), (2, "CRC", " DATA.BIN"), (3, "PROBE", " PROBE.DAT")]:
        commands += [
            f"CC{stage}.EXE -m{cpu} {name}.RS -o {name}.OBJ",
            f"LD{stage}.EXE {name}.OBJ RT.OBJ -o {name}.EXE",
            f"{name}.EXE{args} > {name}.TXT",
        ]
    run_dosbox(d, emulator, cpu, commands)
    for name, answer in expected.items():
        same(d / f"{name}.TXT", answer + b"\r\n")
    artifacts = {}
    for part in PARTS:
        for ext in ("OBJ", "EXE"):
            first = (d / f"{part}1.{ext}").read_bytes()
            files = [f"{part}{n}.{ext}" for n in (1, 2, 3)]
            for file in files[1:]:
                same(d / file, first)
            fingerprint = hashlib.sha256(first).hexdigest()
            artifacts[f"{part}.{ext}"] = {"stages": files, "bytes": len(first), "sha256": fingerprint}
            print(f"{cpu:>4}  {part}.{ext}  {len(first):>5} B  {fingerprint}", flush=True)
    outputs = {k: v.decode("ascii") for k, v in expected.items()}
    print(f"{cpu:>4}  stages 1 = 2 = 3   {outputs}", flush=True)
    return {"model": MODELS[cpu], "artifacts": artifacts, "outputs": outputs}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cpus", nargs="+", choices=MODELS, default=["8086"])
    parser.add_argument("--dosbox", default=os.environ.get("DOSBOX_X") or shutil.which("dosbox-x"))
    parser.add_argument("--output", type=Path, help="retain stages and results in a new directory")
    args = parser.parse_args()
    if not args.dosbox:
        parser.error("set DOSBOX_X or install dosbox-x on PATH")
    if args.output and args.output.exists():
        parser.error("choose a new output directory")
    common = (ROOT / "dos/common.rs").read_bytes()
    for part, file in [("CC", "compile"), ("LD", "link")]:
        same(DIST / f"{part}.RS", common + (ROOT / f"dos/{file}.rs").read_bytes())
    results = {}
    with tempfile.TemporaryDirectory(prefix="rust16-stage-") as temp:
        scratch = Path(temp)
        for cpu in dict.fromkeys(args.cpus):
            d = scratch / cpu
            d.mkdir()
            results[cpu] = bootstrap(d, cpu, args.dosbox)
        if args.output:
            (scratch / "results.json").write_text(json.dumps(results, indent=2) + "\n", encoding="utf-8")
            shutil.copytree(scratch, args.output)


if __name__ == "__main__":
    main()
