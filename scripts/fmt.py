#!/usr/bin/env python3
"""Run cargo fmt for all workspaces and rustfmt on standalone Rust sources."""
import argparse
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def sources():
    manifests, rust = [], []
    for here, dirs, files in os.walk(ROOT):
        dirs[:] = sorted(d for d in dirs if d not in {".git", ".lake", "target", "dist"})
        base = Path(here).relative_to(ROOT)
        if "Cargo.toml" in files:
            manifests.append(base)
        rust.extend(base / f for f in sorted(files) if f.endswith(".rs"))
    return manifests, rust


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="show differences without writing")
    args = parser.parse_args()
    check = ["--check"] if args.check else []
    manifests, rust = sources()
    failures = []
    for directory in manifests:
        # Honor a local rust-toolchain.toml, notably in backend/.
        print(f"cargo fmt --all {' '.join(check)}  [{directory}]", flush=True)
        if subprocess.run(["cargo", "fmt", "--all", *check], cwd=ROOT / directory).returncode:
            failures.append(str(directory / "Cargo.toml"))

    # Cargo misses standalone entry points such as dos/*.rs, test inputs
    # and examples in crates with autoexamples=false. Do not recursively
    # format #[path] imports shared between workspaces in this pass.
    for i in range(0, len(rust), 32):
        group = rust[i:i + 32]
        cmd = ["rustfmt", "--edition", "2024", "--config", "skip_children=true", *check, *group]
        if subprocess.run(cmd, cwd=ROOT).returncode:
            failures.append(f"Rust files {i + 1}..{i + len(group)}")
    print(f"Checked {len(manifests)} Cargo manifests and {len(rust)} Rust sources")
    if failures:
        raise SystemExit("Format failures in " + ", ".join(failures))


if __name__ == "__main__":
    main()
