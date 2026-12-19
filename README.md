![Rust16 — Rust for DOS and Windows 3.x, illustrated with an 8088](docs/assets/rust16.png)

<p align="center">
  <a href="README.zh-CN.md">简体中文</a> &nbsp; / &nbsp;
  <a href="docs/guide.md">Guide</a> ·
  <a href="docs/bootstrap.md">Bootstrap</a> ·
  <a href="docs/verification.md">Verification</a>
</p>

**Rust16** compiles Rust into native x86 programs for DOS and Windows 3.x.
Build a flat `.COM`, link a segmented `.EXE`, or put a 32-bit program and its
8086 fallback in the same executable.

The [host backend](backend/src/lib.rs) lowers Rust MIR to 16-bit x86.
A separate [compiler and linker](dos/) run **inside DOS** and can rebuild
themselves from a small subset of Rust.

## First run

Start with [rustup](https://rustup.rs/) and a working host Rust installation.
Install [DOSBox-X](https://dosbox-x.com/) to run the examples. If necessary,
set `DOSBOX_X` to the emulator executable.

```sh
git clone https://github.com/JamesLinYJ/Rust16.git
cd Rust16
rustup toolchain install nightly --component rustc-dev --component rust-src --component llvm-tools-preview
cargo build --locked --release --manifest-path driver/Cargo.toml
./driver/target/release/cargo-rust16 setup --seed
./driver/target/release/cargo-rust16 check-env
```

Compile [a sum from 1 to 12](examples/mir.rs) and run it on an emulated 8086.

```sh
./driver/target/release/rust16-rustc examples/mir.rs --cpu 8086 --release -o TRI.EXE
./driver/target/release/cargo-rust16 run --binary TRI.EXE --cpu 8086
```

The program prints **`78`** and exits with status `0`. On Windows, use PowerShell
and append `.exe` to the host tool names if needed. The backend uses compiler
internals. See the [tested nightly and setup notes](docs/guide.md#toolchain)
if your version differs.

## Pick a program

| Try it | What it exercises | Output |
| --- | --- | --- |
| [Hello](examples/dos16/hello/src/main.rs) | DOS clock, formatting, closures and enums | MZ `.EXE` |
| [Tiny COM](examples/dos16/tiny_com/src/main.rs) | Command-line arguments and a single segment | `.COM` |
| [Mandelbrot](examples/dos16/mandel16/src/main.rs) | Floating point with x87 or software arithmetic | MZ `.EXE` |
| [Full Rust](examples/dos16/fullrust/src/main.rs) | Allocation, async tasks, wide integers and assembly | MZ `.EXE` |
| [Hybrid](examples/dos16/hybrid16/src/main.rs) | 386 protected mode with a real-mode fallback | Hybrid `.EXE` |

Run a Cargo project directly. The last line should read **`HELLO PASS`**.

```sh
./driver/target/release/cargo-rust16 run --manifest-path examples/dos16/hello/Cargo.toml --cpu 8086 --release
```

Use `--cpu` to select `8086`, `8088`, `186`, `286` or `386`.
The [optimization levels](docs/guide.md#choosing-an-optimization-level)
are `0`, `1`, `2`, `3`, `s` and `z`.
The [linker](docs/guide.md#output-formats) also produces Win16 NE modules
and Win386 LE virtual device drivers.

## Three generations in DOS

The host builds the first compiler and linker. In DOS, generation 1 builds
generation 2, which builds generation 3. The check compares **every byte**
of both executables and their object files. Generation 3 then compiles a
CRC program for a fresh input checked independently on the host.

```sh
python scripts/bootstrap.py --cpus 8086 8088 286 386
```

[Stage sizes and hashes](docs/bootstrap.md) ·
[Run the regression suite](docs/verification.md#regression-tests) ·
[What Lean and SMT check](docs/verification.md#proof-scope)

## Inside the toolchain

| Component | Start here |
| --- | --- |
| Cargo integration and target libraries | [Driver](driver/src/) · [Target specs](targets/) · [DOS library](dos16/src/) |
| 16-bit code generation | [MIR lowering](backend/src/mir.rs) · [Data flow](backend/src/flow.rs) · [Assembler](backend/src/asm16.rs) |
| Object files and executables | [OMF](src/host_omf.rs) · [DOS](src/host_link.rs) · [Hybrid](src/hybrid.rs) · [NE](src/win16_ne.rs) · [LE](src/win386_le.rs) |
| Correctness | [DOS tests](tests/e2e_dos.rs) · [Lean](lean/Rust16Formal/) · [SMT](formal/) · [Object validation](formal-mir/) |
| 8088 artwork | [C++ renderer](tools/artwork/) · [Square logo](docs/assets/rust16-icon.png) |

Rust16 is available under the [MIT license](LICENSE).
