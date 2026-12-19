[Rust16](../README.md) / **Guide** · [Self-hosting](bootstrap.md) · [Verification](verification.md)

# Building for DOS and Windows 3.x

[Toolchain](#toolchain) · [Formats](#output-formats) · [Examples](#examples) · [Optimization](#choosing-an-optimization-level) · [Linking](#linker-folding) · [DOS library](#writing-dos-programs) · [Architecture](#architecture)

## Toolchain

Use [rustup](https://rustup.rs/) with a working native Rust installation. The
[driver](../driver/src/main.rs) is a host program. The 16-bit backend uses
the private compiler interface, so its libraries must match the selected nightly.

```sh
rustup toolchain install nightly --component rustc-dev --component rust-src --component llvm-tools-preview
cargo build --locked --release --manifest-path driver/Cargo.toml
./driver/target/release/cargo-rust16 setup --seed
./driver/target/release/cargo-rust16 check-env
```

The setup builds the host tools, applies [the target library patch](../backend/rust-src.patch)
in a local overlay and prepares `core`, `alloc` and `compiler_builtins` under
`target/sysroot/lib/rustlib/`. The `--seed` switch also populates `dist/`
for the [DOS bootstrap](bootstrap.md).

### Tested versions

The Windows x64 build used rustc 1.100.1 for host tools and the **2026-12-17**
nightly distribution for the backend. Its compiler identifies itself as
`1.102.0-nightly (09a4ad6b6 2026-12-16)`. If the current nightly has changed
its interface, install the tested version and use it consistently.

```sh
rustup toolchain install nightly-2026-12-17 --component rustc-dev --component rust-src --component llvm-tools-preview
```

Set the selector before setup, builds and tests in this terminal.

| Shell | Command |
| --- | --- |
| PowerShell | `$env:RUST16_TOOLCHAIN = "nightly-2026-12-17"` |
| Bash or zsh | `export RUST16_TOOLCHAIN=nightly-2026-12-17` |

Use `--toolchain NAME` for a single invocation. For a direct Cargo command
inside `backend/`, use `cargo +nightly-2026-12-17`. Run `setup --force --seed`
to regenerate the target libraries after changing toolchains.

### Command paths

The rest of this guide uses short names. From the checkout root, put the
two executables on your path or use their paths from [First run](../README.md#first-run).

| Shell | Command |
| --- | --- |
| PowerShell | `$env:Path = "$PWD\driver\target\release;" + $env:Path` |
| Bash or zsh | `export PATH="$PWD/driver/target/release:$PATH"` |

Set `RUST16_ROOT` when invoking installed tools from outside the checkout.
Set `DOSBOX_X` to the [DOSBox-X](https://dosbox-x.com/) executable if
discovery fails. Only the run and guest-test steps need the emulator.

## Output formats

| Selection | Result | Constraint |
| --- | --- | --- |
| Default | DOS MZ executable | Far code segments with a 64 KiB near data group |
| `--com` | Flat DOS program | Origin 0x100, at most 65,024 bytes for the image |
| `--hybrid` | MZ with a 32-bit overlay | Real-mode fallback when protected mode or extended memory is unavailable |
| `--ne` | Win16 DLL, DRV or 3GR | Requires a module definition file |
| `--le` | Win386 LE virtual device driver | Requires a module definition file and a 32-bit payload |
| `--emit-obj` | Intel OMF object | Stop before the final link in the single-file driver |

For NE and LE builds, pass `--def FILE.DEF` and optionally `--res MANIFEST.JSON`.
LE links also accept `--ld FILE.LD`. Use `--strict-83` to enforce DOS 8.3 names.
The [NE](../src/win16_ne.rs) and [LE](../src/win386_le.rs) writers contain the
details of resource, export and relocation handling.

## Examples

Commands run from the root. Choose a CPU with `--cpu 8086|8088|186|286|386`.
Use `check` for a type check, `build` for an artifact and `run` for a guest test.

```sh
cargo-rust16 check --manifest-path examples/dos16/fullrust/Cargo.toml
cargo-rust16 run --manifest-path examples/dos16/hello/Cargo.toml --cpu 8086 --release
cargo-rust16 run --manifest-path examples/dos16/tiny_com/Cargo.toml --com --cpu 8086 --release -- arg1 "hello world"
cargo-rust16 run --manifest-path examples/dos16/filetool/Cargo.toml --release -- selftest
cargo-rust16 run --manifest-path examples/dos16/math64/Cargo.toml --cpu 286 --release
cargo-rust16 run --manifest-path examples/dos16/fullrust/Cargo.toml --release --stats --cpu 8086
```

The [single-file example](../examples/mir.rs) can also produce a COM file.

```sh
rust16-rustc examples/mir.rs --release --com --cpu 8086 -o TRI.COM
cargo-rust16 run --binary TRI.COM --cpu 8086
```

### Floating point and hybrid mode

Compare the hardware and software floating-point paths on the same input.
The driver uses the detected x87 unless disabled with `--no-x87`.

```sh
cargo-rust16 run --manifest-path examples/dos16/mandel16/Cargo.toml --release --cpu 8086 --fpu on
cargo-rust16 run --manifest-path examples/dos16/mandel16/Cargo.toml --release --cpu 8086 --no-x87 --fpu off
```

Build one image, then run it with different memory configurations. The
[hybrid example](../examples/dos16/hybrid16/) prints the selected mode and
checks its allocation guard. The 32-bit payload sits outside the real-mode
load module. On a compatible 386 with XMS the launcher loads it into extended
memory. A machine without the required features runs the 16-bit program.

```sh
cargo-rust16 build --manifest-path examples/dos16/hybrid16/Cargo.toml --hybrid --release -o HYBRID.EXE
cargo-rust16 run --binary HYBRID.EXE --cpu 386 --memsize 16 --xms on --fpu on
cargo-rust16 run --binary HYBRID.EXE --cpu 286 --memsize 4 --xms on --fpu on
cargo-rust16 run --binary HYBRID.EXE --cpu 8086 --memsize 4 --ems on --xms off
cargo-rust16 run --binary HYBRID.EXE --cpu 8086 --memsize 1 --xms off --ems off --fpu off
```

### Cargo packages

Pass `-p <package>` to select a DOS package in a workspace that also
contains host procedural macros. Cargo feature flags and build scripts run
through the driver. The [small Cargo package](../examples/cargo/) supplies
a binary and two example targets.

```sh
cargo-rust16 run --manifest-path examples/cargo/Cargo.toml --bin triangle16 --release --cpu 286
cargo-rust16 run --manifest-path examples/cargo/Cargo.toml --example slices --release
cargo-rust16 run --manifest-path examples/cargo/Cargo.toml --example pointer-offset --release
```

## Choosing an optimization level

`build`, `check`, `run`, `rustc` and the standalone `rust16-rustc` accept
`--opt-level LEVEL`, `--opt-level=LEVEL`, `-C opt-level=LEVEL` and
`-Copt-level=LEVEL`. Short forms include `-O0`, `-O1`, `-O2`, `-O3`, `-Os`
and `-Oz`. The last level specified wins. As in [rustc](https://doc.rust-lang.org/rustc/command-line-arguments.html#-o-optimize-your-code), bare `-O` means `-O3`.

```sh
rust16-rustc examples/mir.rs -O0 -o DEBUG.EXE
rust16-rustc examples/mir.rs -C opt-level=z --com -o SMALL.COM
cargo-rust16 build --manifest-path examples/dos16/hello/Cargo.toml --release --opt-level 3
cargo-rust16 run --manifest-path tests/fixtures/opt_profiles/Cargo.toml --profile compact
```

| Level | 16-bit backend policy | Maximum peephole rounds |
| --- | --- | ---: |
| `0` | Skip optional register promotion, slot sharing and machine peephole rewrites | 0 |
| `1` | Reuse storage and run one forward/backward pass | 1 |
| `2` | Prefer frequently used registers in loops and unroll up to four shift steps | 3 |
| `3` | Favor speed and unroll up to seven shift steps | 5 |
| `s` | Rank register candidates by estimated byte savings | 4 |
| `z` | Also prefer compact variable-count sequences for long 8086 shifts | 8 |

All levels retain mandatory MIR lowering, branch-range handling and ABI rules.
The optimizer stops early at a fixed point. Small functions can compile to
the same bytes at several levels. The 32-bit part of a hybrid image and
Win386 LE builds pass the level to the native 32-bit Rust backend.

With Cargo, [profiles](https://doc.rust-lang.org/cargo/reference/profiles.html)
control the output directory, assertions, overflow checks and default optimization.
Use `--profile dev|release|test|bench` or a custom profile from the workspace.
`--release` selects the release profile. An explicit level overrides the
selected profile's optimization setting, including `OPT_LEVEL` in build
scripts. For `check --profile test` the driver uses a derived profile
inheriting `test` so Cargo checks application targets without injecting the
standard test harness. These DOS targets do not ship Rust's `libtest`.

For a single source file, `--release` keeps the historical `s` preset unless
a level is supplied. A plain `--com` also defaults to size optimization.
Specify a level or Cargo profile to select a different policy. A flat COM
image must still fit within the target's size limit. Set `RUST16_STATS=1`
when rebuilding to see the effective 16-bit codegen level, MIR level, checks
and peephole budget.

### Checking constant propagation on a build

Set `RUST16_VERIFY_FLOW=1` for a diagnostic build of the 16-bit backend.
It records the last input to each reachable MIR block and replays from
empty optimization tables. It checks the unconstrained function entry,
reachability, every required fact on each incoming edge, folded branches,
constant assignments and wide integer specializations. A discrepancy
stops compilation. With `RUST16_STATS=1` the `[rust16-flow]` line reports replayed
functions, blocks, edges and selected rules. For example, in PowerShell

```powershell
$env:RUST16_VERIFY_FLOW = '1'
$env:RUST16_STATS = '1'
.\driver\target\release\rust16-rustc.exe tests/fixtures/joins.rs --cpu 8086 --opt-level 2 --emit-obj -o joins.obj
Remove-Item Env:RUST16_VERIFY_FLOW
Remove-Item Env:RUST16_STATS
```

Enabling replay changes the Cargo build fingerprint. An already audited
artifact may be reused. The verifier uses extra memory proportional to the
saved facts. Normal builds stream acyclic blocks and release loop states
after the last possible incoming edge. This checks the fixed point given
the backend's MIR transfer semantics. It does not verify the Rust frontend,
the implementation of every transfer or arbitrary inline assembly.

## Linker folding

The MZ, COM and NE linkers group read-only atoms by exact bytes and relocation
shape, then split groups whenever a relocation points to a distinguishable
target. This handles deep call chains and mutually recursive functions without
a pass limit. Input order selects the surviving symbol and the strongest
alignment is retained. Mutable data, duplicate providers and entry points
stay separate. `--icf=safe` also keeps address-taken functions separate,
including far pointers in data tables. Use `--icf=all` only when sharing
function addresses is acceptable. `--no-icf` disables function folding and
still allows read-only data deduplication.

For programs spanning several 16-bit segments, both linkers first compute
a first-fit layout. They also try grouping functions connected by direct
calls and moving them into less crowded segments. They keep the new layout
only if it reduces calls across segments without increasing the segment
count, code bytes or paragraph-aligned footprint. The original first
piece stays at offset zero. Raw code offsets, ambiguous providers, firmware
and interleaved unsplittable objects retain the original order.

The linkers then try to remove alignment gaps within each eligible segment.
The entry point, segment membership and required alignment stay fixed.
MZ/COM layouts must save at least one 16-byte paragraph. NE layouts must
save at least one code byte. They keep the old order on ties.

The search first computes a lower bound from the smallest alignment. If
the fast layout misses that bound, a dynamic program tries all orders
of the distinct alignment classes within a budget of 65,536 two-byte
states. Two pieces share a class when their alignments match and their
lengths are congruent modulo the largest alignment. Beyond that budget
the fast layout can still win after an independent replay. There is no
global optimality guarantee across segments or beyond the search budget.

## Writing DOS programs

Use [dos16](../dos16/) from a `#![no_std]` binary. Its [entry macro](../dos16/src/lib.rs)
emits `main16` for real mode and `_start32` for the protected-mode payload.
The default panic handler writes a diagnostic and exits with code 101.
Start with the [Hello manifest](../examples/dos16/hello/Cargo.toml) and adjust
the relative dependency path when moving the example.

```rust
#![no_std]
#![no_main]

dos16::entry!(main);

fn main() -> u8 {
    dos16::println!("Hello, DOS!");
    0
}
```

| Module | API |
| --- | --- |
| `io`, `console`, `time` | Standard handles, formatted output, keyboard, video, date, time and BIOS ticks |
| `env`, `fs` | Quoted PSP arguments, DOS version, files, seeking and directory iteration |
| `heap`, `task` | Opt-in allocator with a stack guard and a single-threaded future executor |
| `mem`, `extmem` | Segmented pointers and blocks backed by flat memory, XMS, EMS or conventional RAM |
| `fpu`, `raw` | Floating-point helpers, register structures, DOS and BIOS interrupt bindings |

Enable the `alloc` feature for heap-backed collections. See
[Full Rust](../examples/dos16/fullrust/src/main.rs) for allocation and async
tasks, [Filetool](../examples/dos16/filetool/src/main.rs) for file handling,
and [Hybrid](../examples/dos16/hybrid16/src/main.rs) for extended memory.

## Architecture

1. [The driver](../driver/src/) resolves Cargo profiles and selects the target.
   It fingerprints the backend, runtime, libraries and link inputs to decide
   when a cached artifact is reusable. Source paths are remapped by default.
   Use `--keep-paths` for diagnostics when retaining host paths is acceptable.
2. [The backend](../backend/src/) consumes monomorphized Rust MIR. It handles
   integer operations through 128 bits, floating point, trait objects, closures,
   drop glue and inline assembly. The [16-bit target](../targets/i8086-unknown-dos.json)
   has 16-bit pointers and aborts on panic. The [32-bit target](../targets/i386-unknown-dos.json)
   uses LLVM for hybrid payloads and LE modules.
3. [Register allocation](../backend/src/registers.rs) selects SI and DI across
   live intervals. The 386 target can also use ESI and EDI. Data-flow facts
   guide narrowing and branch folding. [Local rewrites](../backend/src/peephole.rs)
   check live registers and flags. [Instruction emission](../backend/src/asm16.rs)
   respects the CPU level. Branch relaxation adjusts jumps until they fit.
4. The 16-bit [OMF writer](../src/host_omf.rs) records functions and relocations.
   The [host linker](../src/host_link.rs) removes unreachable atoms with
   `--gc` and can fold identical code. Use `--stats` for code and data sizes.
   `--release` and `--com` normally enable garbage collection and safe folding.
   Override with `--no-gc` or `--no-icf`.
5. The 16-bit calling convention uses far calls across segments and pushes
   arguments left to right. Results of one or two bytes use AX. Four-byte
   results use DX:AX. Larger results use a hidden pointer to caller storage.

For firmware experiments, see the [BIOS builder](../src/bin/rust16-bios.rs)
and [386 device adapters](../arch386/). The supported platform selectors
include `bios-loader` and `bios-kernel`. The [DOS compiler](../dos/) has its
own parser and emitter for the source subset used in the bootstrap.

[Measure guest programs](verification.md#measurements) · [Verify the DOS bootstrap](bootstrap.md)
