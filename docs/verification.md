[Rust16](../README.md) / [Guide](guide.md) · [Self-hosting](bootstrap.md) / **Verification**

# Testing and measuring Rust16

[Regression tests](#regression-tests) · [Proof scope](#proof-scope) · [Measurements](#measurements)

## Regression tests

Start from a clean checkout and complete the [toolchain setup](guide.md#toolchain)
with `--seed`. The end-to-end tests run DOS programs under DOSBox-X.
Set `DOSBOX_X` if the emulator is outside `PATH`. For disassembly checks,
install NASM and point `NDISASM` at its `ndisasm` executable.

Run from the repository root with Python 3 and the Rust `rustfmt` component
installed. The formatter visits nested Cargo packages and standalone files,
including the source of the DOS compiler. Omit `--check` to apply changes.

```sh
python scripts/fmt.py --check
cargo test --locked
cargo test --locked --manifest-path driver/Cargo.toml
cargo test --locked --manifest-path dos16/Cargo.toml
cargo test --locked --manifest-path arch386/Cargo.toml
```

Set `RUST16_VERIFY_FLOW=1` before testing to cross-check data-flow
results during compilation. See [the flow checks](guide.md#checking-constant-propagation-on-a-build)
for details. For just the DOS compiler and linker, follow the
[three-generation check](bootstrap.md).

The assembler also has a standalone test entry point. Compile it with
[the backend's nightly toolchain](guide.md#tested-versions).

```sh
rustc +nightly --edition 2024 --test backend/src/asm16.rs -o target/asm16-tests
./target/asm16-tests
```

## Proof scope

The proof suites check specific transformations and generated programs.
A theorem applies to the model and preconditions stated in its source.
Tests of emitted code connect those models to concrete compiler outputs.
These checks leave parts of the compiler and arbitrary input programs
outside their scope.

| Subject | Mathematical model | Connection to emitted code |
| --- | --- | --- |
| Arguments and stack layout | [ABI and instruction costs](../lean/Rust16Formal/ABIAndOptimizations.lean) | [Independent plan enumeration](../tests/arguments.rs) and [outgoing stack words](../formal-mir/src/argument_verify.rs) |
| Float comparisons | [IEEE 754 intervals, NaNs and signed zero](../lean/Rust16Formal/IEEE754.lean) | [Comparison against SMT floating-point predicates](../formal-mir/src/float_order_verify.rs) |
| Wide integer comparisons | [Signed high word and unsigned lower words](../lean/Rust16Formal/MultiLimbAndFloat.lean) | [Wide comparison programs](../tests/fixtures/wide_compare.rs) |
| Layout and alignment | [OMF placement and cost bounds](../lean/Rust16Formal/LinkerAndOMF.lean) | [Permutation oracle and solver checks](../formal/src/packing_verify.rs) |
| Instruction decoding | [8086 decoder and semantics](../lean/Rust16Formal/X86Decoder.lean) | [Live byte streams](../lean/Rust16Formal/GeneratedLiveBytes.lean) and [bridge checks](../formal/src/lean_bridge_verify.rs) |

Install Lean through elan. The [version file](../lean/lean-toolchain)
selects Lean 4.37.0. Install the Z3 and cvc5 executables. If needed, set
`LAKE_PATH`, `Z3_PATH` and `CVC5_PATH` to the respective executable files.
Keep `lean` beside `lake` or on `PATH`.

```sh
cd lean
lake build
cd ..
cargo test --release --locked --manifest-path formal/Cargo.toml -- --nocapture
cargo test --release --locked --manifest-path formal-mir/Cargo.toml -- --nocapture
```

The reference run audited 761 theorem declarations and compared 24 live
byte streams. The [axiom audit](../lean/Rust16Formal/AxiomAudit.lean)
allows `propext`, `Classical.choice` and `Quot.sound`. Across both Rust
suites, Z3 and cvc5 agreed on 8,813 expected `UNSAT` results and 754
expected `SAT` results. Each query is counted once. An unsatisfiable
counterexample query rules out a mismatch under its assumptions. The
satisfiable cases include witnesses and deliberately incorrect rewrites
that the checks must detect.

These totals include the [profile matrix](../formal-mir/tests/profile_matrix.rs).
It checks 100 properties on actual OMF code for each of five CPU targets
and six optimization levels, plus 420 expected satisfiable queries.

## Measurements

[bench-general.py](../scripts/bench-general.py) compiles a
[workload](../tests/fixtures/workloads.rs) covering number parsing, sorting,
run-length coding, graph traversal, bytecode interpretation and a fixed-point
filter. A native Rust build supplies the expected results. Every DOS run
must reproduce all six checksums before its measurements are accepted.

```sh
python scripts/bench-general.py --cycles max --cpus 8086 8088 186 286 386 --levels 0 1 2 3 s z
python scripts/bench-general.py --cycles 500 --repeat 5 --cpus 8086 8088 186 286 386 --levels 0 1 2 3 s z --output timing.json
```

The first command checks output and binary size. The second counts BIOS
clock ticks around the kernels, excluding startup and printing. It alternates
the order of programs between rounds and reports the median of each run's
sum. The host build time is a separate, single observation per executable.

To compare two prepared builds, supply `--reference` with the path to
the other build's `driver/target/release/rust16-rustc` executable. Include
`--pair-levels` if both compilers support all requested levels. See the
[optimization guide](guide.md#choosing-an-optimization-level) for flag
selection and defaults.

DOSBox-X uses the normal core here. It runs the 8088 target on
`8086_prefetch` and the 186 target on `286`. Tick counts vary with
emulator settings and timer granularity. They describe this workload
under emulation. Measuring hardware performance requires a physical
machine.

### 8088 example

One run of the second command produced these results for the 8088 target.
The host used the [tested nightly](guide.md#tested-versions). All six builds
used the release preset with explicit optimization levels, so the settings
for overflow checks and debug assertions stayed the same.

| Level | DOS executable, bytes | Median ticks over five runs |
| --- | ---: | ---: |
| `0` | 18,880 | 238 |
| `1` | 15,360 | 199 |
| `2` | 11,632 | 84 |
| `3` | 11,648 | 84 |
| `s` | 11,712 | 88 |
| `z` | 11,712 | 88 |

Here level `2` gave the smallest executable and tied level `3` on
measured time. Levels `s` and `z` produced identical bytes for this input.
A size preference changes optimization decisions without guaranteeing
the smallest final executable. Repeat the measurement with the program
you intend to ship.
