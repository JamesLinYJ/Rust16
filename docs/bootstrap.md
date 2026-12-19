[Rust16](../README.md) / [Guide](guide.md) / **Self-hosting** · [Verification](verification.md)

# Three generations in DOS

The [DOS compiler](../dos/compile.rs) and [DOS linker](../dos/link.rs)
are written in the subset of Rust that the compiler accepts. Both tools
run as 16-bit DOS executables. The [host MIR backend](../backend/src/)
remains a separate component that runs with the host Rust toolchain.

| Generation | Where it runs | Tools used to build it | Result |
| --- | --- | --- | --- |
| 1 | Host | `rust16-seed` and `rust16-link` | `CC1.EXE` and `LD1.EXE` |
| 2 | DOS | `CC1.EXE` and `LD1.EXE` | `CC2.EXE` and `LD2.EXE` |
| 3 | DOS | `CC2.EXE` and `LD2.EXE` | `CC3.EXE` and `LD3.EXE` |

## Reproduce the check

Complete [setup with `--seed`](guide.md#toolchain). Install Python 3.9+
and DOSBox-X. Set `DOSBOX_X` to the executable if it is outside `PATH`.
Run the commands from the repository root.

```sh
python scripts/bootstrap.py --cpus 8086 8088 286 386 --output ../rust16-stages
```

Choose a new output directory. Each CPU gets its own DOS working directory
with the source files, batch file, emulator configuration, objects,
executables, inputs and program output. The top-level `results.json`
records the sizes, SHA-256 digests and checked results. Omit `--output` to
use temporary storage, or omit `--cpus` for an 8086-only run.

[bootstrap.py](../scripts/bootstrap.py) first checks that `CC.RS` and
`LD.RS` are the concatenation of [common.rs](../dos/common.rs) and the
corresponding source. It rebuilds `RT.OBJ` and compares it with the seed
runtime. Every link uses that same object. The first 8086 build must also
match the binaries and objects in `dist/`.

The check compares all three copies of **each** file byte for byte before
recording a digest. It also compiles and runs three independent examples.

| Built by | Input | Required result |
| --- | --- | --- |
| Generation 2 | [Sum of 1 through 12](../examples/tri.rs) | `78` |
| Generation 2 | [CRC](../examples/crc.rs) of the nine bytes `123456789` | `10673` |
| Generation 3 | [Generated CRC program](../scripts/challenge.py) with a fresh initial value and 257 random bytes | Host Python's `binascii.crc_hqx` result |

The last number normally changes between runs. The tool binaries must
still agree within each run.

## Reference run

All four runs reached a fixed point for both the compiler and linker,
including their OMF objects. Sizes are bytes per generation.

| Target | DOSBox-X CPU | CC.OBJ | CC.EXE | LD.OBJ | LD.EXE |
| --- | --- | ---: | ---: | ---: | ---: |
| 8086 | `8086` | 23,225 | 23,040 | 13,442 | 14,000 |
| 8088 | `8086_prefetch` | 23,225 | 23,040 | 13,442 | 14,000 |
| 286 | `286` | 22,909 | 22,736 | 13,289 | 13,856 |
| 386 | `386` | 21,818 | 21,696 | 12,815 | 13,408 |

The 8086 and 8088 use the same instruction selection here. The 8088
check uses DOSBox-X's `8086_prefetch` model. All four use the normal
core, 1 MiB of configured memory and disabled XMS, EMS and UMB.
The host MIR backend also accepts `186`. The DOS compiler accepts
the four targets above.

<details>
<summary>SHA-256 of each stage, grouped by identical output</summary>

```text
8086 and 8088
0eca2af71f00779ba142009d14844746f7c0ef82e77f15e5aed932e5fd5cf2b4  CC.OBJ
8f5210e495accf0369c397e9d58df01809cf4e843fe529cfda7248ab25c16eb7  CC.EXE
bc19b7a90c9f8a2ef19753427a4a412c5e63d30204099f8afeb479898bd8bc78  LD.OBJ
b7462b3560797aa670004d3276e541027c48244a0b1ec1cd1ef683fd88d4002b  LD.EXE

286
8420d06ce34740afe89d39d1ce6f906b0d485dec65acb765b6cfa150f167a2bc  CC.OBJ
6300068e1694df74854fc3c1d129c5547c5411be7b5448299558fdb2524e6ebe  CC.EXE
914d6aa3e15e7666838c2830e5cf045b57e7e0fae0a470a005268783cdf32943  LD.OBJ
987d5c0f11a86436f95c8dc36fc4b95f1f6d29b6e4d2975903eb12de1c244af9  LD.EXE

386
e94092af5eeacc14e35dd964ad2f87fffae76198360357fc53e2a2e05368f1ac  CC.OBJ
1bd820a92b09e66bef8fef7daf8ae7b5538a39eb841d35d963cfec8d043e6a83  CC.EXE
edfe78d4e9b5bf7f4deda0f4a8c3904ad15f8a86a2421d2e1b793bb5a09f965d  LD.OBJ
c41e3d17558a004350d9e5e67c1498f25fd11918ae66f85955323d133bfa76b9  LD.EXE
```

</details>

## Additional tests

The [DOS regression suite](../tests/e2e_dos.rs) also builds another
8086 seed with the host Rust backend. It checks whether that different
starting executable converges to the same DOS tools. Run the three
focused tests together after [installing the test dependencies](verification.md#regression-tests).

```sh
cargo test --locked --test e2e_dos -- --exact phase_g_self_host_three_stage_fixed_point_and_challenge_on_8086 phase_g_cpu_check_matching_cores_and_native_286_386_fixed_points phase_g_cross_seed_diverse_double_compiling_on_8086
```

A fixed point demonstrates reproducibility for these sources and
toolchains. It leaves the host compiler, the shared runtime, hardware
timing and correctness on arbitrary programs outside the claim.
See [proof scope](verification.md#proof-scope) for other checks.
