![Rust16 · 面向 DOS 和 Windows 3.x 的 Rust 工具链，图为 8088 芯片](docs/assets/rust16.png)

<p align="center">
  <a href="README.md">English</a> &nbsp; / &nbsp;
  <a href="docs/guide.md">使用指南</a> ·
  <a href="docs/bootstrap.md">三阶段自举</a> ·
  <a href="docs/verification.md">验证方法</a>
</p>

**Rust16** 把 Rust 编译成可以在 DOS 和 Windows 3.x 上运行的原生 x86 程序。
你可以生成单段 `.COM`、多段 `.EXE`，也可以把 386 保护模式程序和 8086 实模式备用程序装进同一个可执行文件。

[主机编译后端](backend/src/lib.rs) 把 Rust MIR 转换为 16 位 x86 指令。
另有一套[编译器和链接器](dos/) 能**直接在 DOS 中运行**，并用 Rust 的一个小型子集编译自身。

## 第一次运行

先准备 [rustup](https://rustup.rs/) 和可用的主机 Rust 工具链。
运行示例需要 [DOSBox-X](https://dosbox-x.com/)。如果工具没有自动找到模拟器，可把环境变量 `DOSBOX_X` 设为模拟器的可执行文件路径。

```sh
git clone https://github.com/JamesLinYJ/Rust16.git
cd Rust16
rustup toolchain install nightly --component rustc-dev --component rust-src --component llvm-tools-preview
cargo build --locked --release --manifest-path driver/Cargo.toml
./driver/target/release/cargo-rust16 setup --seed
./driver/target/release/cargo-rust16 check-env
```

编译[从 1 加到 12 的示例](examples/mir.rs)，然后用模拟的 8086 运行它。

```sh
./driver/target/release/rust16-rustc examples/mir.rs --cpu 8086 --release -o TRI.EXE
./driver/target/release/cargo-rust16 run --binary TRI.EXE --cpu 8086
```

程序应输出 **`78`** 并以退出码 `0` 结束。Windows 下可使用 PowerShell，必要时给主机工具名加上 `.exe`。
后端依赖编译器内部接口，遇到版本问题可查看[已验证的 nightly 和配置方法](docs/guide.md#toolchain)。

## 选择示例

| 示例 | 涉及的功能 | 产物 |
| --- | --- | --- |
| [Hello](examples/dos16/hello/src/main.rs) | DOS 时钟、格式化、闭包和枚举 | MZ `.EXE` |
| [Tiny COM](examples/dos16/tiny_com/src/main.rs) | 命令行参数和单段程序 | `.COM` |
| [Mandelbrot](examples/dos16/mandel16/src/main.rs) | x87 与软件浮点运算 | MZ `.EXE` |
| [Full Rust](examples/dos16/fullrust/src/main.rs) | 动态分配、异步任务、宽整数和汇编 | MZ `.EXE` |
| [Hybrid](examples/dos16/hybrid16/src/main.rs) | 386 保护模式与实模式回退 | 混合 `.EXE` |

下面的命令直接构建并运行 Cargo 项目。最后一行应为 **`HELLO PASS`**。

```sh
./driver/target/release/cargo-rust16 run --manifest-path examples/dos16/hello/Cargo.toml --cpu 8086 --release
```

用 `--cpu` 选择 `8086`、`8088`、`186`、`286` 或 `386`。
支持 `0`、`1`、`2`、`3`、`s`、`z` 六种[优化档位](docs/guide.md#choosing-an-optimization-level)。
[链接器](docs/guide.md#output-formats)也支持 Win16 NE 模块和 Win386 LE 虚拟设备驱动。

## 在 DOS 中完成三阶段自举

主机先构建第一代编译器和链接器。进入 DOS 后，第一代编出第二代，第二代再编出第三代。
验证程序会**逐字节比较**三代编译器、链接器和对应的目标文件。
第三代还会编译一个 CRC 程序，处理新生成的数据，再与主机独立计算的结果对照。

```sh
python scripts/bootstrap.py --cpus 8086 8088 286 386
```

[各阶段体积与哈希](docs/bootstrap.md) ·
[运行回归测试](docs/verification.md#regression-tests) ·
[Lean 和 SMT 的证明范围](docs/verification.md#proof-scope)

## 代码导航

| 模块 | 源码 |
| --- | --- |
| Cargo 集成与目标库 | [驱动](driver/src/) · [目标定义](targets/) · [DOS 库](dos16/src/) |
| 16 位代码生成 | [MIR 转换](backend/src/mir.rs) · [数据流](backend/src/flow.rs) · [汇编器](backend/src/asm16.rs) |
| 目标文件和可执行文件 | [OMF](src/host_omf.rs) · [DOS](src/host_link.rs) · [混合模式](src/hybrid.rs) · [NE](src/win16_ne.rs) · [LE](src/win386_le.rs) |
| 正确性验证 | [DOS 测试](tests/e2e_dos.rs) · [Lean](lean/Rust16Formal/) · [SMT](formal/) · [目标文件验证](formal-mir/) |
| 8088 标识 | [C++ 渲染器](tools/artwork/) · [方形图标](docs/assets/rust16-icon.png) |

Rust16 采用 [MIT 许可证](LICENSE)。
