# SCP 实验基线（P0-1.8）

## 基线身份与工作树

- 记录日期：2026-10-23（Asia/Shanghai）。
- 分支：`c2rust-light`。
- HEAD：`0a238d6e6be67a857467139bf2068ac83efe55cd`（`recover success rate to 21/24`）。
- 工作树：存在未提交修改；本基线不能只用 HEAD 复原，必须同时保存下列源码、测试和文档差异。
- `git ls-files --deleted`：为空，没有被跟踪文件遭到删除。
- 基线实验目录：`.experiments/scp-p018-baseline-20261023/`。该目录由根级 `.gitignore` 规则完整忽略，不进入源码提交。

当前未提交的版本相关文件分为：

| 类别 | 文件 |
|---|---|
| Runtime 源码 | `runtime/ptr.rs`、`runtime/callback.rs` |
| Rust 打印器 | `rustfrontend/PrintRustlight.ml` |
| Runtime 测试 | `tests/runtime_ptr.rs`、`tests/test_runtime_ptr.sh` |
| static/union 测试 | `tests/static_union/*.c`、`tests/test_static_union.sh` |
| 阶段文档 | `docs/benchmark-p0-1.md` 至 `docs/benchmark-p0-1.7b.md`、`docs/ptr-recovery.md` |
| 基线文档 | 本文和 `docs/scp-performance-plan.md` |
| 忽略规则 | `.gitignore` |

`benchmark.py`、Python 单元测试、字符串常量测试、Rustlight export 测试和 `runtime/stdio.rs` 在该 HEAD 上没有未提交差异。原始 `test/c/` benchmark、`Clight2Rustlight.v` 和 `SplitTree.v` 均未修改。

重建产生的 `rustparser/RustsurfaceLexer.ml`、`RustsurfaceParser*.ml/.mli`、automaton/conflicts/messages 文件以及根目录 `rust_compile.log` 是生成物。本轮没有删除它们，而是在 `.gitignore` 中使用根路径精确规则排除；没有放开其他生成文件。

完整的 tracked 工作树文件及 SHA-256、未提交版本相关文件及 SHA-256、Git 状态和环境快照保存在：

```text
.experiments/scp-p018-baseline-20261023/manifest/
```

HEAD 固定所有已跟踪文件；`working-tree.sha256` 固定每个 tracked 文件在含未提交修改时的实际内容；`uncommitted.sha256` 单独固定需要纳入检查点的修改和新增文件。关键文件校验值为：

| 文件 | SHA-256 |
|---|---|
| `ccomp` | `6c44eb387bc2753219d16aa80a7f1b4818d66f7442680ee43cbab97ddee471fb` |
| `benchmark.py` | `7e37e775e0301a5e8b0684a9ef7c9109ab8351950cf0c769251ff0600fa86ead` |
| `runtime/ptr.rs` | `1b9c5ee15da3f28d1b17d3e3ee6ff7502900c7c25872a3b8ab01f2fa05db3fa3` |
| `runtime/callback.rs` | `e0dcccd63362287be6d327d82165e9aae7e1db02e7f90fb0ad66f5eb2922dd18` |
| `runtime/stdio.rs` | `b622f1e34e0cbf9c33220f6cf9b97646a1fb12fb1bfbe6c80d9671005520043f` |
| `rustfrontend/PrintRustlight.ml` | `14137855680dc71b0f00a50bd166dfd1df2ca5d59c47da799f2b965bbe97b99d` |

## 工具链与机器

| 项目 | 版本或配置 |
|---|---|
| CompCert | 3.13，`./ccomp -version` |
| opam switch | `4.14.0+options`，构建时显式使用 `rcompcerto` |
| Coq | 8.12.0（以 OCaml 4.10.0 构建） |
| OCaml | 4.10.0 (`ocamlc`/`ocamlopt`) |
| Menhir | 20230608 |
| Python | 3.13.5 |
| rustc | 1.94.0 (`4a4ef493e`, LLVM 21.1.8)，host `aarch64-apple-darwin` |
| GCC 命令 | Apple clang 21.0.0，target `arm64-apple-darwin25.6.0` |
| Clang | Apple clang 21.0.0，target `arm64-apple-darwin25.6.0` |
| make | GNU Make 3.81 |
| Git / opam | Git 2.49.0 / opam 2.3.0 |
| OS | macOS 26.6.2 (build 25G83)，Darwin 25.6.0 |
| 架构 | Apple Silicon arm64，Apple M4 |
| CPU | 10 cores（4 performance + 6 efficiency） |
| 内存 | 16 GB |
| 机器型号 | MacBook Air, Mac16,12 |

当前 `Makefile.config` 为 CompCert C 后端指定 `-arch x86_64`，重建所得 `ccomp` 也是 Mach-O x86_64 可执行文件，在 Apple Silicon 上依赖 Rosetta。rustc host 以及 Apple Clang 目标是 arm64；本轮 benchmark 中实际执行的 C/Rust 程序均由后两者生成。这个差异不影响 stdout/退出码正确性比较，但会影响未来对翻译和编译耗时的解释。

系统序列号、Hardware UUID 和设备 UDID 不写入实验基线。

## 构建

从当前源码执行：

```sh
opam exec --switch=rcompcerto -- make -j2 ccomp
```

构建成功并完成 `Linking ccomp`。链接器报告 opam 中 `lib/ocaml/str` 和 `lib/ocaml/unix` 搜索目录不存在，但未导致失败。重建后的 `ccomp` SHA-256 如上。

Rust Runtime 由生成程序通过 `#[path = "ptr.rs"]`、`callback.rs` 和 `stdio.rs` 引用；benchmark 将三个文件复制到每次运行的独立目录。Runtime 没有独立语义版本号，因此本基线以 Git 状态和三个文件的 SHA-256 标识其版本。

## 回归测试

实际执行：

```sh
python3 -m unittest discover -s tests -v
sh tests/test_rustlight_export.sh
sh tests/test_string_literals.sh
sh tests/test_static_union.sh
sh tests/test_runtime_ptr.sh
```

结果：

- Python benchmark 框架：15/15 通过。
- 独立 `-drustlight` export：通过。
- 字符串常量：通过，包括只读、多指针读取、可变数组和拒绝常量写入。
- static/union：4 个端到端用例全部通过；没有生成 `unsafe fn`。
- Runtime Ptr：10/10 通过，覆盖跨类型长度、边界、offset、对齐、不可整除长度、owner 保活和动态借用共享。

Rustlight 相关脚本出现已有的 `__STDC_NO_THREADS__` 重定义警告，没有测试失败。

## 25 项 benchmark 基线

执行命令：

```sh
python3 benchmark.py --keep-failures \
  --results .experiments/scp-p018-baseline-20261023/results/benchmark.csv
```

结果文件：

```text
.experiments/scp-p018-baseline-20261023/results/benchmark.csv
.experiments/scp-p018-baseline-20261023/results/benchmark.json
.experiments/scp-p018-baseline-20261023/results/benchmark-jok3fdml/
```

结果文件 SHA-256：

- `benchmark.csv`: `a0f05a58b8f380322658c3266f6bf0906bde69112bf18ae5433e04a4b22b04d2`
- `benchmark.json`: `ecced1af2a2fc69921054c14e3b3f9ae9fb4854b535668e3ef36bb8b1d94fd0e`

实验目录内其他日志、manifest 和失败产物的逐文件校验值记录在 `manifest/artifacts.sha256`。

阶段统计：

| 指标 | 数量 |
|---|---:|
| C 编译成功 | 25/25 |
| C 正常运行 | 25/25 |
| Clight2Rust 翻译成功 | 25/25 |
| Rust 编译成功 | 25/25 |
| Rust 正常运行 | 24/25 |
| stdout 字节级一致 | 24/25 |
| 退出码一致 | 24/25 |
| 最终 PASS | 24/25 |

逐项状态：

| 状态 | benchmark |
|---|---|
| PASS | aes, almabench, binarytrees, bisect, chomp, example, fannkuch, fft, fftsp, fftw, fib, integr, knucleotide, lists, mandelbrot, nbody, nsieve, nsievebits, perlin, qsort, sha1, sha3, siphash24, spectral |
| RUST_RUNTIME_FAIL | vmach |

CSV 与 JSON 的 benchmark/status 映射完全一致。`vmach` 的 C 运行成功，Rust 在 `Ptr<u32>::load` 中以 `pointer index before allocation start` panic。

`vmach` 将内部代码指针转为 `long` 保存，之后再转换为指针。生成 Runtime 通过 `from_raw_parts(..., usize::MAX)` 恢复时无法关联原数组 allocation，导致合法的数组内向前跳转被误判。原始 C 还对负有符号整数左移，属于未定义行为；指针与 `long` 往返依赖实现定义行为。项目决定不再为该 benchmark 扩大支持范围，保持严格失败状态。

## 安全性与证据边界

当前已知限制包括：生成代码为 mutable static、union 和 FFI 边界生成局部 unsafe；Borrowed Ptr 没有 Rust 生命周期参数；`from_ref_const` 仍暴露写接口；跨类型 cast 不能证明初始化状态或目标位模式有效；分别构造的 raw Ptr 不共享动态借用状态；`usize::MAX` 未知范围不能证明真实对象边界；指针整数往返不保留 provenance；`free` 与 Rc aliases 的行为尚未形式化。

24/25 PASS 只证明这些固定程序在本机、当前工具链和所测输入上，C/Rust stdout 与退出码严格一致。它不是对所有输入的语义保持证明，也不是对生成代码或 `Ptr<T>` 内存模型的完整安全证明。

## 建议的 Git 检查点

建议先审查 manifest 和 diff，再将当前未提交工作按逻辑拆分：

1. `fix(rustlight): handle static and union compatibility boundaries`
2. `fix(runtime): preserve byte bounds across pointer casts`
3. `test: add rustlight runtime and static-union regressions`
4. `docs: record SCP experiment baseline through P0-1.8`

如果需要单一审阅点，也可合并为 `chore: establish reproducible SCP experiment baseline`。所有提交完成且工作树干净后，再创建 annotated tag `scp-baseline-p017b`；tag 注释应包含 24/25、工具链摘要及结果 JSON 的 SHA-256。本轮未创建 commit 或 tag。
