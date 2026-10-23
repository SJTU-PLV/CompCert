# P0-1.5：端到端构建恢复记录

执行日期：2026-10-23。所有状态来自严格 P0-1 benchmark，没有放宽退出码或输出比较。

## Runtime 与路径

`runtime/ptr.rs` 和 `runtime/callback.rs` 已在当前 HEAD `0aba520a` 中跟踪，恢复前的
hash 分别为 `9719c72c84ece2c31b13f7ac35d4fcc47bb40650` 和
`8e2b42f51befd0bc825dd974a9f9c1e249237379`。本轮没有修改两者。

当前 PrintRustlight 源码还依赖 2026-04-24 曾创建但未提交的 `runtime/stdio.rs`。
本轮按当时成功应用的原始内容恢复该文件。打印器原先嵌入开发者个人绝对路径；现改为
同目录相对模块路径 `ptr.rs`、`callback.rs`、`stdio.rs`。benchmark 从 `--runtime`
指定目录复制三者到每个独立 case，已从 `/tmp` 作为启动 cwd 验证 fib PASS。

独立使用 ccomp 导出后，也需要将这三个 Runtime 模块放在生成 `.rs` 的同一目录；
README 已补充命令。仓库内另外仍有与本轮编译链无关的个人路径：AI_PIPELINE.md 的
旧文档示例，以及 paper/clight2rust_beamer.fls 构建记录。本轮未扩大范围修改它们。

## ccomp 重建与独立导出

工具链实测：rcompcerto switch 内 Coq 8.12.0、OCaml 4.10.0、Menhir 20230608；
rustc 1.94.0；Apple Clang 21.0.0；宿主为 arm64 macOS。coqrel/LogicalRelations.vo
存在。当前 Makefile.config 配置为 x86_64 macOS，已有 ccomp 也是 x86_64 Mach-O。

执行 `opam exec --switch=rcompcerto -- make -j2 ccomp` 成功。构建重新编译了修改过的
PrintRustlight.ml 和 Driver.ml 并链接 ccomp；链接器仅报告 opam 的 str/unix 搜索路径
不存在警告。最终实验使用的 ccomp SHA256 为
`b5a81a08c3c52a3ccab023237db262155524aab65fbe540040b022298ff0d8c5`。

原先 `-drustlight` 在打印 Rust 后继续 RustIR → Clight → RTL/Asm 后端，使 sha1 已有
完整 Rust 产物仍因 RTLgen 返回 2。Driver 现在将显式 `-drustlight` 作为 export-only
模式：C parsing → SimplExpr → Clight2Rustlight → PrintRustlight 后返回 0，不汇编、
不链接。`-dall` 仍保留旧的完整编译路径，避免破坏普通 C 编译。

回归脚本 `tests/test_rustlight_export.sh` 使用 sha1 验证：命令成功、Rust 非空、三个
模块引用为相对路径、未生成 a.out/sha1.o/sha1.s。另实测 `ccomp -dall fib.c` 仍产生
可执行文件和 fib.rs。

## 实验结果

恢复 Runtime、但使用旧 ccomp 的原始基线为：PASS 23、TRANSLATION_FAIL 1（sha1）、
RUST_RUNTIME_FAIL 1（vmach）。这验证了此前 24 个 RUST_COMPILE_FAIL 的主因确为
Runtime 文件丢失。

从当前源码重建后，fib 完整通过：C 编译/运行、翻译、Rust 编译/运行均返回 0，stdout
字节及退出码一致。从 `/tmp` 启动同一测试也通过。

最终命令：

```sh
python3 -m unittest discover -s tests -v
sh tests/test_rustlight_export.sh
python3 benchmark.py --keep-failures --results /tmp/clight2rust-p015-final.csv
git diff --check
```

最终 25 个测试的阶段统计：

| 项目 | 数量 |
| --- | ---: |
| C 编译成功 | 25 |
| C 执行成功 | 25 |
| Clight2Rust 翻译成功 | 25 |
| Rust 编译成功 | 18 |
| Rust 执行成功（退出 0） | 17 |
| stdout 与退出码均一致 | 17 |
| PASS | 17 |
| RUST_COMPILE_FAIL | 7 |
| RUST_RUNTIME_FAIL | 1 |
| TIMEOUT / OUTPUT_MISMATCH / EXIT_CODE_MISMATCH | 0 |

PASS：almabench、binarytrees、example、fannkuch、fftsp、fftw、fib、integr、lists、
mandelbrot、nbody、nsieve、nsievebits、perlin、qsort、siphash24、spectral。

RUST_COMPILE_FAIL：aes、bisect、chomp、fft、knucleotide、sha1、sha3。主要错误为生成代码
对 immutable string static 使用 `&mut`、在 safe 上下文访问 `static mut`，以及 sha1
访问 union field 缺少 unsafe。这些是当前源码的真实生成代码问题，本轮未修改核心规则。

vmach 的 Rust 编译成功，但运行在 ptr.rs 的 `pointer index before allocation start` 检查
panic，进程以信号退出；C 端返回 0。按范围限制保留该失败，未放宽 Runtime 语义。

sha1 的原 RTLgen 错误已从 Rust 导出路径移除：翻译现在返回 0且 Rust 文件完整生成。
但 sha1 尚未 PASS，最终状态是 RUST_COMPILE_FAIL；这准确区分了无关后端错误与生成
Rust 本身的编译错误。

CSV 与 JSON 的 25 个 benchmark 名称/状态逐项一致。完整报告为
`/tmp/clight2rust-p015-final.csv` 和 `/tmp/clight2rust-p015-final.json`；失败 case 及原始
日志保存在 JSON 中记录的 `/private/tmp/benchmark-iudirpjq` 实验目录。
