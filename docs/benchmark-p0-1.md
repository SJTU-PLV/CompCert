# P0-1：benchmark 正确性与实验记录

`python3 benchmark.py` 扫描实际的 `test/c/*.c`（25 个，包含 example，不递归扫描
`test/c/c2rust/`）。这是旧脚本的扫描范围；`rustexamples/compiler_tests/` 是另一套
Rust → CompCert 测试，未并入本次 C → Rust 差分测试。

## 运行与产物

```sh
python3 benchmark.py --help
python3 -m unittest discover -s tests -v
python3 benchmark.py --keep-failures --results /tmp/clight2rust-p01-strict.csv
python3 benchmark.py --only sha1 --continue-translation-failure --keep-failures \
  --results /tmp/clight2rust-p01-sha1-diagnostic.csv
```

CSV 默认仍为 `benchmark_results.csv`，同时写入同名 JSON。原字段 Benchmark、Status、
C_Time、Rust_Time、Overhead、Note 保留；Status 从旧 OK 等值迁移为下表值，统计脚本应
使用 `Status == "PASS"`。时间单位是秒，未执行阶段的兼容时间字段为 0，JSON 的阶段
记录为 null。Overhead 仅 PASS 时计算，是单次诊断数值，不是可靠性能实验结果。

每次实验在结果文件旁创建唯一的 `benchmark-*` 目录，永久保存独立 results.csv/json；
默认文件名是本次结果的副本，会更新已有同名报告。各 case 再用独立临时目录，C/Rust
各有独立运行 cwd。只删除本次创建的 case 目录；`--keep-failures` 保留失败 case 的
Rust、可执行文件、编译器附带输出、逐阶段 stdout/stderr 原始字节日志及 result.json。
即使不保留中间目录，JSON 也保存完整 stdout/stderr 的 base64 和最多 4096 字节的可读
预览；预览中的替换字符不参与比较。命令以参数数组记录，连同 cwd、退出码、耗时、
错误类别、环境版本、Git HEAD/工作区状态、源文件 SHA256、ccomp SHA256 和 UTC 时间。

每个程序默认超时 10 秒，每个编译/翻译阶段 60 秒，可分别配置。POSIX 超时杀死整个
新建进程组，保留已捕获输出与实际终止退出码。标准输入默认为空（EOF），不会继承
交互终端输入。脚本全通过返回 0，有测试失败返回 1，CLI 用法错误返回 2。

## 实际编译链与原有问题

1. GCC 用 `-O3 -Wno-return-type -Wno-implicit-int` 编译 C，再运行可执行文件。
   新脚本补充 `-lm`，使 Linux 上数学函数可以正常链接；不改源程序。
2. `ccomp -drustlight <绝对源路径>` 在独立 cwd 导出 `<stem>.rs`。
   `driver/Driveraux.ml` 的 output_filename 使用源文件 basename。
   `driver/Compiler.v` 的 transf_rustlight_program_temp 先打印 Rust，随后继续
   RustIR → Clight → 后端；`driver/Driver.ml` 还会汇编和链接。因此 `.rs` 存在不代表
   命令成功，`-S` 也不能绕过前面的后端错误。本次保留原命令，不改变算法。
3. `rustc -O --cap-lints=allow -L <runtime> <case.rs> -o <exe>` 后运行 Rust。
   `-L` 只是库搜索路径，并不会修复生成代码的 `#[path]` 模块路径。实际
   `runtime/` 是 CompCert C runtime；README 宣称的 ptr.rs/callback.rs 不在目录中。
   当前 PrintRustlight.ml 还引用绝对路径下的 ptr.rs/callback.rs/stdio.rs。
4. 旧脚本发现 `.rs` 就忽略非零翻译退出码，可能把后端失败甚至旧产物当成成功；
   复用 `test/test_run`，在调用者 cwd 查找、移动、删除文件，容易污染实验与用户文件。
   `.strip()` 忽略空白差异，退出码被压缩成布尔值，stderr 被丢弃，超时和 panic
   混在一起，编译没有超时，二进制输入输出的日志和实验环境也不完整。
5. 旧脚本运行 cwd 依赖调用位置，knucleotide 的 Results/knucleotide-input.txt
   因此可能找不到。本脚本把实际输入复制到两侧目录，避免 C 写文件影响 Rust。
   DriverRust.ml 的模块初始化甚至会在 `ccomp -version` 时创建 rust_compile.log，
   因此版本探测同样在隔离目录执行。

## 判定规则

所有命令、日志分别记录。按执行顺序遇到编译/启动/超时阻断则停止；后续阶段为 null。
C 正常退出但返回非零时仍继续尝试 Rust，以便比较退出码；不把两侧相同非零当作 PASS。

| Status | 规则 |
| --- | --- |
| SETUP_FAIL | 输入复制失败或声明的相对文件路径无效 |
| LAUNCH_FAIL | 无法启动子进程，例如不存在的 gcc/rustc；Failure_Stage 标明阶段 |
| TIMEOUT | 任一阶段超时；与启动失败、非零退出分别记录 |
| C_COMPILE_FAIL | GCC 非零退出 |
| C_RUNTIME_FAIL | C 被信号终止；或比较时发现两侧均相同非零退出 |
| TRANSLATION_FAIL | ccomp 非零退出或未生成新 Rust 文件 |
| RUST_COMPILE_FAIL | rustc 非零退出 |
| RUST_RUNTIME_FAIL | Rust 被信号终止 |
| EXIT_CODE_MISMATCH | 两侧正常终止但退出码不同（包括 Rust panic 常见的 101） |
| OUTPUT_MISMATCH | 两侧均退出 0，但 stdout 字节不同 |
| FILE_MISMATCH | stdout/退出码匹配，但声明的输出文件不同或缺失 |
| PASS | 翻译命令、产物、编译均成功，两侧退出 0，stdout 和声明文件精确匹配 |

运行比较先处理信号、退出码，再处理 stdout、文件。即使退出码不一致，JSON 仍单独
记录 Stdout_Equal。stderr 捕获保存，但不作为相等条件。未比较是 null，不能统计为一致。

`--continue-translation-failure` 只在 ccomp 正常返回非零且生成 `.rs` 时继续诊断，
不会忽略启动异常/超时。compatibility_used 为 true、Translation_Success 为 false，
退出码和日志始终保存。若后续 Rust 编译失败，最终状态为 RUST_COMPILE_FAIL；
若行为全部匹配，最终仍为 TRANSLATION_FAIL，绝不会变为 PASS。

## 显式测试配置

`--config policy.json` 接受按 benchmark stem 索引的对象，例如：

```json
{
  "knucleotide": {
    "stdout_mode": "exact",
    "inputs": ["Results/knucleotide-input.txt"],
    "args": [],
    "stdin": "",
    "output_files": []
  }
}
```

inputs 从 C 源目录复制到两个运行目录，必须为不含 `..` 的相对文件路径。
knucleotide 未指定非空 inputs 时默认复制上述已存在的 fixture。stdin 是 UTF-8 文本，
args 同时传给两侧。output_files 可指定简单相对输出文件，精确比较字节并记录 SHA256；
缺失文件不视为相等。本阶段不做目录树、元数据或复杂文件系统差分。
stdout_mode 是未来特殊格式比较的显式扩展接口，目前只支持 exact，任何其他模式报错。
将来新增模式必须在代码、配置与实验记录中说明语义，不能隐式归一化。

## 本地验证（2026-10-23）

> 本节是恢复 Runtime 之前的 P0-1 历史结果。恢复并重新构建后的 P0-1.5 结果见
> [P0-1.5 记录](benchmark-p0-1.5.md)，不应继续用本节判断当前 Runtime 状态。

- 15 个 unittest 全部通过，不需要构建 CompCert；包括字节/尾部空白/非 UTF-8、
  退出码、相同非零退出、翻译失败留产物、诊断继续、旧产物隔离、实际子进程超时和
  启动失败、两类编译错误、信号、输出文件缺失、拒绝归一化、CSV/JSON 一致性。
- 本地 Apple Clang 21.0.0（gcc 命令）、rustc 1.94.0、ARM64 macOS；现有 ccomp
  是 x86_64 Mach-O，报告版本 3.13。rcompcerto switch 提供 Coq 8.12.0、OCaml
  4.10.0、Menhir 20230608。本次没有重新构建 ccomp，也不能把已有二进制等同于
  从当前源码可复现构建；JSON 记录其 hash 便于区分。
- 严格运行全部 25 个顶层 C：PASS 0，RUST_COMPILE_FAIL 24，TRANSLATION_FAIL 1，
  TIMEOUT 0，OUTPUT_MISMATCH 0。25 个 C 均编译和运行成功；Rust 程序均未进入运行，
  因此输出不一致数量为 0 **不代表输出已验证一致**。
- 24 个 Rust 编译失败均报告缺失 runtime/ptr.rs。sha1 在生成 Rust 后退出 2：
  `In function SHA1_add_data: RTLgen: type mismatch on return`。
  对 sha1 单独启用诊断继续后，rustc 同样因缺失 ptr.rs 失败；翻译失败事实保留。
- CSV 与 JSON 逐 benchmark 状态一致；`git diff --check` 通过。

这不是成功的端到端等价性验证，也没有证据断言这些环境/后端问题是本次修改引入的回归。
后续需独立解决 runtime 文件缺失、打印器绝对路径、sha1 后端错误及二进制/源码一致性。
P0-2 的重复性能测量、P0-3 的安全性审计（包括 Miri）及新指针测试均未实施。
