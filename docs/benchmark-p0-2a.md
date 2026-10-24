# P0-2A：SCP 性能评测基础设施

## 范围

本阶段新增独立的 `experiments/performance.py` 和
`experiments/analyze_performance.py`，没有修改 `benchmark.py`、翻译器、
Runtime 或原始 C benchmark。P0-1 的严格差分框架继续负责日常正确性回归；
性能脚本在计时前执行同等严格的独立预检。

## 流程

框架分为可单独恢复的四个阶段：

1. `prepare`：编译 C、执行 C、运行 `ccomp -drustlight`、编译并执行 Rust，
   比较 stdout 原始字节、退出码和声明的输出文件，并用 `file` 核实 C/Rust
   可执行文件架构。
2. `compile`：在每次新建的目录中分别测量 C 编译、Clight2Rust 翻译和
   Rust 编译；三者不合并成一个数字。
3. `execute`：先测量一次 C/Rust 程序并校准公共 batch size，然后按固定
   seed 在每个 block 内随机决定 C/Rust 先后，记录预热及正式样本。
4. `analyze`：只读取 `raw_samples.csv`、`compile_times.csv`、preflight 和
   manifest，重建全部统计结果，无需重新运行程序。

默认配置位于 `experiments/performance_config.json`，保留历史兼容命令
`gcc -O3` 和 `rustc -O`。LTO、codegen-units、panic、overflow checks 和
debug assertions 未显式指定，按工具链默认处理并在 manifest 中披露；这不表示
C 与 Rust 优化管线严格等价。Rust target 默认为 rustc host，也可在独立配置中
显式设置。不同配置不能混入同一实验目录。

`vmach` 默认以 `EXCLUDED_KNOWN_FAILURE` 写入 preflight、failures 和论文表，
不进入测量和几何平均，也不填虚构 slowdown。

## 计时与统计

执行计时使用 `time.perf_counter_ns()`。短程序选择同一个 C/Rust batch size：

```text
K = ceil(target_ns / min(single_C_ns, single_Rust_ns))
```

并受 `max_batch_size` 限制。这样较快一侧达到目标时间，两侧工作负载次数相同。
每个 batch 通过外部进程重复启动 K 次，保存总时间和 `total/K`。该数值包含进程
启动、程序运行和管道收集开销，不能描述为纯算法内核时间。

每个正式样本保留退出码、stdout SHA-256、有效性、总时间、batch size、归一化
时间、执行顺序和 UTC 时间。任何退出码、stdout 或声明输出文件变化都会使样本
失败；分析器不会静默丢弃失败或缺失样本。

每个 benchmark 报告 mean、median、样本标准差、min/max、IQR。主要 slowdown：

```text
median(Rust normalized duration) / median(C normalized duration)
```

大于 1 表示 Rust 较慢。95% CI 使用固定 seed 对两侧样本分别 bootstrap 中位数
后计算比值。跨 benchmark 只对 PASS slowdown 计算几何平均。

## Rosetta

manifest 根据主机架构和 `file ccomp` 检测当前 `ccomp` 为 x86_64/Rosetta；
翻译耗时必须以该标签报告，不能与原生 arm64 Clang/rustc 编译耗时作未经说明的
直接效率比较。预检确认 smoke test 的 C 和 Rust 可执行文件均为原生 arm64。

## 自测

执行：

```sh
python3 -m unittest discover -s tests -v
sh tests/test_rustlight_export.sh
sh tests/test_string_literals.sh
sh tests/test_static_union.sh
sh tests/test_runtime_ptr.sh
```

Python 25/25 通过，其中性能框架 10 项覆盖 slowdown、几何平均、描述统计、空样本、
失败排除、CSV round-trip、固定随机顺序、batch 归一化、非法时间及 CSV/JSON
一致性。既有四组 shell 回归全部通过。

Smoke test 命令：

```sh
python3 experiments/performance.py --smoke \
  --only fib --only sha1 --only qsort \
  --warmups 1 --repetitions 3 --compile-repetitions 1 \
  --batch-target-ms 20
```

结果目录：

```text
.experiments/scp-performance-20261024-003840-4147/
```

三个预检均 PASS，9 个编译/翻译样本及 24 个执行行（含 6 个预热行）均有效；
正式部分每种实现每个 benchmark 各 3 个样本。校准得到 fib batch=10，qsort 和
sha1 batch=1。manifest 的 `formal_results` 为 false，全部正式条件也逐项记录为
false。该目录只验证框架，任何时间或 slowdown 数字均不得用于 SCP 论文。

## 正式入口

冻结并审查默认配置后运行：

```sh
python3 experiments/performance.py --stage all
```

默认执行 5 次预热、30 次正式执行、30 次编译/翻译测量和 200 ms batch 目标。
只有选择全部 25 项、启用 compile 阶段且满足这些下限、没有 `--smoke` 时，manifest
才将 `formal_results` 标记为 true。正式运行尚未执行。

## 局限

- 外部 batch 无法剥离进程启动成本；需在论文中按端到端程序执行时间描述。
- macOS 无通用稳定 CPU affinity，P/E 核迁移和热状态仍可能造成噪声。
- 当前 ccomp 经 Rosetta，翻译时间存在额外混杂因素。
- 只有三次 smoke 样本，bootstrap CI 和 slowdown 没有研究解释价值。
- 当前 CI 对 C/Rust 样本分别重采样；block 交错用于减少时间漂移，但主指标是两侧
  中位数之比，不是逐对比值。
- 所测输入上的行为一致性不是完整语义保持或内存安全证明。
