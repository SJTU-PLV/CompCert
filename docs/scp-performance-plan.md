# SCP P0-2 性能实验方案

## 目标与测量边界

性能实验分开报告三类成本，不能混为一个总时间：

1. `ccomp -drustlight` 的翻译耗时。
2. `rustc` 编译生成 Rust 的耗时；C 编译耗时也单独记录，用于说明实验准备成本。
3. 已编译 C/Rust 程序的执行耗时，作为运行性能比较主体。

P0-2 应只纳入稳定翻译、编译、运行并通过严格 stdout/退出码比较的程序。`vmach` 单列为不支持案例，不进入 slowdown 几何平均。失败和超时必须保留原状态与日志，不能用成功轮次替换失败轮次。

## 固定工具链与构建配置

- 从干净、带 tag 的基线 checkout 开始，记录 commit、tag、dirty 状态和 `ccomp`/Runtime SHA-256。
- 固定 opam switch、Coq、OCaml、Menhir、Python、rustc、Clang/GCC 版本。
- C 和 Rust 都生成本机 `arm64-apple-darwin` 可执行文件，确认 target triple、ABI 和架构一致。
- 运行性能建议比较 `clang -O3` 与 `rustc -C opt-level=3`；同时固定 panic、overflow-check、codegen-units、LTO 等选项并完整公开。若沿用 benchmark 当前 `gcc -O3` 和 `rustc -O`，须明确 Apple 的 `gcc` 实际为 Apple Clang，且 `rustc -O` 等价配置应在该版本上记录。
- 主结果不混用 CompCert 生成的机器码与 Clang/Rust 机器码。`ccomp -drustlight` 是翻译阶段；若另比较 CompCert C 后端，应作为单独实验组并说明优化能力差异。
- 当前基线的 `ccomp` 是 x86_64 Mach-O，在 Apple Silicon 上通过 Rosetta 执行，而 Clang/rustc benchmark 是原生 arm64。P0-2 应优先用原生 arm64 OCaml/opam switch 重新配置并构建 ccomp；若无法做到，翻译耗时必须标记为 `x86_64/Rosetta`，只在同一配置内比较，不能与原生编译耗时作直接工具效率结论。
- 保存完整命令数组，而不只记录简写标签。

## 执行协议

每个 benchmark/实现执行以下协议：

1. 先做一次严格正确性检查，确认本轮二进制 stdout 字节和退出码匹配。
2. 每个新编译的二进制至少预热 5 次；预热数据记录但不进入统计。对运行超过数秒的程序可将预热减到 2 次，但必须预先统一规则并在元数据中记录。
3. 正式记录至少 30 个独立样本。建议采用交错、随机但可复现的顺序，例如每个 block 随机选择先运行 C 还是 Rust，记录随机种子，降低温度、后台任务和时间漂移造成的顺序偏差。
4. 单次样本使用单调高精度时钟，例如 Python `time.perf_counter_ns()`；记录原始纳秒整数，禁止从格式化文本反推时间。
5. 每轮设置统一超时。超时、signal、非零退出码或输出变化均记为失败样本，不静默丢弃。只有预先定义的系统干扰规则可以剔除样本，并同时保存原始值和剔除原因。
6. 编译/翻译耗时同样至少测量 30 次，但必须使用独立临时目录。分别报告冷缓存和稳定缓存策略；主结果建议使用稳定缓存、相同输入及交错执行，额外给出首轮冷启动数据。

## 过短程序

如果一次执行接近进程启动和计时分辨率，不能直接用极小的单次差值计算 slowdown。采用校准后的批量执行：

- 先试运行，选择批量次数 `K`，使每个正式样本的总时间至少 200 ms，优选 0.5–2 s。
- 每个正式样本连续运行同一二进制 `K` 次，保存总时间并除以 `K`；C 与 Rust 使用相同 `K`。
- 若 benchmark 支持明确、语义相同的规模参数，可在 C/Rust 两侧使用同一增大输入；不得只扩大某一实现，也不得选择对某一方更有利的规模。
- 进程内循环会改变启动成本、allocator 状态和全局状态，仅在能证明重复调用等价时使用；否则选择外部批量启动并单独说明启动开销。
- `K` 和输入规模在查看最终 slowdown 前冻结，并写入配置文件。

## Apple Silicon/macOS 噪声控制

- 接通电源，关闭低电量模式，记录电源状态；保持固定显示、电源设置。
- 在同一台机器、同一用户会话中运行；记录机型、芯片、P/E core 数、内存、OS build 和可用磁盘空间。
- 开始前留出空闲冷却时间，避免刚完成大规模编译后的热降频；记录实验开始/结束时间和环境温度（若可得）。
- 关闭索引、备份、同步、浏览器构建任务等可控后台负载，但不修改系统安全设置。保存每个样本的 wall time，并尽可能记录负载、CPU 时间和 involuntary context switches。
- macOS 调度可能在性能核和效率核之间迁移，系统没有稳定通用的 CPU affinity 接口。主实验使用足够长的样本、交错顺序和 30 次以上重复降低影响；不能声称固定到单一性能核。
- 不在不同 Rosetta/native 模式之间混合。运行前用 `file` 或 `lipo -info` 验证所有二进制均为 arm64。
- 单次完整实验应在一个连续时间窗口完成；如果跨日期重复，保留 run ID，作为独立 replicate，而不是无标记合并。

## 统计方法

每个 benchmark 分别报告：

- C/Rust 样本数、失败数；
- 中位数；
- 算术平均值；
- 样本标准差；
- 最小值、最大值及建议的四分位距；
- slowdown，定义为 `Rust time / C time`。

若按交错 block 配对，优先对每个 block 的 Rust/C 比值计算中位数与置信区间，同时给出两侧独立统计。总体 slowdown 使用通过案例 slowdown 的几何平均：

```text
geomean = exp(mean(log(slowdown_i)))
```

不能将失败、零时间或超时伪造为数值加入几何平均。建议通过固定随机种子的 bootstrap 给中位数和几何平均提供 95% 置信区间。离群值不自动删除；如展示稳健统计，也必须同时保留全部原始数据。

## 数据格式

保留三层数据，均使用稳定字段名：

1. `run-metadata.json`：commit/tag、dirty 状态、SHA-256、工具链、OS/CPU、电源配置、命令、优化选项、随机种子、预热和批量规则。
2. `samples.csv` 或 JSON Lines：每一行一个原始样本，字段至少包括 `run_id, benchmark, implementation, phase, repetition, warmup, batch_size, duration_ns, exit_code, stdout_sha256, status, timestamp`。
3. `summary.csv`：每个 benchmark/phase 一行，包含样本数、失败数、median/mean/stddev、C/Rust slowdown 和置信区间。另输出 `paper-table.csv`，列名和单位固定，可直接由脚本转换成 SCP LaTeX 表格。

建议的论文表字段为：

```text
benchmark,c_median_ms,rust_median_ms,slowdown,
c_stddev_ms,rust_stddev_ms,n,status
```

LaTeX 只从冻结的 `paper-table.csv` 生成，避免手工复制和选择性取值。原始样本、摘要、生成脚本、配置和日志共同归档，并分别计算 SHA-256。

## 预注册检查项

正式运行前冻结：benchmark 集、排除规则、输入、优化级别、预热次数、正式次数、batch 阈值、随机种子、超时和统计公式。完成后报告全部稳定成功案例以及所有失败案例。不得根据 slowdown 结果改变输入、删除不利样本、选择最快轮次或为 C/Rust 使用不对称环境。

本方案只定义 P0-2；P0-1.8 不修改 `benchmark.py`，也不实施重复性能测量。
