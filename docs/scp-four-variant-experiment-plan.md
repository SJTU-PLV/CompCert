# P0-2H.1：四配置性能消融实验基础设施

## 1. 实验设计

同一 C benchmark 对应五个 implementation：

| ID | ccomp flags | rustc flags |
|---|---|---|
| `c` | 不适用 | 不适用；Clang/GCC `-O3` |
| `runtime_only` | 无 | `-O --cap-lints=allow` |
| `static_first` | `-fstatic-direct` | 同上 |
| `struct_access` | `-fstruct-access` | 同上 |
| `combined` | 两个 flag | 同上 |

配置保存在 `experiments/performance_ablation_config.json`。variant ID 必须匹配
`[a-z][a-z0-9_]*`，`c` 是保留 ID。每个 variant 具有独立生成目录、Rust 源文件、
可执行文件和运行目录，输出文件在每次 process launch 前清除。

旧 `performance_config.json` 不含 `rust_variants`，自动映射为历史 `c/rust` 两实现，
不会静默启用任何优化。

## 2. 单 block 随机交错

每个 warmup 或正式 block 都从完整列表
`[c, runtime_only, static_first, struct_access, combined]` 开始，通过固定 seed 与 benchmark
名称派生的 RNG shuffle。`raw_samples.csv` 保存 `block`、`order_in_block` 和
`implementation`，因此实际顺序可重建。

校准阶段先单独探测五个实现。batch size 按最快实现达到目标 200 ms 计算，并由最慢
实现的 10 秒预测上限约束；最终五个实现使用完全相同的 batch size。batch 内仍是重复
启动独立外部进程，不改成进程内循环。该时间包括进程启动、程序执行、pipe 收集和严格
输出检查，不能描述成纯算法时间。

## 3. 原始样本与编译数据

`raw_samples.csv` 保持旧字段并增加可选 `stderr_sha256`。每行包含 benchmark、实现、
block、顺序、warmup、batch size、总时间、归一化时间、退出码、valid、错误类型、完整
失败诊断、stdout/stderr hash 和时间戳。失败行不会被删除。

编译数据仍独立写入 `compile_times.csv`：

- `c_compile` 每次 repetition 一项；
- `translation:<variant>` 每个 variant 一项，command 明确记录 ccomp flags；
- `rust_compile:<variant>` 每个 variant 一项，所有 variant 使用相同 rustc flags。

翻译和编译时间不进入 execution slowdown。

## 4. 统计定义

对 benchmark `b` 和 Rust variant `v`：

```text
slowdown(b,v) = median(time(b,v)) / median(time(b,c))
change(b,v)   = median(time(b,v)) / median(time(b,runtime_only)) - 1
```

对 `combined` 还分别输出相对 `static_first` 和 `struct_access` 的同口径变化及配对
bootstrap CI，用于区分组合优化的额外收益。

headline 指标是 **ratio of medians**。另外输出
`paired_median_ratio_vs_*`，它是同 block 比值的中位数（median of ratios），两者不会
混用名称。

95% bootstrap CI 以完整 measurement block 为重采样单位；每次抽中的 block 同时提供
分子和分母，再计算 ratio of medians。这保留了同 block 样本的配对关系，而不是错误地
把四组 Rust 样本当成独立总体。

跨 benchmark：

```text
geomean(v) = exp(mean_b(log(slowdown(b,v))))
```

只要某个预检通过的 benchmark 存在缺失或 invalid sample，该 benchmark 的全部实现都
标记 `MEASUREMENT_FAIL`，不会从某一 variant 的聚合中静默删除慢样本。

## 5. 旧数据兼容

- 旧配置仍输出旧 `summary.csv`、`paper_table.csv` 列和单一
  `geometric_mean_slowdown`。
- 新配置的 `summary.csv` 使用 long format：每 benchmark/implementation 一行；
  `summary.json` 增加 `geometric_mean_slowdown_by_variant`。
- 复制 P0-2C 的 manifest、preflight、raw samples 和 compile times 后用新 analyzer 重建，
  几何平均仍为 `12.67421543918185`，与原结果逐值相同。
- 原 P0-2C 目录没有被修改或覆盖。

## 6. Provenance 与正式门禁

manifest 保存 HEAD、完整 porcelain status、配置内容及 SHA-256、关键脚本和 Runtime
hash、工具版本、OS/CPU/架构、ccomp/Rosetta 状态、seed、实现列表和实际环境观察。
macOS 上记录 `pmset -g batt`、`pmset -g therm` 与 CPU 占用最高的进程，执行结束后再
记录一次。

自动检测不能证明温度或后台负载受控。多 variant 正式门禁要求 operator 通过命令行
明确确认；有效确认同时写入 manifest，避免修改已提交配置后反过来触发 dirty-worktree：

- `stable_power: true`；
- `thermal_stable: true`；
- `background_load_controlled: true`。

此外继续要求非 smoke、clean worktree、25 项、编译阶段开启、5 次预热、30 次执行、
30 次编译和 200 ms batch target。

## 7. Dry-run 结果

目录：`.experiments/p02h1-four-variant-dry-run-20261128-final/`。

- benchmark：almabench、nbody、sha3、siphash24；
- 1 次预热，3 次正式 block，20 ms target；
- 80 行执行样本，16 个 block，每个 block 恰有五种 implementation，stdout/stderr
  hash 字段完整；
- invalid execution samples：0；
- 36 行编译/翻译样本，invalid：0；
- 四个 variant 均通过严格 stdout、退出码和声明文件预检；
- `formal_results=false`，全部降级门禁均在 manifest 中明确列出。

Dry-run 几何平均仅用于验证 analyzer：Runtime-only 70.0009x、Static-first 59.2656x、
Struct-access 66.2051x、Combined 56.2433x。只有四项、三次样本且环境不受控，禁止作为
SCP 性能结论。

旧配置 dry-run 使用 fib，仍产生 `c/rust` 数据并成功分析；slowdown 为 1.1232x，同样
不具论文意义。

## 8. 正式命令

在提交/冻结源码、接通稳定电源、控制后台负载并真实填写环境确认后：

```bash
python3 experiments/performance.py --stage all \
  --config experiments/performance_ablation_config.json \
  --confirm-stable-power --confirm-thermal-stable \
  --confirm-background-load-controlled \
  --experiment-dir .experiments/scp-four-variant-YYYYMMDD
```

中断后使用同一目录分别恢复 `compile`、`execute` 或 `analyze` 阶段；后续阶段拒绝与
manifest 不一致的命令行测量参数。

## 9. 输出结构

```text
.experiments/scp-four-variant-YYYYMMDD/
  manifest.json
  preflight.json
  failures.json
  calibration.json
  raw_samples.csv
  compile_times.csv
  compile_summary.csv
  summary.csv
  summary.json
  paper_table.csv
  prepared/<benchmark>/
    program_c
    c_run/
    rust_variants/<variant>/<benchmark>.rs
    rust_variants/<variant>/program_rust
    rust_runs/<variant>/
  logs/
```

## 10. 当前未满足条件

截至 2026-11-28：工作树为 dirty；dry-run 明确使用 `--smoke`；只选择 4 项；预热、
执行、编译次数和 batch target 均低于正式阈值；环境确认仍为 `unknown`。此前还观察到
电池放电和明显后台 CPU 活动。因此目前只能说明框架已通过 dry-run，不能开始或宣称
正式 P0-2H.2 数据采集。
