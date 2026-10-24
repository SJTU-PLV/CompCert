# P0-2B：正式性能实验门禁审查与代表性预运行

## 结论状态

本轮没有生成可用于 SCP 的正式 24 项性能结果。原因不是程序或工具失败，而是正式
门禁不满足：P0-2A 的性能脚本、配置、测试和文档仍是未提交文件，工作树不干净。
框架按设计记录 `clean_worktree=false` 和 `formal_results=false`。本轮没有修改该标志、
没有绕过门禁，也没有 commit、tag 或 push。

当前检查点：

```text
branch: c2rust-light
HEAD: 9554dec12a2db9dfab93d1746458d497f6ea7038
tag at HEAD: scp-v1
```

完整 `git status` 和当前 tracked/untracked 文件 SHA-256 保存在：

```text
.experiments/scp-performance-20261024-004506-4931/git-status.txt
.experiments/scp-performance-20261024-004506-4931/worktree.sha256
```

## 环境

| 项目 | 实际值 |
|---|---|
| OS | macOS 26.6.2, build 25G83 |
| 机器 | MacBook Air Mac16,12 |
| CPU | Apple M4，10 核（4P + 6E） |
| 内存 | 16 GB |
| rustc | 1.94.0 (`4a4ef493e`), LLVM 21.1.8 |
| Rust host/benchmark | `aarch64-apple-darwin` / arm64 |
| `gcc` | Apple Clang 21.0.0，benchmark 为 arm64 |
| CompCert | 3.13 |
| `ccomp` | Mach-O x86_64，通过 Rosetta 运行 |
| Python | 3.13.5 |

配置保留历史基线：C 使用 `gcc -O3 -Wno-return-type
-Wno-implicit-int ... -lm`，Rust 使用 `rustc -O --cap-lints=allow`。Rust target
未显式指定，采用 rustc host。LTO、codegen-units、panic、overflow checks 和
debug assertions 使用工具链默认值，不能据此声称 C/Rust 优化程度完全相同。

## 方法审查

1. C/Rust 使用相同源码输入、参数、stdin、batch 次数和声明输出文件策略。
2. 两侧使用同一文件系统卷上的独立 sibling 工作目录；输入文件分别复制，避免一侧
   的文件状态污染另一侧。
3. stdout/stderr pipe 收集和 stdout 字节校验在计时范围内。对短程序会显著影响结果，
   因此测量对象是端到端外部进程时间，不是纯算法内核时间。
4. batch size 对 C/Rust 完全相同。Python 整数不会算术溢出；新增 10 s 慢侧预测上限，
   防止极端 slowdown 将单个 batch 放大为无界长任务。manifest 记录目标是否因上限
   未达到。
5. 每个 block 只包含一次 C 和一次 Rust，并由固定 seed 决定先后；不存在先跑完全部
   C 再跑 Rust 的顺序偏差。
6. warmup 行保存在 raw CSV，但分析明确排除。
7. 每个样本保留总耗时、归一化耗时、顺序、batch、退出码、有效性、stdout SHA-256
   和时间戳。缺失或重复样本导致 `MEASUREMENT_FAIL`。
8. slowdown 是两侧中位数之比；CI 对 C/Rust 样本独立 bootstrap 中位数后求比，与
   主指标口径一致，但不是 paired-ratio CI。
9. C 编译、Clight2Rust 翻译、Rust 编译和程序执行分别记录。
10. 只有严格 preflight PASS 的程序进入统计；`vmach` 明确写为
    `EXCLUDED_KNOWN_FAILURE`。
11. 每次编译在新建临时目录产生此前不存在的目标文件，并检查产物存在。直接调用
    clang/rustc/ccomp，不使用 Cargo incremental；文件系统和编译器进程仍可能利用 OS
    暖缓存，因此属于稳定缓存口径。
12. 声明输出文件在每次启动前删除；每侧目录独立。当前 benchmark 中 knucleotide 的
    输入也被分别复制。
13. 修复了长实验中断丢数据的问题：compile/execution CSV 现在每完成一个 benchmark
    就增量落盘，部分数据仍会因样本数不足而被分析器拒绝聚合。

## P0-2B 最小修复

只修改性能框架及测试：

- 新增 `batch_max_predicted_seconds = 10.0`，根据 C/Rust 单次探测的较慢一侧限制 K；
- calibration 记录两侧预测 batch 时间及 200 ms 目标是否达到；
- compile/execution 原始 CSV 按 benchmark checkpoint；
- calibration 失败被记录并继续，而不是丢失此前数据；
- 编译失败保存 stderr 摘要；
- manifest 采集不含设备标识符的 macOS/Apple 芯片信息；
- 新增 batch 上限单元测试。

没有修改翻译器、Runtime、C benchmark、PASS 定义、优化选项、slowdown 公式或失败排除
规则。

## 测试与代表性预运行

单元测试：

```sh
python3 -m unittest discover -s tests -v
```

结果为 25/25 PASS，其中性能框架 10/10 PASS。

预运行命令：

```sh
python3 experiments/performance.py --smoke \
  --only fib --only sha1 --only qsort --only nbody \
  --warmups 2 --repetitions 5 --compile-repetitions 1
```

数据目录：

```text
.experiments/scp-performance-20261024-004506-4931/
```

四个 benchmark 的严格 preflight 均 PASS；12 个编译/翻译样本、16 个 warmup 行、
40 个正式执行行全部有效，没有零值、负值、NaN、超时或输出变化。C/Rust 可执行文件
均为原生 arm64，`ccomp_via_rosetta=true`。

下表是**框架预运行数据，不是 SCP 正式结果**。单位为每次外部进程执行的归一化 ms；
每侧仅 5 个正式样本。

| benchmark | batch | C median ms | Rust median ms | slowdown | bootstrap 95% CI | C CV | Rust CV |
|---|---:|---:|---:|---:|---:|---:|---:|
| fib | 96 | 1.610 | 1.787 | 1.110 | [1.093, 1.157] | 0.82% | 2.56% |
| nbody | 6 | 34.189 | 1178.830 | 34.479 | [34.378, 34.759] | 0.45% | 0.14% |
| qsort | 4 | 54.104 | 398.922 | 7.373 | [7.318, 7.420] | 0.48% | 0.32% |
| sha1 | 8 | 20.586 | 620.212 | 30.128 | [29.033, 30.776] | 2.16% | 0.88% |

四项 pilot slowdown 的几何平均为 9.602。该值明显受 nbody 和 sha1 影响：只保留 fib
和 qsort 时几何平均约为 2.86。因此不能把 9.602 回答成“Clight2Rust 平均慢多少倍”，
更不能外推到 24 项。

描述统计：

| benchmark | C mean ± sd ms | C IQR ms | Rust mean ± sd ms | Rust IQR ms |
|---|---:|---:|---:|---:|
| fib | 1.613 ± 0.013 | 0.011 | 1.807 ± 0.046 | 0.088 |
| nbody | 34.115 ± 0.152 | 0.221 | 1178.315 ± 1.595 | 2.006 |
| qsort | 54.134 ± 0.258 | 0.249 | 399.165 ± 1.261 | 0.700 |
| sha1 | 20.638 ± 0.445 | 0.161 | 620.691 ± 5.463 | 6.782 |

编译/翻译只各测一次，只能验证记录链路，不能作统计结论：

| benchmark | C compile ms | Rust compile ms | Clight2Rust/Rosetta translation ms |
|---|---:|---:|---:|
| fib | 47.316 | 94.337 | 155.356 |
| nbody | 64.225 | 298.960 | 496.227 |
| qsort | 52.899 | 191.685 | 350.090 |
| sha1 | 69.940 | 272.872 | 1040.544 |

## 数据质量与异常解释边界

预运行的 CV/IQR 较小，但 n=5 不能证明长期稳定性。fib 单次约 1.6–1.8 ms，进程启动、
动态加载和 pipe 开销很可能占有显著比例，只适合作为端到端小程序延迟，不适合作为纯
计算性能证据。nbody 和 sha1 的 slowdown 很高，qsort 次之，值得在正式实验之后做
独立 profiler 实验；在没有 profiler、生成代码指令统计或热点数据前，不能把原因确定
归结为 Ptr 检查、动态借用、边界检查或优化失败，这些目前只能列作待验证假设。

## 为什么没有运行正式全量实验

冻结配置要求干净工作树，当前 P0-2A/P0-2B 文件尚未提交。直接执行默认 `--stage all`
虽然可以产生 5/30/30 的完整配置数据，但 manifest 仍会正确标记
`formal_results=false`；将其称为正式数据会违反预注册门禁。因此本轮停在代表性预运行，
没有浪费资源制造一套不能用于论文的“准正式”24 项结果。

最小后续步骤：审查并提交性能框架及本轮最小修复，确认 `git status --porcelain` 为空，
记录电源和热状态，然后只运行一次：

```sh
python3 experiments/performance.py --stage all
```

完成后再从该目录执行：

```sh
python3 experiments/analyze_performance.py .experiments/scp-performance-<run-id>
```

如正式结果显示少数程序 CI/IQR 明显异常，应保留原始正式数据，再为这些程序建立独立
确认实验；不能从多轮中选择最好的一轮。对 fib 等极短程序，最小补充是明确报告端到端
进程时间，或另建显式增大工作负载/进程内循环实验组，不能与当前输入的数据混合。

## 预运行文件校验值

| 文件 | SHA-256 |
|---|---|
| `manifest.json` | `d8fdf7c1cf0fe5da77e933fa783e82df1205c098ae8e54a41b7d1dc225d73def` |
| `preflight.json` | `91fff39722727469037c988df29d349cb19007efec444f8b9c9b1f14d9f0080f` |
| `raw_samples.csv` | `dbcca38e33855e60666970d101a0f261908b66742055a22ff46f50ec0be8f0b4` |
| `compile_times.csv` | `2aade96a3a444a962725772376ab2a863a271683efda706b7db6827a82542243` |
| `summary.csv` | `9a99509de85a290fa43fc4989e2a8afb4f95c4f28d1ec26c1c53d6975a9f37e8` |
| `summary.json` | `339b9e350d9fcc1df258151b0a59058c3b6c158e621816be275c04205ac1e9d2` |
| `paper_table.csv` | `5d1ca66a08e92f72d5e92c1797267814fa640fcbb4c524eba05c5b91ffcf159b` |
| `failures.json` | `4d1020bcc782b49f22949c7c39d647033143a27fb33facddd692c711f942fcb6` |
| `calibration.json` | `09a7087da8045d9f68c377a630bd7a698166be95a9d8a515fc2c0a9a9a7589d4` |

这些文件只支持框架和预运行结论，不是期刊正式数据。
