# P0-2K：Fused Checked Access 安全加固与六配置完整消融

## 结论与证据边界

本轮完成了 Fused Checked Pointer Access 的语义审计、保守收窄、全部回归、C + 六种 Rust 实现的 dry-run，以及 24 项完整规模探索性消融。六种编译配置均保持 **24 PASS / 1 个 vmach 已知失败**。完整实验的 5 次预热、30 次正式执行样本和 30 次编译/翻译样本均已完成且有效。

本次完整实验是 **full-scale exploratory ablation**，`manifest.json` 中 `formal_results=false`。开始时机器使用电池（43%，放电），结束时使用 AC；两端均无已记录 thermal/performance warning，但 WindowServer、BaiduNetdisk、WPS、WeChat/QQMusic 等后台负载未受控，工作树也包含本轮尚未提交的研究修改。因此这些结果适合验证效应方向和消融关系，不能替代受控、干净提交上的 SCP 正式实验。

## Fused 语义审计

旧路径的关键行为为：

```rust
p.clone().offset(delta).load(0)
p.clone().offset(delta).store(0, rhs)
```

新 Runtime 接口为 `load_at(delta)` 和 `store_at_with(delta, || rhs)`。它们复用原有 checked offset、allocation/byte-range、alignment、RefCell/borrow flag 和 owner 检查，不改变 `Ptr<T>` 表示，也不扩大 allocation 范围。

审计发现并修复了两个必须保守处理的问题：

1. 打印器中 `Oadd` 读取的真实旧路径是 `p.clone().load(delta as usize)`，不是 `offset(delta).load(0)`。若直接改为 `load_at(delta as isize)`，负值转换及 panic 行为可能不同。现在 `Oadd` 只消除 receiver clone，仍生成 `p.load(delta as usize)`；只有真实经过 signed offset 的 `Osub` 形态才使用 `load_at(-delta)`。
2. `store_at_with` 的 closure capture 可能改变非 `Copy` 聚合值的临时量和析构生命周期。Runtime 现要求 `T: Copy`，编译器只对 primitive scalar store 授权融合；聚合 store 完整回退。这样 closure 只延迟 RHS 的实际求值，不移动带析构语义的聚合对象。

对受支持 store，顺序为：稳定 base 与纯 delta 求值；checked offset 解析；执行 RHS closure；最后执行 bounds/alignment/dynamic-borrow 检查与写入。这与旧路径的“先形成派生 pointer，再求 RHS，再执行 store 检查”一致。测试验证 offset 溢出时 RHS 不执行，而最终 store 检查失败时 RHS 已执行。`T: Copy` 也排除了 final store 前后可观察 Drop 顺序差异。

Heap、Borrowed 和 Erased owner 都通过同一既有 `load_from`/`store_from` 检查路径。base 的 `&self` 在整个调用期间保持 owner/keepalive 存活；Erased owner 的 allocation identity、byte bounds 和共享 borrow state 不变。别名及 reentrant mutable borrow 仍由原有 RefCell/borrow flag 拒绝。没有删除 one-past、null、负 offset、溢出、对齐或 provenance 检查。

上述等价性是基于当前代码路径和测试的工程论证，尚未形式化。它依赖编译器授权条件：稳定局部 Ptr base、一次纯标量 delta、立即 load/store、无 cast、无 pointer/integer round trip、派生 Ptr 不逃逸、store 目标为 primitive `Copy` scalar。复杂 base、多层待保留 pointer、跨类型访问和未知来源完整回退。

## 测试与正确性

新增/扩展的 Runtime 测试覆盖 Heap/Borrowed/Erased、正负 offset、one-past/null、offset overflow、legacy/fused 非法访问一致拒绝、共享动态借用、RHS 修改别名、RHS panic、RHS 在 offset/store 检查两侧的顺序，以及 Erased keepalive。Runtime 共 24 项通过。

`tests/fused_ptr_access/` 覆盖 offset 0、正负 offset、派生链、heap/borrowed、alias、RHS 副作用、重复访问，以及 one-past、逃逸、复杂 base、aggregate store、cross-type cast 的回退。集成测试同时比较 C、默认 Rust 与 fused Rust 的 stdout，并检查默认路径不生成融合访问。

完整回归结果：Python 31 项、Rustlight export、string literals、static/union、StaticDirect 49 项、StaticSplit 12 项保守回退、struct-access 11 项、fused 集成测试全部通过。六配置结果均为：

| 配置 | PASS | 已知失败 |
|---|---:|---|
| Runtime-only | 24 | vmach: RUST_RUNTIME_FAIL |
| Static-first | 24 | vmach: RUST_RUNTIME_FAIL |
| Struct-access | 24 | vmach: RUST_RUNTIME_FAIL |
| Combined | 24 | vmach: RUST_RUNTIME_FAIL |
| Fused-only | 24 | vmach: RUST_RUNTIME_FAIL |
| Combined+Fused | 24 | vmach: RUST_RUNTIME_FAIL |

每组 CSV/JSON 都保存在 `.experiments/p02k-fused-hardening/`，状态逐项一致。

## 实验版本、配置与完整性

- Git HEAD：`4a48f0e2a96b428882805661baa5bbf789a25df2`（工作树含本轮未提交修改）
- 实验 `ccomp` SHA-256：`798333a3159a1070eaa5ee363352e0f17eac4c2089d446d3fa3cd9da15730a0d`
- 六配置 SHA-256：`3b0185623b05f3b2efb365e43ee4cc6d23c83e6d937aabacaadca2112f107e27`
- Apple Clang 21.0.0，C `-O3`；rustc 1.94.0，全部 Rust variant 使用 `-O`
- seed `20261024`；batch target 200 ms；同一 block 中 C + 六 Rust 随机交错
- 24 个 benchmark；vmach 明确排除，不填虚构 slowdown
- 原始执行样本 5,880 条：`24 × (5 + 30) × 7`
- 正式执行样本 5,040 条：`24 × 30 × 7`，全部有效
- 720 个正式 block 全部包含七种 implementation
- 编译/翻译样本 9,360 条：`24 × 30 × 13 phases`，全部有效
- paired bootstrap：每个 benchmark 内对完整七实现 block 重采样 10,000 次

## 聚合结果

主指标为每个 benchmark 的 `median(Rust) / median(C)`，再对 24 个 slowdown 取几何平均。

| Rust 配置 | 几何平均 slowdown | paired bootstrap 95% CI |
|---|---:|---:|
| Runtime-only | 12.819081× | [12.733503, 12.846485] |
| Static-first | 12.408675× | [12.349773, 12.471503] |
| Struct-access | 12.662266× | [12.552361, 12.701201] |
| Combined | 12.266575× | [12.173876, 12.286004] |
| Fused-only | 8.768618× | [8.704400, 8.791762] |
| Combined+Fused | 8.275455× | [8.223800, 8.304397] |

Combined+Fused / Runtime-only 的几何平均时间比为 `0.645558`，即整体减少 **35.444247%**，95% paired bootstrap 区间为 **[35.135517%, 35.718341%]**。Combined+Fused 相对 Combined 额外减少约 **32.535%**。区间只量化本轮配对样本的采样不确定性，不包含未受控后台负载、供电变化、跨日漂移或语义证明不确定性。

历史四配置探索实验的 Runtime-only/Combined 为 12.713162×/12.189255×；本轮为 12.819081×/12.266575×。两次运行环境和日期不同，不能把差值解释为代码回归；本轮随机交错的同轮配对比较更适合本次消融。

## 24 项执行结果

表中时间是 batch 归一化后的 C 单次运行中位数；六个数依次为相对 C 的 slowdown。最后一列是 Combined+Fused 相对 Runtime-only 的时间变化，负值表示更快。

| Benchmark | C ms | Runtime | Static | Struct | Combined | Fused | Combined+Fused | CF Δ Runtime |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| aes | 36.986417 | 21.637 | 21.623 | 21.631 | 21.536 | 14.070 | 14.054 | -35.05% |
| almabench | 1.806283 | 94.022 | 87.780 | 93.780 | 87.914 | 81.129 | 77.080 | -18.02% |
| binarytrees | 26.784554 | 9.940 | 9.947 | 9.366 | 9.367 | 9.960 | 9.348 | -5.96% |
| bisect | 39.312438 | 3.094 | 3.088 | 3.145 | 3.089 | 1.294 | 1.305 | -57.82% |
| chomp | 50.407192 | 38.918 | 35.992 | 40.615 | 38.513 | 26.107 | 24.555 | -36.91% |
| example | 1.923178 | 1.111 | 1.117 | 1.122 | 1.130 | 1.120 | 1.142 | +2.79% |
| fannkuch | 132.198937 | 20.122 | 20.312 | 20.138 | 20.285 | 6.102 | 6.125 | -69.56% |
| fft | 76.290653 | 5.860 | 5.886 | 5.847 | 5.851 | 1.582 | 1.587 | -72.91% |
| fftsp | 12.712812 | 51.899 | 51.984 | 52.020 | 51.945 | 14.059 | 14.010 | -73.01% |
| fftw | 16.146274 | 84.288 | 84.364 | 84.301 | 84.463 | 58.171 | 58.141 | -31.02% |
| fib | 1.606754 | 1.105 | 1.104 | 1.107 | 1.105 | 1.108 | 1.104 | -0.04% |
| integr | 7.929664 | 1.018 | 1.015 | 1.014 | 1.015 | 1.016 | 1.017 | -0.11% |
| knucleotide | 47.204988 | 22.795 | 22.822 | 21.846 | 21.852 | 20.773 | 19.953 | -12.46% |
| lists | 32.284042 | 35.950 | 35.914 | 36.133 | 36.238 | 35.976 | 36.049 | +0.27% |
| mandelbrot | 33.838965 | 1.234 | 1.235 | 1.235 | 1.236 | 1.235 | 1.235 | +0.05% |
| nbody | 34.375267 | 35.536 | 35.570 | 28.404 | 28.411 | 35.523 | 28.418 | -20.03% |
| nsieve | 35.290342 | 12.800 | 12.798 | 12.806 | 12.824 | 12.806 | 12.799 | -0.01% |
| nsievebits | 69.400146 | 9.611 | 9.594 | 9.591 | 9.594 | 9.604 | 9.591 | -0.20% |
| perlin | 8.265887 | 1.067 | 1.068 | 1.067 | 1.069 | 1.067 | 1.069 | +0.13% |
| qsort | 54.754604 | 7.350 | 7.364 | 7.357 | 7.367 | 4.242 | 4.231 | -42.44% |
| sha1 | 21.772542 | 29.509 | 29.748 | 29.103 | 29.037 | 22.504 | 22.261 | -24.56% |
| sha3 | 8.996172 | 279.118 | 166.035 | 273.783 | 164.569 | 196.917 | 92.122 | -67.00% |
| siphash24 | 35.024729 | 34.714 | 30.194 | 34.699 | 30.185 | 18.598 | 15.079 | -56.56% |
| spectral | 30.523879 | 24.915 | 24.881 | 24.766 | 24.904 | 7.431 | 7.453 | -70.09% |

最大改善出现在 fftsp、fft、spectral、fannkuch、sha3、bisect 和 siphash24。轻微回退为 example（+2.79%）、lists（+0.27%）、perlin（+0.13%）和 mandelbrot（+0.05%）；未删除这些样本。短程序 example/fib/integr/perlin 的结果包含显著进程启动成分，不应解释为纯算法性能。

## 编译、翻译和静态覆盖

跨 24 项的每个 phase 均有 720 个有效样本。原始耗时中位数：C 编译 0.060216 s；六种翻译分别为 Runtime 0.374448、Static 0.358331、Struct 0.367965、Combined 0.355206、Fused 0.369636、Combined+Fused 0.358130 s；对应 Rust 编译为 0.255224、0.239001、0.258157、0.239505、0.201826、0.202795 s。跨不同程序取中位数只作描述，且 `ccomp` 经 Rosetta 运行，不能据此宣称编译器效率具有跨架构可比性。

Fused-only 对 25 项源码的诊断合计授权 348 个 load、175 个 primitive store；回退统计为 complex base 410、delta 79、cast 2。生成 Rust 的 `.clone()` 静态出现次数从 Runtime-only 的 1,539 降为 Fused-only 的 1,016；`.offset()` 从 766 降为 591。Combined+Fused 为 1,008/549。静态调用点不是动态热点频次，但与多个高频程序的同轮性能改善方向一致。

生成文件中的 `unsafe {` 总数在所有配置中均为 895；本轮没有新增 unsafe。源代码总大小从 Runtime-only 的 1,120,023 bytes 降至 Fused-only 的 1,097,930 bytes。struct-access 的 `with_mut` 静态命中为 23，Combined+Fused 保留这些命中。

## 结论、限制与后续路线

本轮提供了强的经验性证据：在保留现有 Runtime 检查和严格行为比较的条件下，消除临时派生 Ptr/owner clone 能显著改善多个 benchmark，并与 Static-first、struct-access 互补。它不证明 Runtime 内存模型整体形式化安全，也不能把每个改善百分比归因于某个微观操作；需要 profiler/IR 证据才能进一步拆分 clone、Rc、bounds 和动态借用的贡献。

下一步优先建议在受控环境、干净 commit 上重复同一六配置实验。`with_ref` 字段读取只有在 profiling 显示结构体/字段读取仍是跨程序热点，并能保持 clone/drop 与 borrow 顺序时才值得做。当前 Fused 已覆盖多个真实热点，而 StaticSplit 的真实 benchmark 命中仍为零，因此不建议现在优先投入完整 Split Tree。

归档目录：`.experiments/scp-six-variant-full-exploratory/`。关键文件包括 `manifest.json`、`raw_samples.csv`、`compile_times.csv`、`calibration.json`、`summary.csv`、`summary.json`、`paper_table.csv`、`compile_summary.csv`、`failures.json`、`preflight.json`、`aggregate_bootstrap.json` 和 `logs/`。历史实验数据未被覆盖。
