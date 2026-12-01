# P0-2I：全量性能归因与优化路线决策

## 1. 结论摘要

当前最有证据的剩余瓶颈不是单一算法，而是生成代码在热循环中反复经过 `Ptr<T>` 的动态路径：owner 分派、offset/bounds checked arithmetic、`Rc` owner clone/drop、`RefCell` 动态借用，以及聚合类型 `load` 的完整 `Clone`。`sample` 在 nbody、fftw、sha3、sha1 中实际观察到了 `Ptr::load/store` 和 `checked_erased_index`；sha1 还观察到 allocator/free 与 `Ptr` drop。单次 1 秒采样只能确认“路径确实热”，不能给出稳定占比。

下一项最值得实现的是 **Ptr 派生访问融合（fused checked access）**：把常见的 `p.clone().offset(delta).load/store(0)` 变成不构造临时 `Ptr`、但复用同一 bounds/borrow/type 检查的 `load_at/store_at` 一类作用域 API。它比完整 Split Tree 风险更低、覆盖更广、能直接针对已经由动态采样确认的路径，并保留 Runtime fallback 的语义。本轮只提出方案，没有修改 Runtime 或打印器。

第二优先级是 primitive struct field 的 `with_ref` 读取，避免为了读取一个 `Copy` 标量字段而 clone 整个结构体；nbody 在 struct-access 后仍以 `Ptr::load` 为主要采样热点。第三优先级才是 allocation-level native mutable slice planning；它可能带来更大上限，但需要跨函数表示一致性和独占/逃逸证明。

不建议现在实现完整 Split Tree。现有 25 项审计中，常量二分 MVP 的安全命中为 0；有价值的 nbody/fftw/qsort 都还缺符号范围、pointer-temp reaching definitions、borrow last-use 或跨函数 mutable representation。完整 Split Tree 的工程与语义风险目前明显高于可验证的 Runtime 热路径融合。

## 2. 数据核验与环境限制

从 `raw_samples.csv` 独立重建得到：

- 24 个 benchmark、5 个实现、5 次预热、30 次正式 block；4200 条执行样本全部有效；
- 3600 条正式执行样本，每个 benchmark/implementation 恰有 30 条；
- 840 个 block 均包含 C 和四个 Rust variant；
- 6480 条编译/翻译样本全部有效；
- Runtime-only、Static-first、Struct-access、Combined 几何平均分别为 12.713162×、12.368632×、12.549934×、12.189255×；
- Combined 相对 Runtime-only 减少 4.120981%，paired block bootstrap 95% CI 为 [4.072109%, 4.165252%]；
- `formal_results=false`：开始/结束均为 AC power 且无 thermal warning，但后台负载未受控。

batch size 为 2–79，没有接近 10000 上限。almabench、fftw、sha3 因共同 batch 的 10 秒最慢侧预测上限，C 侧预测 batch 仅约 165、118、35 ms，低于 200 ms target；这些项目的 slowdown 分母更容易含进程启动影响。Runtime-only 样本 CV 最高为 binarytrees 1.91%、sha3 1.16%、fftsp 1.01%；所有 benchmark 前后 15 次中位数漂移绝对值不超过约 0.55%。按 block order 分组的中位数 spread 最高为 sha1 1.35%、sha3 1.02%。没有明显持续漂移，但这些指标不能消除未受控后台负载的系统误差。

## 3. 24 项瓶颈画像

静态计数来自 Combined 生成的 benchmark 主 `.rs`，排除 `ptr.rs/callback.rs/stdio.rs`。它们是语法调用点，不是动态频次；`.clone()` 也只是方法拼写的保守上界。NA 为 NativeArrayAccess，NRS 为 NativeReadOnlySlice access。

| Benchmark | C ms | Runtime ms / × | Combined ms / × | ΔRuntime | load/store/offset/clone | with_mut | NA/NRS | 热循环或高频函数；结构性判断 | 动态证据 |
|---|---:|---:|---:|---:|---:|---:|---:|---|---|
| aes | 36.773 | 776.732 / 21.122× | 780.072 / 21.213× | +0.43% | 303/86/168/242 | 0 | 0/0 | AES round/key schedule；大量 table/array Ptr 访问 | 无 profiler，静态候选强 |
| almabench | 1.708 | 170.685 / 99.950× | 159.627 / 93.475× | -6.48% | 85/15/15/22 | 0 | 0/6 | `planetpv`/`bench`；`jd` 已只读 slice，其他 pv 数据仍动态 | 仅消融与静态证据；C 很短 |
| binarytrees | 26.643 | 264.575 / 9.930× | 248.898 / 9.342× | -5.93% | 11/2/0/19 | 1 | 0/0 | recursive heap tree、完整 node 读取 | struct-access 效应支持，但未 profile |
| bisect | 38.058 | 115.425 / 3.033× | 115.466 / 3.034× | +0.04% | 27/20/16/59 | 0 | 0/0 | 动态向量与循环索引 | 无动态归因证据 |
| chomp | 41.786 | 1517.512 / 36.316× | 1511.923 / 36.183× | -0.37% | 69/29/7/92 | 0 | 0/0 | 链表/全局状态与递归搜索 | 无动态归因证据 |
| example | 1.628 | 1.822 / 1.120× | 1.821 / 1.119× | -0.06% | 2/13/13/5 | 0 | 0/0 | 极小 pointer 示例 | 主要受启动计时影响 |
| fannkuch | 110.231 | 2278.329 / 20.669× | 2287.286 / 20.750× | +0.39% | 12/9/9/21 | 0 | 0/0 | `perm/perm1/count` 动态索引与交换 | 无 profiler |
| fft | 59.275 | 344.889 / 5.818× | 345.109 / 5.822× | +0.06% | 29/26/26/60 | 0 | 0/0 | `dfft`，负 base/1-based 索引 | 静态审计；未 profile |
| fftsp | 10.533 | 542.521 / 51.504× | 541.485 / 51.406× | -0.19% | 29/26/26/59 | 0 | 0/0 | `dfft`，同上；绝对 C 时间短 | 未 profile，Runtime CV 1.01% |
| fftw | 16.173 | 1355.624 / 83.822× | 1357.533 / 83.940× | +0.14% | 23/9/11/32 | 0 | 0/0 | `e01_8` 中 I/O/is/os stride 与大量 Ptr 索引 | **sample 确认 load/store/checked_erased_index** |
| fib | 1.644 | 1.806 / 1.099× | 1.802 / 1.096× | -0.21% | 0/0/0/0 | 0 | 0/0 | 标量递归 | 主要受启动成本影响 |
| integr | 7.963 | 8.114 / 1.019× | 8.118 / 1.020× | +0.05% | 1/0/0/1 | 0 | 0/0 | 标量积分 | 启动/输出相对显著，无 Runtime 瓶颈 |
| knucleotide | 46.850 | 1074.235 / 22.929× | 1026.050 / 21.901× | -4.49% | 64/21/21/119 | 8 | 0/0 | hash table、字符串、heap graph | struct-access 消融支持；未 profile |
| lists | 31.732 | 1131.688 / 35.664× | 1145.042 / 36.085× | +1.18% | 10/3/0/21 | 2 | 0/0 | heap linked lists | 优化未受益；无动态归因证据 |
| mandelbrot | 33.440 | 41.415 / 1.238× | 41.310 / 1.235× | -0.25% | 1/0/0/1 | 0 | 0/0 | 输出 125013 bytes | stdout/FFI I/O 占比很可能高；无 profiler 比例 |
| nbody | 34.179 | 1176.357 / 34.418× | 938.128 / 27.448× | -20.25% | 57/7/29/18 | 9 | 0/0 | `advance/energy`，重复完整 `planet` field loads | **sample 确认 load/check/store；优化后 store 被 with_mut 取代** |
| nsieve | 35.193 | 451.213 / 12.821× | 450.782 / 12.809× | -0.10% | 3/1/1/5 | 0 | 0/0 | runtime-sized heap bitmap | 无 profiler；静态点少但循环动态频次可能高 |
| nsievebits | 69.170 | 637.593 / 9.218× | 637.328 / 9.214× | -0.04% | 3/1/1/5 | 0 | 0/0 | bit-packed heap array | 同上 |
| perlin | 8.285 | 8.839 / 1.067× | 8.829 / 1.066× | -0.12% | 15/2/2/0 | 0 | 0/0 | global tables，程序很短 | 启动成本明显 |
| qsort | 54.726 | 399.282 / 7.296× | 399.636 / 7.303× | +0.09% | 12/6/6/22 | 0 | 0/0 | libc callback、cast、heap array | FFI/callback 是结构因素，未证明主占比 |
| sha1 | 21.227 | 622.825 / 29.341× | 631.179 / 29.734× | +1.34% | 48/22/31/30 | 3 | 0/0 | `SHA1_copy_and_swap/transform`，u8/u32 erased cast | **sample 确认 allocator/free、Ptr drop、load/store/check** |
| sha3 | 8.482 | 2289.020 / 269.873× | 1392.687 / 164.196× | -39.16% | 128/68/78/162 | 0 | 83/0 | `keccakf`；`bc[5]` 已 native，`st[25]`/byte view 仍 Ptr | **sample 确认 keccakf 与 Ptr load/store/check 热；占比不精确** |
| siphash24 | 34.859 | 1210.185 / 34.716× | 1050.470 / 30.135× | -13.20% | 38/12/19/48 | 0 | 0/2 | `crypto_auth` key 已只读 slice；in/out 仍动态 | 消融支持只读优化；未 profile |
| spectral | 30.448 | 730.536 / 23.993× | 734.205 / 24.113× | +0.50% | 9/5/5/22 | 0 | 0/0 | runtime-sized heap arrays 跨函数 | 无 profiler |

## 4. Runtime 热路径分析

`Ptr<T>` 的成本来自组合，而不是单一检查：

1. Heap owner 为 `Rc<RefCell<Box<[T]>>>`，另有共享 `Rc<RefCell<()>>` borrow flag；Borrowed/Erased 也保留共享 borrow flag。
2. `offset` 会 checked-add offset，并 clone 整个 owner；Heap 路径至少增加/减少两个 `Rc`，Erased 还可能 clone keepalive。
3. `load/store/with_ref/with_mut` 先按 owner variant 分派，再执行 signed offset、overflow、bounds；Erased 还做元素大小与 byte range 计算。
4. Heap `load` 获取两个共享 borrow 后对元素 `clone()`；对 nbody 的 `planet` 等聚合类型，这会复制完整对象，即使生成表达式只读取一个字段。
5. Borrowed/Erased 路径最终使用 unsafe raw pointer，但在外层仍执行动态借用与边界检查；LLVM 不能普遍消除跨 enum、Rc/RefCell 和动态 allocation identity 的检查。
6. `rustc -O` 在当前工具链等价于 `-C opt-level=3`，C 使用 Clang `-O3`；两者都是高优化级别，但不是相同 pass pipeline，也不能消除由不同内存表示引入的语义工作。当前没有证据说明 slowdown 主要来自“Rust 优化级别较低”。

只读 sampling 文件位于 `.experiments/scp-four-variant-full-exploratory/profiles/`。`xctrace` 在当前 Command Line Tools 中不可用。每个构建只采样 1 秒；top-of-stack 计数受采样窗口和执行阶段影响，尤其不能用 Runtime-only 与 Combined 的原始计数直接计算百分比。

## 5. Static-first 扩展机会

证据层级必须分开：当前真实 native 命中只有 sha3 `bc[5]`、almabench 的 `jd` 参数链、siphash24 的 key 参数链；它们均有消融收益。其余为候选而非覆盖。

- 简单且可能证明：sha3 的同类型 `st[25]` 整 allocation mutable representation、aes 的固定 round/key arrays。要求所有调用点一致、无 Runtime alias、无跨类型 view 同时存活。
- 需要局部 provenance/符号范围：fft/fftsp 的负 base 与 1-based 索引、fftw 的 stride/is/os、fannkuch 的动态 permutation 索引。
- 需要跨函数 mutable slice：sha3 state、aes buffers、almabench pv、siphash out/in、spectral arrays。
- 需要多区域 borrow/CFG：nbody 的 `i/j` 两元素、qsort 的递归 partition；这才是 Split Tree 类方案的核心区域。
- 被 cast/heap graph/FFI 严重阻断：sha1、qsort、binarytrees、chomp、knucleotide、lists、nsieve 系列。

allocation-level representation planning 是值得保留的中间路线：先为一个 allocation 在整个函数/调用边界选择 RuntimePtr、NativeReadOnlySlice 或 NativeMutableSlice，再统一生成代码；不需要先解决同一 allocation 的多个同时活跃 mutable region。它比直接实现完整 Split Tree 覆盖更窄，但 fallback 原子性和安全条件更容易审计。

## 6. 与 Scylla 路线的比较

Scylla 面向结构化、applicative 的 C 子集，以 slice 表示为主，通过 split tree 把 pointer arithmetic 映射为 `split_at_mut`，并配套 mutability analysis。它的案例依赖较规则、已有验证背景的 C，且对少量 alias violation 使用 surgical rewrites；这不是“任意 C 自动 95% 翻译”的证据。

本项目相反：Runtime-first 保留更广泛 pointer/cast/heap 行为，再对可证明区域授予 native representation。优势是 fail-closed fallback 和当前 25 项兼容性；代价是绝大多数热访问仍支付动态表示成本。真正的混合增量应是 allocation-level planning + Runtime fallback，而不是把旧 `SplitTreeOcaml.ml` 直接接入。

## 7. 下一阶段候选（按收益证据/风险排序）

### 1. Ptr 派生访问融合（推荐）

- 瓶颈：临时 `Ptr` 的 owner clone/drop，加上随后重复 offset/index 检查。
- 证据：fftw/nbody/sha3/sha1 sampling；24 项生成代码广泛存在 `(p.clone()).offset(k).load/store(0)` 或等价临时链；sha1/sha3 采到 allocator/drop。
- 适用：aes、fft/fftsp、fftw、nbody、sha1、sha3、siphash24、spectral、bisect 等。
- 修改：`runtime/ptr.rs` 增加 checked signed-relative `load_at/store_at/with_ref_at/with_mut_at`；Rustlight/打印器或一个小 rewrite decision 识别无独立 pointer observable use 的派生后立即解引用。
- 安全条件：base 只求值一次；delta 按元素单位 checked；保持负 offset、overflow、allocation bounds、alignment、borrow flag 和 owner identity；只融合没有 pointer compare/store/escape 的临时值。
- Runtime 语义：新增等价 fast path，不删除旧 API；默认 fallback 为现有 `clone+offset+access`。
- Coq：最小原型不需要修改核心翻译，可在显式打印 decision/后端 rewrite 中实现；若形成论文语义主张，需要证明融合等价。
- 工作量：中等；预计 1 个 Runtime API、1 个结构化识别 pass、独立 owner/cast/negative-offset 测试。
- 验证：先用 microbenchmark 和 fftw/nbody/sha3/sha1 做 A/B profiling，再做四模式 24 项回归。

### 2. Primitive struct field `with_ref` 读取

- 瓶颈：`(p.load(0)).field` clone 整个 struct。
- 证据：nbody Combined 仍有 49 个该形状、sampling 中 `Ptr::load` 最大；binarytrees、chomp、knucleotide、lists、sha1 也有静态命中形状。
- 修改：复用现有 `Ptr::with_ref`，生成 `p.with_ref(0, |obj| obj.field)`，仅返回 `Copy` primitive。
- 安全条件：稳定 Ptr base、primitive Copy field、无 union/volatile、closure 内不调用未知代码、不延长引用；base/RHS 求值顺序保持。
- Runtime 语义：不改 owner 或检查；避免聚合 clone。无需核心 Coq 修改，最好建立显式 struct-access decision。
- 工作量：小到中等；fallback 保留现有 load。
- 验证：nbody、binarytrees、knucleotide 及 alias/side-effect/owner 变体测试。

### 3. Allocation-level NativeMutableSlice planning

- 瓶颈：整个固定 allocation 虽无复杂重叠 alias，仍统一使用 Ptr。
- 候选：sha3 state、aes 固定数组，以及经调用点一致性证明后的 almabench/siphash/spectral 局部链。
- 修改：`StaticAccessAnalysis`/Access Decision、Rustlight representation metadata、打印器；为所有调用点统一改变参数与 allocation 表示。
- 安全条件：同类型、完整真实长度、无 escape/cast/Runtime alias、所有调用点兼容、单一 mutable borrow 生命周期明确。
- Runtime 语义：不改变 Runtime，但 allocation 整体绕过 Runtime；失败时必须原子回退。
- Coq：原型可不动核心 Coq；更强正确性主张需要 representation preservation 论证。
- 工作量与风险：高于前两项、低于完整 Split Tree。
- 验证：先只支持一个直接调用层和固定数组，不做 region split。

## 8. 几何平均与是否冻结

12.19× 并非只由一个程序决定，因为几何平均对每项 log slowdown 等权。Combined 的 log-slowdown 总量中，sha3 贡献约 8.50%、almabench 7.56%、fftw 7.38%、fftsp 6.56%；前四项合计约 30%，前九项（再加 chomp、lists、siphash24、sha1、nbody）约 59%。少数极慢项显著拉高指标，但中间一大组 20–36× 项同样重要。

相对 C 很慢但 C 绝对时间短的典型项是 almabench（C 1.71 ms，93.5×）、sha3（C 8.48 ms，164×）、fftsp（C 10.53 ms，51.4×）、fftw（C 16.17 ms，83.9×）。其中 almabench/sha3 的 C batch 又低于 200 ms target；应同时报告绝对时间和进程启动计时范围。fib/example/integr/perlin 更明显受启动影响，但 slowdown 接近 1，几乎不影响高 slowdown 结论。mandelbrot 输出 125 KB，主要比较端到端 I/O，而不是纯计算。

可以冻结当前结果进入 SCP 写作，前提是准确称为“完整规模探索性消融”，而非受控环境正式实验。论文可以主张：两类保守优化在保持 24/25 正确性结果下呈互补效应，本轮 Combined 几何平均比 Runtime-only 低约 4.12%，且 sha3/nbody/siphash24 的效应与静态命中和动态热点方向一致。不能主张：Runtime 某个操作占精确百分比、结果可推广到任意输入/机器、Split Tree 必然带来收益、或当前翻译已证明语义保持/完全内存安全。

## 9. 最小下一步

实现一个默认关闭的 `-ffused-ptr-access` 原型：仅匹配“同一表达式中由稳定 Ptr base 派生常量/已求值 signed delta，随后立即 load/store index 0”的 Rustlight 结构；生成新增 Runtime checked API；其他形状全部 fallback。测试覆盖 Heap/Borrowed/Erased、正负 offset、越界、overflow、cast、alias、base 副作用与 panic 顺序。完成严格回归后，只对 fftw、sha3、nbody、sha1 做 5 warmup/10 paired exploratory 测量和 1 秒 sampling。只有确认 clone/drop 与执行时间同时下降，才扩大到动态 index 或默认 pipeline。

## 10. 归档

- 静态画像：`.experiments/scp-four-variant-full-exploratory/bottleneck_static_counts.csv`
- sampling：`.experiments/scp-four-variant-full-exploratory/profiles/`
- 复现脚本：`experiments/analyze_bottlenecks.py`
- 原始性能数据保持未修改。
