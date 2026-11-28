# P0-2E.8：StaticSplit 最小原型与覆盖率审计

## 结论

本轮没有把 `split_at_mut` 接入生成器。结论不是“算法不可行”，而是当前 IR 证据
不足以安全完成最小样例的原子改写。为了避免产生半 native、半 Runtime 的 mutable
alias，本轮停在可执行回退测试和 25 项覆盖审计。

因此需要明确报告：

- StaticSplit 真实代码生成：未实现；
- 实际生成 `split_at_mut`：0；
- 通过 borrow checker 的生成案例：0；
- 真实 benchmark 命中：0；
- 可测性能收益：0；
- Runtime fallback：完整保留。

## 现有分析事实

| 信息 | 状态 | 说明 |
|---|---|---|
| allocation identity | 已有 | `(function, local allocation)` |
| known base | 常量子集已有 | local fixed array、readonly parameter |
| constant offset | 已有 | checked element offset canonicalization |
| allocation length | 已有 | 固定局部数组 |
| RequiredRange | 只读常量访问已有 | `[L,U)` |
| pointer mutability | 类型级部分已有 | 尚无逐 pointer region 的可写借用状态 |
| read/write effect | 粗粒度已有 | parameter/call effect；未形成逐访问 region 集合 |
| alias/escape | 保守筛选已有 | 足以拒绝，尚不足以证明 mutable regions 独占 |
| borrow live range | 缺失 | 没有 last-use、region scope 或 CFG lifetime |
| pointer-temp provenance | 缺失 | 跨语句 p/q definition-use 未进入 Access Decision |
| CFG join/fixed point | 缺失 | 本轮明确不实现 |

Access Decision 不能被解释为 mutable alias 安全证明。它目前适合 local array direct
access 与跨函数 immutable slice，不包含同时活跃 mutable borrow 的生命周期事实。

## 最小样例的实际 Clight/Rustlight 证据

输入：

```c
int a[10] = {0};
int *p = a;
int *q = a + 5;
p[0] = 1;
q[0] = 2;
```

SimplExpr 后仍为顺序语句：

```c
p = a;
q = a + 5;
*(p + 0) = 1;
*(q + 0) = 2;
```

Rustlight 打印前 p/q 已具有 Runtime `Ptr<i32>` 表示，当前生成：

```rust
let mut p: Ptr<i32> = Ptr::null();
let mut q: Ptr<i32> = Ptr::null();
p = Ptr::from_ref(&mut a[..]);
q = Ptr::from_ref(&mut a[..]).offset(5);
p.clone().offset(0).store(0, 1);
q.clone().offset(0).store(0, 2);
```

要改为 `split_at_mut`，不能只替换两次 store。必须作为一个原子 rewrite：

1. 撤销 p/q 的 Runtime Ptr 表示和两次 `Ptr::from_ref`；
2. 在两者都定义之后生成一次 split；
3. 重写 p/q 的所有读写为相对子区域索引；
4. 把 split 前数组初始化、split 后 base 再访问和 last-use 纳入 borrow scope；
5. 证明子 slice 活跃时没有 base、祖先 slice 或第三 alias；
6. 任一访问缺少 decision 时撤销整个 allocation 的 native 表示。

当前没有稳定的跨 Clight/Rustlight pointer-temp occurrence identity，也没有 borrow
last-use/作用域证据。在打印器中猜测 split 插入点可能生成 Rust 编译错误，更严重时
可能遗漏 Runtime/native 混用。因此未强行输出。

## 旧 SplitTreeOcaml.ml 为什么不能启用

旧实现未接入 Makefile/翻译链，且包含：

- `Obj.magic` 将不相容 map 塞入 TranslationEnv；
- element type 硬编码为 mutable `i32`；
- `usize` 硬编码成 `u64`；
- 未知 derived offset 假定为 0；
- `Z.to_int` 后无完整溢出策略；
- 失败使用 `failwith`，没有 Runtime fallback；
- pending assignment flush 不完整；
- 没有 alias、不重叠、base-use、CFG join 或 borrow scope 证明。

本轮没有直接接入或修改该文件。

## 与参考论文 Section 2.3 的差距

论文方法为每个 base 维护 flow-sensitive split tree；新派生 pointer 在当前叶节点执行
`split_at_mut`，后续访问映射到叶节点相对 offset，并用 symbolic solver 比较 offset。
其关键前提不是“发现两个 pointer”，而是当前树状态、offset 顺序、区域不重叠和
base/ancestor 不再使用。

本项目已经具备 allocation、常量 offset 和只读 RequiredRange，但缺少 flow-sensitive
tree state、mutable region access set、borrow live range 与 CFG join，不能直接复用
论文的 split 步骤。尤其不能采用未经证明的 offset 单调递增启发式。

## 独立测试语料

新增 `tests/static_split/` 12 个程序：

1. 固定数组两个常量区域；
2. 两区域交错写；
3. 两区域读写；
4. split point 0；
5. split point 等于长度；
6. 左区域越过 split，发生重叠；
7. 可能越界；
8. 地址逃逸到全局；
9. pointer 传给函数；
10. 第三个 Runtime alias；
11. 分支产生不同 split 来源；
12. 不同函数使用相同局部 ident。

`tests/test_static_split.sh` 在默认和 `-fstatic-direct` 两种模式编译运行每个程序，
严格比较 stdout，并确认当前没有生成 `split_at_mut`。12/12 均安全回退并通过。
这验证的是 fail-closed 与测试语料，不是 StaticSplit 实现成功。

## 25 benchmark 覆盖审计

分类定义：A 为当前常量二分 MVP 可直接证明；B 需要符号范围/CFG；C 需要跨函数
mutable slice 或表示特化；D 有复杂 alias/heap/FFI/cast/provenance 障碍；E 无明显
split 场景。

| Benchmark | 类别 | 实际代码依据 |
|---|---|---|
| aes | C | `rk`、`pt/ct` 跨函数传递，宏访问多个动态区域 |
| almabench | C | `pv[2][3]` 跨 `planetpv` 可写，当前仅 epoch 只读 native |
| binarytrees | D | 递归 heap tree 与 malloc pointer graph |
| bisect | C | 动态分配向量、多 pointer 参数、循环符号下标 |
| chomp | D | 链表/全局状态、pointer 保存和多层函数调用 |
| example | B | `p1=arr`, `p2=arr+5` 是候选，但 `p3=p1+dynamic_offset` 使 allocation 整体失效 |
| fannkuch | B | `perm/perm1/count` 的区域由循环变量决定并交换 |
| fft | B | `px=x-1`、`py=y-1`，负 base 与多层符号循环范围 |
| fftsp | B | 与 fft 相同的负 base/符号下标模式 |
| fftw | B | `I/O` 每轮按 `ivs/ovs` 移动，索引由 `is/os` 数组给出 |
| fib | E | 标量递归，无数组分区 |
| integr | E | 标量数值循环，无 pointer region |
| knucleotide | D | hash-table heap graph、realloc、字符串/IO |
| lists | D | heap linked list，多 allocation pointer graph |
| mandelbrot | E | 标量计算和输出，无可写数组 split |
| nbody | B | `b=&bodies[i]`, `b2=&bodies[j]`, `j=i+1`；需要路径条件证明 i/j region 不重叠 |
| nsieve | D | heap allocation，长度由运行时 m 决定 |
| nsievebits | D | heap/bit-packed representation 与符号访问 |
| perlin | D | mutable global tables，跨初始化/查询 phase |
| qsort | C | heap数组、递归区间、libc qsort callback/cast |
| sha1 | C | `data[80]` 有潜力，但 buffer/data 跨函数且有 u8/u32 cast |
| sha3 | C | `st[25]` 跨函数可写；`bc[5]` 已由 StaticDirect 解决，无需 split |
| siphash24 | C | `out/in` 跨函数可写；key 已由 readonly slice 解决 |
| spectral | C | heap数组跨多个函数，N 为运行时值 |
| vmach | D | pointer-integer round-trip、stack pointer provenance 已知失败 |

统计：

| 类别 | 数量 |
|---|---:|
| A：当前 MVP 可安全证明 | 0 |
| B：需要符号范围或 CFG | 6 |
| C：需要跨函数 mutable slice/特化 | 8 |
| D：复杂障碍 | 8 |
| E：无适用场景 | 3 |

分层结果：发现模式候选 14（B+C）；满足当前完整安全证据 0；实际生成
`split_at_mut` 0；Rust 编译运行的 StaticSplit 结果 0。不能把候选数量描述成覆盖率。

## 重点程序

- nbody：最有研究价值，但 split point 是 `i+1`，且每轮变化；需要路径敏感符号范围、
  loop-carried tree state 和 struct slice 表示。
- fft/fftsp：负 base (`x-1`) 与 1-based 索引要求保留 allocation 前界，远超常量二分。
- fftw：I/O pointer 按 stride 演化，`is/os` 是数据驱动 offset，需要 symbolic solver。
- sha1：局部 `data[80]` 的循环访问可能由 StaticDirect/范围分析优化；跨类型 buffer
  转换不是 Split Tree 可直接解决的问题。
- sha3：当前热点中的 `bc[5]` 已直接数组化；对 `st` 做 split 需要跨函数 mutable
  representation，常量二分 MVP 不命中。
- qsort：递归区间理论上适合 slice partition，但当前需要函数特化、递归 lifetime 和
  callback/cast 隔离。

## 回归状态

本轮没有修改编译器或 Runtime，只增加测试和文档。新 StaticSplit 语料 12/12 在
Runtime-only 和 StaticDirect 下均严格通过并确认无 `split_at_mut`。此前同一编译器
二进制的完整回归为两种模式均 24 PASS、1 个 vmach RUST_RUNTIME_FAIL；本轮没有
第三种编译模式，因为提供一个空开关会虚构 StaticSplit 已接入。

## 是否值得继续投入

不建议立即实现完整 Split Tree：当前 25 项中没有一个满足常量二分 MVP 的全部
条件，最有价值的 nbody/fftw/qsort 都要求本轮明确排除的符号范围、CFG 或跨函数
表示。

建议的下一步不是扩展旧 SplitTreeOcaml，而是：

1. 在 Clight→Rustlight 时为 pointer definition/use 携带稳定 occurrence ID；
2. 实现基本块内 pointer-temp reaching definitions；
3. 为 mutable access 建立 region read/write set 与 last-use；
4. 先生成一个作用域明确的单函数 split rewrite IR；
5. 通过后再考虑循环符号 split 或 nbody。

完成前，StaticSplit 应保持研究设计而不是默认或实验开关。
