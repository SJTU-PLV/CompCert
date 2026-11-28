# P0-2E.5：只读指针表达式规范化

## 结论

本轮在既有 `-fstatic-direct` 实验路径内加入了一个保守的、仅用于
`NativeReadOnlySlice` 的常量元素偏移规范化器。默认 Runtime-only 路径不变，
没有修改 Runtime、Split Tree 或 Coq 翻译规则，也没有新增 `unsafe`。

真实 benchmark 新增两个命中：

- `almabench::planetpv(epoch)`；
- `siphash24::crypto_auth(k)`。

默认模式和开启 `-fstatic-direct` 的模式均为 24 PASS、`vmach` 1 个已知
`RUST_RUNTIME_FAIL`。

## SimplExpr AST 证据

用 `ccomp -dclight -c` 导出的 SimplExpr 后 Clight 文本显示：

```c
/* almabench::planetpv */
(*(epoch + 0) - 2451545.0 + *(epoch + 1)) / 365250.0

/* siphash24::crypto_auth */
k0 = (u64)*(k + 0) | ... | (u64)*(k + 7) << 56;
k1 = (u64)*(k + 8 + 0) | ... | (u64)*(k + 8 + 7) << 56;
```

在 Clight 构造层面，第二组访问是嵌套的
`Ederef(Ebinop(Oadd, Ebinop(Oadd, Evar k, 8), n))`。旧检查只可靠接受
单层 `Ederef(Ebinop(Oadd, base, index))`；此外 `(u64)` 是对加载结果的标量
转换，却被旧规则与 pointer cast 一并拒绝。因此 `crypto_auth::k` 的
`strict=false` 并非写入或逃逸，而是表达式形状过度保守。

## 分析范围与不变量

规范形式为：

```text
KnownBase(parameter, element_type, constant_element_offset)
```

当前识别：

- `p = base`（表达式根）；
- `base + constant`、`constant + base`；
- `base - constant`；
- 上述形式的嵌套组合；
- 对解引用所得标量进行整数/浮点标量 cast。

偏移以 pointed element 为单位，不进行字节缩放。合并使用有符号 64 位 checked
加法/取负；超出表示范围即不匹配。只有最终被解引用的非负常量偏移才打印为
`slice[Nusize]`，Rust slice 索引继续保留边界检查。

以下不建立 provenance：pointer/integer round-trip、pointer cast、跨类型 cast、
未知 base、非恒定的嵌套 base、函数指针、返回或存储指针。分析仍采用全函数/
全部调用点一致的 `NativeReadOnlySlice` 表示；任一调用点不兼容就完整回退。

## 控制流和临时变量

本轮没有假装具备 CFG 数据流分析。跨语句临时链：

```c
const int *p = a + 2;
const int *q = p + 3;
return *q;
```

仍为 RuntimePtr。分支合并的不同来源、循环中变化的来源也回退。原因是当前
Clight 级分析没有为每个 program point 建立 reaching-definition/provenance 环境；
放行会违反“变量重赋值后不得沿用旧来源”的不变量。合法的向前再向后偏移仅在
同一无副作用表达式内支持，例如 `*((a + 5) - 3)` 规范化为 offset 2。

one-past 指针若作为值被保存或比较，不改写成 `slice[len]`；测试确认其回退。
本轮只把能够消去中间指针可观察值的最终解引用改为索引。

## 代码生成

修改位于：

- `clight2rustlight/StaticAccessAnalysis.ml`：Clight 表达式的 base/offset 分解，
  区分 scalar-result cast 与 pointer cast；
- `rustfrontend/PrintRustlight.ml`：对已被 whole-function 分析选为
  `NativeReadOnlySlice` 的 Rustlight 表达式做同构分解并打印常量索引。

示例：

```rust
// 之前
(k.clone()).offset(8).load(7)
// 之后
k[15usize]
```

该规则不基于 benchmark、函数名或变量名，不使用字符串替换。

## 回归测试

`tests/static_direct/` 新增：

- 正向：单层常量偏移、嵌套常量偏移、同表达式内合法向后偏移、多个只读派生访问；
- 回退：pointer/integer round-trip、one-past 值保留、跨语句临时链、分支不同来源。

连同原测试共 37 个 StaticDirect/readonly-slice C 测试全部通过。测试检查 C/Rust
stdout 字节相同、退出码相同、分类日志、native slice 代码形状，并验证优化前后
`unsafe` 数量相同。Python 25 个单元测试、Rustlight export、字符串常量、
static/union 以及 Ptr Runtime 10 个测试均通过。

## 全量正确性

实际命令：

```sh
opam exec --switch=rcompcerto -- make -j2 ccomp
python3 benchmark.py --keep-failures --results /tmp/clight2rust-p025-default.csv
python3 benchmark.py --static-direct --keep-failures --results /tmp/clight2rust-p025-enabled.csv
```

两种模式均为 `PASS=24, RUST_RUNTIME_FAIL=1 (vmach)`。CSV/JSON 由同次运行生成；
没有修改 benchmark 判定。

## 覆盖与静态调用点

本轮新增两个真实 native-readonly 函数，调用者中共四个 local allocation 使用
native slice（almabench 的两个 `jd`，siphash24 的两个 `k`）。生成源码的全文件
静态计数如下；它们不是动态调用次数：

| 程序 | 模式 | load | store | offset | clone | unsafe | 字节数 |
|---|---:|---:|---:|---:|---:|---:|---:|
| almabench | Runtime | 87 | 15 | 15 | 24 | 7 | 21599 |
| almabench | 优化 | 84 | 10 | 10 | 22 | 7 | 21490 |
| siphash24 | Runtime | 54 | 12 | 27 | 64 | 4 | 34011 |
| siphash24 | 优化 | 38 | 10 | 17 | 48 | 4 | 33361 |

## 探索性性能

同一机器、同一 `rustc -O`，每种模式预热 5 次，随后用固定种子交错执行 10 次，
并逐次校验 stdout/退出码：

| 程序 | Runtime median | 优化 median | 变化 |
|---|---:|---:|---:|
| almabench | 166.553 ms | 155.640 ms | -6.55% |
| siphash24 | 1205.591 ms | 1043.766 ms | -13.42% |

这是诊断性单轮结果，不替代 P0-2C 正式数据，也不能单独证明热点来源。

## 已知限制和下一步

当前最重要的缺口是可靠的局部 CFG provenance 分析（reaching definitions、分支
join、循环固定点）以及对实际访问范围的显式证明/摘要。扩大只读调用链前，建议
先实现“同一基本块单赋值临时”的数据流原型，并对调用者固定数组长度建立
required-range 检查；否则应维持现有回退。

StaticSplit 还需要 allocation 区间、同时活跃借用、读写集合、符号范围比较和
跨控制流生命周期信息。常量只读 pointer canonicalization 本身不足以支持
`split_at_mut`。
