# P0-2E.6：Static-first Required Range Analysis

## 审计结论

审计发现，P0-2E.4/E.5 的 `NativeReadOnlySlice` 选择原先只验证：callee 参数只读、
调用点来自同类型局部数组、allocation 不与 Runtime 路径混用。它没有显式记录：

- caller 数组的元素数量；
- 实参相对 allocation 起点的偏移；
- callee 的最小/最大访问下标；
- `B + range` 是否仍在 allocation 内。

打印器也曾把所有 native 实参统一输出为 `&a[..]`。因此旧实现对直接数组实参的
已测程序可以工作，但安全条件并未完整编码；尤其不能合理放行 `a + B`。

本轮补齐这些条件。没有修改 Runtime、Split Tree、Coq 核心翻译或 benchmark，
也没有增加 `unsafe`。

## 数学定义

对于只读 pointer 参数 `p`，若全部实际解引用都能规范化为相对 `p` 的常量元素
下标集合 `I`，定义：

```text
RequiredRange(p) = [min(I), max(I) + 1)
```

无解引用、存在非常量下标、checked arithmetic 溢出或未知 provenance 时，range
为 unknown，不构造一个猜测范围。

对于长度为 `N` 的 caller allocation，实参为相对 allocation 起点偏移 `B`，接受
该调用点必须同时证明：

```text
0 <= B + L
B + U <= N
```

其中 `[L,U)` 是 callee RequiredRange。所有加减法使用 checked `int64`，单位为
pointed element，而不是字节。

## Range 与 provenance

range 不能替代 provenance。分析先确认实参 base 是当前 caller 中唯一的候选
allocation，再规范化 `base +/- constant`。pointer/integer round-trip、pointer cast、
跨类型 reinterpret cast、未知 pointer temp、逃逸和间接调用仍回退。

同一 allocation 继续采用全有或全无策略：只有它的所有地址调用都成为经过验证的
native 调用时，才标记为 native allocation；否则整个 allocation 使用 RuntimePtr。
没有 native borrow 与独立 Runtime `Ptr<T>` 的局部桥接。

## Caller/Callee 信息流

`StaticAccessAnalysis` 的 candidate 现在保存固定数组长度。callee 分析遍历表达式，
从最终解引用收集 RequiredRange。每个直接调用点进一步得到：

```text
(allocation identity, array length N, argument base offset B)
```

类型相同且范围证明成立后，函数参数才被标为 `NativeReadOnlySlice`。任意调用点失败
会令该形参所有调用点一致回退。

对于非零已证明偏移，打印器生成：

```rust
f(&a[4usize..])
```

而不是错误的 `f(&a[..])`。callee 的访问仍使用 Rust slice 索引，因此保留运行时
bounds check；静态证明保证定义良好的已选路径不会依赖该 panic 才发现 caller 范围
不足。

## Canonicalization 一致性

分析器与打印器目前仍处理不同 AST（Clight 与 Rustlight），无法直接共享表达式
数据类型。本轮没有做高风险的大重构，而是同步并测试以下规则：

- `base + constant`；
- `constant + base`；
- `base - constant`；
- nested constant offsets；
- checked add/negate；
- signed/unsigned 32/64-bit constant 的数学值；
- pointer cast 一律不匹配；
- scalar cast after dereference 不改变 range。

特别修复了旧代码把 unsigned 常量按 signed 解码的风险。分析决定 native 后，测试
同时检查打印出的 slice 起点与分析日志；打印器不能独立扩大可访问范围。更稳健的
长期方案仍是由分析器导出显式 call-site decision metadata，避免两侧重复分解。

## StaticDirect 审计

局部 `StaticDirect` 仍只选择固定长度 primitive array，并保持 allocation 级全有或
全无。生成索引使用 `TryFrom` 和 Rust 数组 bounds check，不会关闭负下标或越界
检查。它目前没有为循环符号下标生成静态 RequiredRange；这不是本轮新增能力。
对定义良好的 C 输入，实际访问必须位于数组内；对越界 C 程序，Rust 拒绝/panic
不能被描述为行为等价。该事实需要在支持子集说明中保留。

## 测试

新增范围用例：

- 16 元素数组满足 `[0,16)`：native；
- 8 元素数组不能满足 `[0,16)`：fallback；
- 20 元素数组以 offset 4 传入 `[0,16)`：native，生成 `&a[4..]`；
- 20 元素数组以 offset 5 传入：fallback；
- 稀疏访问 `p[2]`、`p[5]`：range `[2,6)`；
- 多调用点中一个数组过短：全函数 fallback；
- 负向访问：当前表示无法保留 slice 前缀，fallback；
- nested offset：native；
- 极大偏移/checked overflow：fallback；
- 未知循环下标：fallback。

已有 escape、Runtime alias、pointer/integer round-trip、cross-type cast、one-past
value 测试继续通过并保持 fallback。当前 `tests/static_direct/` 共 45 个 C 用例，
全部通过。对潜在 UB 的越界调用放在不可执行分支中，仅用于验证分类，不把其输出
作为等价性证据。

## 回归结果

执行：

```sh
opam exec --switch=rcompcerto -- make -j2 ccomp
python3 -m unittest discover -s tests -v
sh tests/test_rustlight_export.sh
sh tests/test_string_literals.sh
sh tests/test_static_union.sh
sh tests/test_runtime_ptr.sh
sh tests/test_static_direct.sh
python3 benchmark.py --keep-failures --results /tmp/clight2rust-p026-default.csv
python3 benchmark.py --static-direct --keep-failures --results /tmp/clight2rust-p026-enabled.csv
```

结果：Python 25/25、Ptr Runtime 10/10、StaticDirect/range 45/45；其他导出回归
全部通过。两种 benchmark 模式均为 24 PASS、1 个已知 `vmach`
`RUST_RUNTIME_FAIL`，CSV/JSON 状态一致。

## 真实 benchmark 覆盖

全套程序共发现 20 个只读 pointer 参数候选。11 个因 RequiredRange unknown 回退；
真实 benchmark 中没有出现“已知 range 但 allocation 不足”的调用点。

保留的 native 路径：

| 函数参数 | RequiredRange | caller allocations |
|---|---:|---|
| `almabench::planetpv::epoch` | `[0,2)` | `test::jd[2]`, `bench::jd[2]` |
| `siphash24::crypto_auth::k` | `[0,16)` | `test_vectors::k[16]`, `speed_test::k[16]` |

`sha3::keccakf::bc` 的原有局部 StaticDirect 命中保持。`sha3::get64le::p` 虽有
`[0,8)`，但调用 allocation/别名条件不满足，仍回退。

因已有三个 benchmark 的最终生成优化路径未变化，本轮没有重复性能实验；继续保留
P0-2C 正式数据和此前明确标为 exploratory 的数据。

## 限制与 StaticSplit 准备度

当前仍无法证明：

- 一般循环/符号下标范围；
- 跨语句 pointer temp 的 reaching definition；
- 分支 join 与循环固定点；
- 从内部 pointer 向前访问所需的“slice 前缀”表示；
- 递归、函数指针和深层跨函数链；
- 初始化状态和更复杂 aggregate 的逐元素有效性。

因此尚未具备直接实施 StaticSplit 的充分基础。RequiredRange 已提供 allocation
区间的一部分信息，但 StaticSplit 还需要读写集合、同时活跃借用、区域不重叠证明、
生命周期和 CFG 数据流。建议下一步先把 call-site decision 变成单一显式元数据，
再实现有限的基本块内 pointer-temp provenance，而不是扩大不受证明约束的覆盖率。
