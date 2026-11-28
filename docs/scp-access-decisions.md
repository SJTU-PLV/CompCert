# P0-2E.7：显式 Access Decision 接口

## 目标与结论

本轮把 Static-first 的安全选择变成 `StaticAccessAnalysis` 输出、
`PrintRustlight` 只读消费的显式决策。打印器不再仅凭“某参数被标为 native”重新
决定任意 pointer expression 是否可以索引，也不再独立解释 signed/unsigned 常量
或实现另一套 checked arithmetic。

默认模式仍不执行静态分析；`-fstatic-direct` 开启时才生成并消费决策。没有修改
Runtime、Split Tree、Coq 核心翻译规则或原始 benchmark，也没有新增 `unsafe`。

## Access Decision

接口定义四种结果：

```ocaml
NativeArrayAccess
NativeReadOnlySliceAccess
NativeReadOnlySliceCall
RuntimeFallback
```

`NativeArrayAccess` 包含 function 与 allocation identity。局部数组仍采用 allocation
级原子选择。

`NativeReadOnlySliceAccess` 包含：

- callee function identity；
- parameter identity；
- element type；
- 已规范化的常量元素 offset；
- callee RequiredRange。

`NativeReadOnlySliceCall` 包含：

- caller/callee identity；
- parameter index；
- caller allocation identity；
- call-site base offset；
- RequiredRange。

决策记录在分析阶段完成后只通过查询函数暴露。函数标识始终参与 key，因此不同
函数中重复的 CompCert local ident 不会相互覆盖。

## Expression identity 方案

当前 Clight→Rustlight 翻译会重建、包装或消除表达式节点，项目没有保留稳定的
source-node ID。因而不能诚实地声称存在跨阶段 AST occurrence identity。源码位置、
表达式文本、Rust 字符串和结构 hash 也都不适合作唯一标识。

本轮采用稳定的结构化语义键：

```text
Access: (function, parameter, normalized element offset)
Call:   (caller, callee, parameter index, allocation, base offset)
Array:  (function, allocation)
```

此外，分析器保存实际出现的 offset 集合，而非仅保存 `[min,max)` 包围区间。这样
稀疏范围 `[2,6)` 不会自动授权未在 Clight 中出现的 offset 3 或 4。

这是当前受支持常量表达式子集的可靠 identity，但不是一般 expression occurrence
映射。未来若需要区分相同 parameter/offset 上具有不同副作用上下文的节点，应在
Clight→Rustlight 转换时显式携带 node ID，而不是扩大该语义键的含义。

## 统一 canonicalization 不变量

Clight 与 Rustlight AST 类型不同，所以仍各自有一个无副作用的结构解码器；但数值
语义已集中到 `StaticAccessAnalysis`：

- `canonical_int32`；
- `canonical_int64`；
- `checked_offset_add`；
- `checked_offset_neg`。

两阶段共享 signed/unsigned 解释和溢出行为。打印器的结构解码结果还必须精确命中
Access Decision 才能生成 native 索引，因此结构识别本身不再授予安全权限。

支持的结构仍限于 `base`、`base + constant`、`constant + base`、
`base - constant` 及其嵌套。pointer cast、pointer/integer round-trip、未知临时量和
溢出均不会获得决策。

## 原子 fallback

分析器先完成 effect、alias/escape、RequiredRange、所有调用点长度和表示一致性
检查，然后才提交该函数参数的全部 access/call decisions。

打印器遵守：

- 无 `NativeArrayAccess`：走原 Ptr 路径；
- 无精确 `NativeReadOnlySliceAccess`：不生成 native slice 索引；
- 已选 native 函数签名但缺少精确 call decision：立即拒绝本次生成，而不是把单个
  调用局部打印成 Ptr，避免 native/Runtime 半混用。

因此分析失败保持完整 Runtime fallback；决策表与 Rustlight AST 不一致则 fail
closed，不生成半优化程序。

## Required Range 关联

每个 `NativeReadOnlySliceAccess` 携带 callee `[L,U)`；每个 call decision 携带
caller allocation、base offset `B` 和同一 RequiredRange。分析阶段已经证明：

```text
0 <= B + L
B + U <= allocation_length
```

打印器只按已批准的 `B` 选择 `&a[..]` 或 `&a[B..]`，不能自行扩大 slice。

## 测试

`tests/static_direct/` 当前共有 49 个 C 测试。新增：

- 两个函数使用相同局部变量名/ident；
- 两个 allocation 使用相同表达式结构；
- 相同 parameter/offset 访问重复出现；
- unsigned 64-bit 极大偏移必须 fallback。

既有测试继续覆盖 nested addition、非零 base offset、多调用点 range、单个不兼容
调用点触发全函数 fallback、未覆盖 pointer temp、Runtime alias、escape、cast、
one-past 和 overflow。

“缺失/过期 decision”不能从 C 源码直接构造，因为 decision 与同次不可变 AST 分析
一起产生；对应防线由打印器的精确 lookup 和 fail-closed 分支实现。若未来增加 OCaml
模块级测试入口，应直接构造篡改后的 decision table/Rustlight AST 验证该异常路径。

所有测试检查 C/Rust stdout、退出码、分类日志、生成代码形状、默认 Runtime 输出和
`unsafe` 数量，而非只检查 rustc 是否接受。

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
python3 benchmark.py --keep-failures --results /tmp/clight2rust-p027-default.csv
python3 benchmark.py --static-direct --keep-failures --results /tmp/clight2rust-p027-enabled.csv
```

结果：Python 25/25、Ptr Runtime 10/10、StaticDirect 49/49，其余导出测试通过。
默认和优化模式均为 24 PASS、1 个已知 `vmach` RUST_RUNTIME_FAIL；CSV/JSON 逐项
一致。

已有路径保持：

- `sha3::keccakf::bc[5]`：NativeArrayAccess；
- `almabench::planetpv(epoch)`：`&[f64]`，RequiredRange `[0,2)`；
- `siphash24::crypto_auth(k)`：`&[u8]`，RequiredRange `[0,16)`。

最终生成的优化代码形态不变，因此没有重跑正式或探索性性能实验，也没有修改
P0-2C 数据。

## 对 StaticSplit 的意义与剩余限制

Access Decision 为未来 StaticSplit 提供了明确的 evidence 边界：function、allocation、
类型、base offset、RequiredRange 和 fallback reason 已能作为后续决策输入。

但仍缺少：

- 真正跨 Clight/Rustlight 的 occurrence ID；
- CFG reaching definitions 与循环固定点；
- 符号范围；
- 读写区域和同时活跃借用；
- 生命周期及不重叠区域证明。

因此当前接口是 StaticSplit 的工程基础，而不是 StaticSplit 安全性证明本身。下一步
最合理的工作是在翻译时携带稳定 node ID 或显式 rewrite annotation，再研究局部
pointer-temp provenance，而不是让打印器恢复安全推导职责。
