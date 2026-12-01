# P0-2J：Fused Checked Pointer Access MVP

## 1. 结论

本轮实现了默认关闭的 `-ffused-ptr-access`，benchmark CLI 对应
`--fused-ptr-access`。原型只融合稳定局部 Runtime `Ptr` 的立即派生访问，保留
Heap、Borrowed、Erased 的原有边界、byte-range、动态借用和 null 检查，不改变
allocation representation，也没有新增 unsafe。

四组完整正确性结果均为 24 PASS / 1 个既有 vmach `RUST_RUNTIME_FAIL`：

1. Runtime-only；
2. Fused-only；
3. Static-first + Struct-access；
4. Static-first + Struct-access + Fused。

五项探索性实验显示融合具有实际价值，但数据在电池供电和未受控后台负载下获得，
`formal_results=false`，不能替代正式全量实验。

## 2. 旧 Runtime 行为与顺序

旧派生访问形如：

```rust
p.clone().offset(delta).load(0)
p.clone().offset(delta).store(0, rhs)
```

执行顺序为：

1. 求值 `p` 并 clone `PtrOwner`；Heap clone allocation 与 borrow flag 两个 `Rc`，
   Erased 还 clone keepalive；
2. 求值 delta；
3. `offset` 对 `self.offset + delta` 做 checked-add，成功后构造临时 Ptr；
4. load：直接执行 owner 分派、bounds/borrow 和读取；
5. store：先求值 RHS，再执行 owner 分派、bounds/borrow 和写入；
6. 临时 Ptr drop，减少对应引用计数。

`offset` 本身不检查 allocation bounds，因此 one-past 和暂时负 offset 可以形成；真正
解引用时才检查。offset overflow 在 store RHS 之前发生，而 bounds/borrow panic 在 RHS
之后发生。融合不能交换这两个失败点。

## 3. Fused API

新增：

```rust
pub fn load_at(&self, delta: isize) -> T where T: Clone
pub fn store_at_with(&self, delta: isize, value: impl FnOnce() -> T)
```

`load_at` 先 checked-add 当前 offset 与 delta，再沿原 load owner 分支访问 index 0。
`store_at_with` 先 checked-add，再调用 RHS closure，最后沿原 store owner 分支执行
bounds/borrow/write。closure 签名是必要设计，而不是性能技巧：普通
`store_at(delta, rhs)` 会在进入方法前求值 RHS，从而把 RHS 移到 offset overflow 前。

现有 `load/store` 也复用 `load_from/store_from`，但其公开语义和检查顺序不变。

### Owner 条件

- Heap：保持 allocation 和 borrow flag，仍对 `Rc<RefCell<Box<[T]>>>` 做实际索引和动态借用；只是不为立即派生访问 clone owner。
- Borrowed：保持原 base、真实 len、shared borrow flag；继续检查 final signed index。
- Erased：保持 base、byte_len、keepalive 与 borrow flag；继续使用元素大小计算 byte end，cast 时已有的 alignment 条件不变。
- Null：offset arithmetic 成功后仍在 load/store owner 分支 panic。

API 不扩大 len、不改变 provenance、不把 one-past 变成可解引用地址。

## 4. 编译器匹配范围

只识别 Rustlight 中的结构化 pointer add/sub：

- base 为稳定局部 `Tslice`/Runtime Ptr；
- delta 为整数常量或稳定局部整数；
- 派生 pointer 被立即 dereference；
- pointer cast 赋值得到的局部变量被标为 tainted，不融合其访问；
- 未知函数返回的 pointer 局部被标为复杂来源；malloc/calloc/realloc owner 仍可融合；
- native readonly slice 参数不进入 Runtime fused 路径。

不匹配复杂 base、nested load delta、cast、函数调用 base、全局 pointer、独立保存或逃逸的
derived Ptr。打印器使用 Rustlight constructor，不解析或替换已生成字符串。

SimplExpr 已把 RHS 函数调用等副作用提取为先行 statement；`store_at_with` 接收的是最终
Rustlight RHS，并仍保证方法内部 offset check 在 closure RHS 前、bounds/borrow 在其后。

## 5. 测试

`tests/runtime_ptr.rs` 从 13 项扩展到 20 项，新增：

- Borrowed 正负 offset load/store；
- Heap fused access 与越界；
- Erased byte bounds；
- offset overflow 时 RHS 不执行；
- bounds failure 前 RHS 已执行；
- null 与 one-past 拒绝；
- alias 共享动态 borrow flag。

`tests/fused_ptr_access/` 有 13 个 C 测试，覆盖 offset 0、正负 offset、derived chain、
Heap、Borrowed、alias、RHS side effect、重复访问，以及 one-past、cross-type cast、
derived escape、complex function-call base 的 fallback。所有定义良好案例严格比较 C、
默认 Rust、Fused Rust stdout 与退出码。

完整回归：Python 30/30；Ptr 20/20；StaticDirect/readonly 49/49；StaticSplit fallback
12/12；struct-access 11/11；fused 13/13。

## 6. 25 项静态分类

以下为生成语法调用点，不代表动态次数。fallback 依次为 complex-base/delta/cast。

| Benchmark | Fused load | Fused store | Fallback C/D/Cast |
|---|---:|---:|---:|
| aes | 98 | 40 | 199/6/0 |
| almabench | 14 | 4 | 73/0/0 |
| binarytrees | 1 | 0 | 0/0/0 |
| bisect | 19 | 14 | 0/5/0 |
| chomp | 12 | 4 | 0/3/0 |
| example | 0 | 0 | 0/0/0 |
| fannkuch | 12 | 8 | 0/0/0 |
| fft | 29 | 24 | 0/0/0 |
| fftsp | 29 | 24 | 0/0/0 |
| fftw | 15 | 1 | 1/7/0 |
| fib | 0 | 0 | 0/0/0 |
| integr | 1 | 0 | 0/0/0 |
| knucleotide | 6 | 4 | 7/1/0 |
| lists | 2 | 0 | 0/0/0 |
| mandelbrot | 1 | 0 | 0/0/0 |
| nbody | 1 | 0 | 0/0/0 |
| nsieve | 1 | 0 | 2/0/0 |
| nsievebits | 1 | 0 | 0/2/0 |
| perlin | 0 | 0 | 15/0/0 |
| qsort | 10 | 6 | 0/0/2 |
| sha1 | 4 | 4 | 25/0/0 |
| sha3 | 39 | 33 | 78/55/0 |
| siphash24 | 44 | 4 | 10/0/0 |
| spectral | 9 | 5 | 0/0/0 |
| vmach | 2 | 17 | 0/15/0 |

合计 350 load、192 store；直接记录的 fallback 为 complex base 410、unsupported delta 94、
cast 2。默认到 Fused 的源码语法计数：`.clone()` 1156→614，`.offset()` 575→383；
生成 unsafe 均为 396。源码总大小 445891→425111 bytes。

owner 类型是运行时属性，不能从每个静态调用点准确分类。独立测试已经分别覆盖 Heap、
Borrowed、Erased；真实程序包含三者，但本文不虚构逐 owner 动态比例。

## 7. 探索性性能

方法：相同机器/输入，C 与四个 Rust variant 每 block 随机交错；5 warmup、10 正式
block、共同 batch、seed 20261024。全部 375 条样本有效。

| Benchmark | C ms | Runtime ms / × | Fused ms / × | Combined ms / × | Combined+Fused ms / × | Fused ΔRuntime | C+F ΔRuntime |
|---|---:|---:|---:|---:|---:|---:|---:|
| fftw | 16.204 | 1362.694 / 84.10× | 947.570 / 58.48× | 1364.729 / 84.22× | 947.194 / 58.46× | -30.46% | -30.49% |
| fftsp | 10.557 | 539.388 / 51.09× | 133.547 / 12.65× | 539.283 / 51.08× | 133.374 / 12.63× | -75.24% | -75.27% |
| sha3 | 8.497 | 2397.981 / 282.22× | 1715.570 / 201.91× | 1363.445 / 160.46× | 736.000 / 86.62× | -28.46% | -69.31% |
| nbody | 34.084 | 1216.907 / 35.70× | 1217.773 / 35.73× | 974.362 / 28.59× | 973.982 / 28.58× | +0.07% | -19.96% |
| sha1 | 21.269 | 634.877 / 29.85× | 490.909 / 23.08× | 622.942 / 29.29× | 479.938 / 22.57× | -22.68% | -24.40% |

五项几何平均 slowdown：Runtime 66.4162×、Fused 41.5049×、Combined 56.5443×、
Combined+Fused 33.3488×。Fused/Runtime 几何平均时间比 0.62492（降低 37.51%），
paired bootstrap 95% ratio CI [0.62278, 0.62651]。Combined+Fused/Combined 为 0.58978
（降低 41.02%），95% ratio CI [0.58876, 0.59837]。

这组数据是 exploratory：开始/结束均为电池供电（约 73%→60%），后台负载未受控，
无 thermal warning。不能把窄 CI 当成跨环境保证。

只读 `sample` 支持效应方向：fftsp Runtime 中 dfft、load/store/check/drop 都出现于热点，
融合构建执行时间显著缩短；fftw、sha3、sha1 仍有剩余 Runtime check/allocator 热点。
单次 1 秒采样不能提供精确占比。

## 8. 限制与下一步

- 原型匹配和 taint 筛选仍在打印阶段，不是 Coq 证明的一部分。
- dynamic/nested delta、pointer-return base 和跨类型 pointer 局部均保守 fallback。
- 融合保留每次最终访问的 bounds/borrow 检查，因此不会消除 Runtime 的全部成本。
- nbody 只有 1 个 fused load，性能无变化，说明下一步不是扩大此 pass 去特判 nbody。

结论：值得保留并扩大验证范围。下一步应先在受控环境运行 24 项完整四配置消融，并把
fused decision 前移为显式 metadata；随后再做 primitive struct field `with_ref`，因为
nbody Combined sampling 中完整 struct `load` 仍是主要剩余路径。当前不建议转而实现
完整 Split Tree。

## 9. 归档

- 正确性：`.experiments/p02j-fused-ptr-access/correctness-*.csv/.json`
- 静态命中：`.experiments/p02j-fused-ptr-access/static_hits.csv`
- 性能：`.experiments/p02j-fused-ptr-access/performance/`
- profiling：`.experiments/p02j-fused-ptr-access/performance/profiles/`
