# P0-2E.2：StaticDirect MVP

## 范围与插入位置

本轮实现的是默认关闭的实验路径 `-fstatic-direct`，没有修改
`Clight2Rustlight.v`、Split Tree 或 Runtime。driver 在
`SimplExpr.transl_program` 得到 Clight、进入已验证翻译函数之前，调用独立的
`StaticAccessAnalysis`；分析结果以 Clight `ident` 为 allocation identity，打印器只查询
“整个 allocation 是否为 StaticDirect”。未开启开关时不运行分析，打印路径保持原样。

这是一项 OCaml 侧的保守实验性优化，不属于现有 Coq 翻译正确性证明的覆盖范围。
它不依赖尚未接入的 `SplitTreeOcaml.ml`。

## 分析与安全条件

候选对象仅来自函数的 `fn_vars`，且必须是编译期已知长度的局部数组。当前可接受元素为
非 volatile 的 `Tint`、`Tlong` 或 `Tfloat`。分析遍历整个函数语句和表达式；只有
`*(array + index)`（包括 Clight 中正常的 array-to-pointer decay）被记录为直接访问。
以下任一证据会使整个 allocation 回退，已经记录的局部访问也不会被改写：

- `UnknownPointerOrigin`：没有识别到可改写访问；
- `AddressEscapes`：地址作为普通值逃逸或被返回；
- `UnknownCall`：数组地址传给函数、FFI 或 callback；
- `CrossTypeCast`：数组参与类型转换；
- `UnsupportedOffset`：出现不能归约为单次数组索引的指针运算；
- `PossibleAlias`：同一指针表达式不能确定唯一 allocation；
- `UnsupportedElementType`：结构体、union、指针数组、volatile 等；
- `InvalidArraySize`：数组长度不是可接受的编译期非负值。

StaticDirect 与 Dynamic 不会在同一 mutable allocation 上混用。生成的原生索引借用只持续
一次读或写表达式，不会与 `Ptr<T>` 路径共同存在。索引使用
`<usize as TryFrom<_>>::try_from(index).expect(...)`，不会把负下标静默转换成巨大的
`usize`；Rust 数组本身继续执行上界检查。对定义良好的、位于对象范围内的 C 访问，该转换
保持原有值访问；负下标或越界本来不属于本 MVP 支持的定义良好输入。

## 代码生成

例如 sha3 的 `keccakf` 中：

```rust
// Runtime-only
(Ptr::from_ref(&mut bc[..]).offset(i as isize)).store(0, value);
let x = bc.load(i as usize);

// -fstatic-direct
bc[<usize as TryFrom<_>>::try_from(i).expect("invalid C array index")] = value;
let x = bc[<usize as TryFrom<_>>::try_from(i).expect("invalid C array index")];
```

分析和打印改写分离；打印器只处理 Rustlight 的结构化 `Ederef/Ebinop` 与
`Pderef/Pparenthesize` 节点，没有源码字符串或正则替换。Dynamic 分支继续走原有 printer，
其 `Ptr<T>` 边界检查、借用检查和 cast 行为均未改变。

## 测试

`tests/static_direct/` 包含四个 StaticDirect 正向程序：i32 多次读写、u64 循环索引、
f64 读写、多个独立数组；以及五个回退程序：地址逃逸、数组传参、结构体元素、偏移后别名、
跨类型 cast。`tests/test_static_direct.sh` 对每个程序同时执行：

1. GCC 与 Rust 运行结果的字节级 stdout 和退出码比较；
2. 正向用例必须出现分类摘要和 `TryFrom` 原生索引；
3. 回退用例必须出现 Dynamic 摘要并保留 `Ptr::from_ref`。

实际执行并通过：

```text
python3 -m unittest discover -s tests -v                 # 25/25
sh tests/test_rustlight_export.sh                        # PASS
sh tests/test_string_literals.sh                         # PASS
sh tests/test_static_union.sh                            # PASS
sh tests/test_runtime_ptr.sh                             # 10/10
sh tests/test_static_direct.sh                           # 9/9
```

## 现有 benchmark 回归

构建命令：

```text
opam exec --switch=rcompcerto -- make -f Makefile.extr depend
opam exec --switch=rcompcerto -- make -j2 ccomp
```

严格回归命令和结果：

```text
python3 benchmark.py --keep-failures \
  --results /tmp/clight2rust-static-baseline-final.csv
# PASS 24, RUST_RUNTIME_FAIL 1 (vmach)

python3 benchmark.py --static-direct --keep-failures \
  --results /tmp/clight2rust-static-enabled-final.csv
# PASS 24, RUST_RUNTIME_FAIL 1 (vmach)
```

两组均完成 25/25 翻译和 Rust 编译。vmach 仍在原有 provenance 检查处失败；没有新增回归，
也没有改变严格 PASS 定义。

## 覆盖率与生成代码变化

对开启开关的 25 个 benchmark 汇总 translation 日志：

| 指标 | 数量 |
|---|---:|
| 函数内固定数组 allocation | 15 |
| StaticDirect allocation | 1 |
| Dynamic allocation | 14 |
| StaticDirect 静态访问点 | 83 |
| `UnknownCall` 回退 | 13 |
| `UnsupportedElementType` 回退 | 1 |

唯一命中者是 sha3 的 `keccakf::bc[5]`。这是静态访问点计数，不代表运行时动态次数。
sha3 生成文件的静态文本计数如下：

| 指标 | Runtime-only | StaticDirect | 变化 |
|---|---:|---:|---:|
| `.load(` | 177 | 128 | -49 |
| `.store(` | 102 | 68 | -34 |
| `.offset(` | 112 | 78 | -34 |
| `.clone(` | 162 | 162 | 0 |
| `unsafe {` | 16 | 16 | 0 |
| Rust 源码字节数 | 62,100 | 60,195 | -1,905 |

本轮没有新增 unsafe 生成规则。

## 探索性性能对照

只有 sha3 在指定的 sha3、sha1、nbody、fftw、integr 中存在 StaticDirect 候选；其他四项应
报告为“未覆盖”，不能据此声称没有收益。sha3 使用相同 rustc `-O`、相同输入、固定 seed
20261024、5 次预热、10 次交错诊断测量。程序单次已超过 200 ms，因此 batch size 为 1；
计时范围仍包括外部进程启动，但该启动成本相对约 1.4--2.2 秒执行时间很小。

| 版本 | Rust median |
|---|---:|
| Runtime-only | 2.2074 s |
| StaticDirect | 1.3852 s |

`StaticDirect / Runtime-only = 0.6275`，即本次探索性运行约减少 37.2% 时间。该结果不是
P0-2C 正式数据，不替换 12.6742x 几何平均或 sha3 的正式 slowdown；它只表明移除 83 个
静态 Runtime 访问点具有可测量潜力。正式主张仍需要冻结版本后的独立完整重复实验和 profiler。
原始 10+10 个样本、两套生成源码和可执行文件保存在
`.experiments/static-direct-mvp-20261127/`（该目录按项目规则不纳入 Git）。

## 已知限制与 StaticSplit 下一步

- 当前分析是语法化、函数内、allocation 级的保守分析，没有 CFG 数据流、符号范围证明或
  跨函数摘要。
- 数组地址一旦传参即回退，即使被调函数实际上只读或内联后可证明安全。
- 不优化参数、全局、堆 allocation、多维数组、结构体/union 元素、跨类型访问或指针整数往返。
- 不能由本 MVP 推导完整内存安全或语义保持；OCaml pass 和 printer 改写尚未形式化。
- `TryFrom` 与 Rust bounds check 是有意保留的动态检查；本轮没有尝试消除它们。

下一步 StaticSplit 应先增加 allocation/region metadata、函数摘要和 CFG 上的逃逸/别名分析，
再对能够证明不重叠的作用域生成 `split_at_mut`。在同一 allocation 可以同时走静态和 Runtime
路径之前，必须先设计统一的借用状态与 representation transition；不能直接复用当前
`SplitTreeOcaml.ml` 草稿。
