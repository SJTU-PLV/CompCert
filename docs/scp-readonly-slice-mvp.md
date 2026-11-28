# P0-2E.4：跨函数只读 Slice MVP

## 实现位置与范围

本轮继续使用默认关闭的 `-fstatic-direct`。分析位于
`SimplExpr.transl_program` 之后、`Clight2Rustlight.transl_program` 之前的
`StaticAccessAnalysis.ml`；代码生成仍在结构化 Rustlight printer 中完成，没有文本替换。

第一版只支持单层内部直接调用。一个成功转换必须同时改变：

1. caller 的局部 primitive array allocation；
2. callee 对应形参，由 `Ptr<T>` 改为 `&[T]`；
3. callee 内的直接只读索引，由 `.load` 改为 slice indexing；
4. 所有调用点，由 `Ptr::from_ref` 改为 `&array[..]`。

不生成函数克隆，不建立 Native/Runtime 临时 bridge，不修改 Runtime、Split Tree 或 Coq 翻译。

## Allocation identity 修正

实现过程中发现 P0-2E.2/E.3 以单独的 Clight `ident` 作为局部 allocation key。CompCert atom
表示名字，不足以区分不同函数中同名的 `out`、`k`、`jd` 等局部绑定。该问题导致旧统计把
若干 allocation 相互覆盖。本轮把 key 修正为 `(function_id, local_id)`，printer 查询也携带
当前函数 identity。

修正后 25 个 benchmark 的真实函数内固定数组数量为 24，而不是此前报告的 15；其中
StaticDirect 仍只有 sha3 `keccakf::bc`。修正前后的 24/25 行为结果不变，但后续论文不应继续
引用旧的 15 allocation 作为完整统计。

## 形参表示与安全条件

形参分类为 RuntimePtr、NativeReadOnlySlice 或 Unknown。NativeReadOnlySlice 必须满足：

- 指向非 volatile primitive 类型；
- 内部函数、直接调用、非递归、未被取函数地址；
- 参数只出现在 `p[i]` 或 `*p` 的读取位置；
- 不写入、不返回、不保存、不 cast、不转整数；
- 不传给其他调用、FFI、builtin 或函数指针；
- 所有调用点的对应实参都是同类型的、已知函数内 local array allocation；
- allocation 没有别名、escape、cross-type cast 或其他 Runtime Ptr 路径；
- 同一形参的全部调用点均兼容，否则整个形参及相关 allocation 回退。

函数体扫描基于 SimplExpr 后的 Clight。形成 one-past、保存中间指针、未知 offset，即使没有
立即解引用，也不会被当作 native slice。负数或越界下标仍由 `TryFrom<usize>` 和 Rust slice
bounds check 拒绝；本 MVP 不把 C 未定义访问转化成“成功”行为。

共享 slice 的 lifetime 使用 Rust 函数参数生命周期省略规则，borrow 在直接调用结束时终止，
因此 caller 可以在返回后继续修改原数组。没有新增 unsafe。

## 所有调用点一致性

分析先收集内部函数、直接调用边和函数值使用，再逐形参检查所有 call site。只要存在以下任一
情况，整个形参保持 RuntimePtr：

- 某个调用点传入全局、参数、heap pointer、派生 pointer 或未知 origin；
- 函数被用作函数值或函数指针；
- 自递归；
- 某个 caller allocation 已经存在别名或 Dynamic 使用；
- 实参元素类型与形参 pointee 不一致。

## 生成代码示例

```c
static int sum(const int *p) { return p[0] + p[1]; }
int a[2];
sum(a);
```

Runtime-only：

```rust
extern "C" fn sum(mut p: Ptr<i32>) -> i32 {
    p.load(0) + p.load(1)
}
sum(Ptr::from_ref(&mut a[..]));
```

NativeReadOnlySlice：

```rust
fn sum(p: &[i32]) -> i32 {
    p[usize::try_from(0).expect("invalid C array index")]
      + p[usize::try_from(1).expect("invalid C array index")]
}
sum(&a[..]);
```

## 真实 benchmark 候选

### almabench `planetpv(epoch)` / `jd[2]`

`jd` 是 bench/test 栈帧内的 `double[2]`，生命周期覆盖直接调用。源 C 中 planetpv 只读取
`epoch[0]` 和 `epoch[1]`，不保存或返回 epoch。然而 SimplExpr 后的访问包含当前 MVP 不接受的
中间 pointer arithmetic 表示，严格检查结果为 `strict=false`。因此 test::jd 和 bench::jd
均保持 RuntimePtr。

### siphash24 `crypto_auth(k)` / `k[16]`

两个 caller 都提供局部 `u8[16]`，crypto_auth 逻辑上只读取 key。但 `U8TO64_LE(k)` 与
`U8TO64_LE(k + 8)` 展开后包含中间派生指针/offset 表示，严格检查同样为 `strict=false`。
因此 test_vectors::k 和 speed_test::k 保持 RuntimePtr。

全套 benchmark 共发现 16 个具有 ReadOnlyAccess 参数摘要的函数、20 个候选形参，但没有一个
同时满足严格函数体和所有调用点条件：NativeReadOnlySlice 函数与 allocation 均为 0。

## 回归测试

`tests/static_direct/` 新增或复用了以下覆盖：

- 单个整数只读 slice；
- 两个只读 slice 参数；
- f64 循环读取；
- 同一函数多次调用、返回后继续写 caller 数组；
- callee 写入、返回 pointer、保存全局、未知调用；
- 不兼容调用点、函数指针、递归、cross-type cast、caller alias。

5 个正向 native 程序实际生成 `&[T]` 和 `&array[..]`；每个正向用例还会重新用默认模式翻译、
编译和运行，并确认默认输出仍使用 Ptr。所有测试比较 stdout bytes 和退出码，并比较默认/优化
生成代码的 unsafe 数量。

## 正确性结果

执行：

```text
opam exec --switch=rcompcerto -- make -j2 ccomp
python3 -m unittest discover -s tests -v
sh tests/test_rustlight_export.sh
sh tests/test_string_literals.sh
sh tests/test_static_union.sh
sh tests/test_runtime_ptr.sh
sh tests/test_static_direct.sh
python3 benchmark.py --keep-failures --results /tmp/clight2rust-readonly-baseline.csv
python3 benchmark.py --static-direct --keep-failures --results /tmp/clight2rust-readonly-enabled.csv
git diff --check
```

默认与 `-fstatic-direct` 均为 24 PASS、vmach RUST_RUNTIME_FAIL；25 项均翻译并通过 rustc。

## 量化结果

真实 benchmark：

| 指标 | 数量 |
|---|---:|
| 固定 local array allocation | 24 |
| 只读摘要候选函数 | 16 |
| 只读摘要候选形参 | 20 |
| NativeReadOnlySlice 函数 | 0 |
| NativeReadOnlySlice allocation | 0 |
| StaticDirect allocation | 1 |
| Dynamic allocation | 23 |

由于真实 benchmark 新增覆盖为零，没有新的正式或探索性性能收益，也没有运行无意义的三模式
benchmark 计时。P0-2C 的 12.6742x 和 P0-2E.2 的 sha3 诊断结果均未覆盖。

独立 `readonly_slice_float_loop` 仅用于机制验证：生成代码中的 load 1→0、store 4→0、
offset 4→0、clone 1→0、unsafe 0→0；源码 1,288→1,436 bytes（显式 TryFrom/bounds 代码使
源码文本变大）。这些是静态调用点，不是动态执行次数；该微程序太短，不用于性能主张。

## 限制及 mutable slice 判断

- SimplExpr 引入的中间 pointer temporaries 尚未被归一化回 base+index，因此真实候选被拒绝。
- 不支持多层调用链、全局/heap/参数来源 allocation、函数特化或函数克隆。
- 不支持 subslice、one-past、递归、callback、FFI 或 cross-type view。
- OCaml 分析与 printer 改写尚未形式化。

机制本身值得保留，但现阶段不建议立即扩展为 `&mut [T]`。下一步应先实现一个经过验证的
Clight pointer-expression canonicalization，把 SimplExpr 临时变量恢复为可证明的
`base[index]` 访问；在只读 slice 获得真实 benchmark 覆盖后，再研究 mutable slice 的唯一借用
和全调用链 representation consistency。
