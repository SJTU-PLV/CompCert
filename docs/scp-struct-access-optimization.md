# P0-2F：结构体字段访问诊断与最小优化原型

> 后续 P0-2G 语义审计把触发条件收窄为 mutable `Tslice` 形式的稳定局部
> `Ptr` 变量。本文中的 16 个 nbody 命中点和 6 个 benchmark 命中是审计前
> 的历史结果；审计后的数字见 `scp-optimization-ablation.md`。

## 结论

`nbody` 的热循环确实反复执行完整 `planet` 的 `Ptr::load`/修改单字段/`Ptr::store`。本轮实现了一个默认关闭的 `-fstruct-access` 原型：仅把单条、primitive scalar 结构体字段赋值改为已有 `Ptr::with_mut` 的作用域更新。它不合并 C 语句、不假设两个指针不别名、不删除边界或动态借用检查，也没有增加 `unsafe`。

默认、`-fstatic-direct`、以及 `-fstatic-direct -fstruct-access` 三种模式均为 24 PASS / 1 `vmach` `RUST_RUNTIME_FAIL`。

## 原始 C 与生成代码

`test/c/nbody.c` 的 `advance` 内层循环包含：

```c
b->vx -= dx * b2->mass * mag;
b->vy -= dy * b2->mass * mag;
b->vz -= dz * b2->mass * mag;
b2->vx += dx * b->mass * mag;
```

原生成代码对每一个字段写入复制并写回整个结构体，且 RHS 还再次加载结构体：

```rust
let mut __tmp = b.load(0);
__tmp.vx = (b.load(0)).vx - dx * (b2.load(0)).mass * mag;
b.store(0, __tmp);
```

启用原型后生成：

```rust
{
    let __field_value: f64 = (b.load(0)).vx - dx * (b2.load(0)).mass * mag;
    b.with_mut(0, |__object| {
        __object.vx = __field_value;
    });
}
```

RHS 在取得 mutable dynamic borrow 前完整求值。因此 `b` 与 `b2` 即使别名，RHS 的读和函数调用也不会在 `with_mut` 的借用期内触发嵌套借用。借用只覆盖源 C 的单次字段写入。

## 静态与采样证据

优化前 nbody 生成文件有 66 个 `.load`、16 个 `.store`、18 个 `.clone`；优化后分别为 50、0、15，并新增 16 个 `.with_mut`。源码大小由 12098 增至 12834 字节，生成的 `unsafe` 块均为 32 个。

macOS 环境没有可用的 `xcrun xctrace`，错误为 `unable to find utility "xctrace"`。使用 `/usr/bin/sample` 对两个优化构建各采样 1 秒，原始报告保存在 `/tmp/p02f-nbody-base.sample` 和 `/tmp/p02f-nbody-opt.sample`。按 top-of-stack 汇总：

| 符号 | Runtime-only | `-fstruct-access` |
|---|---:|---:|
| `Ptr::load` | 245 | 199 |
| `checked_erased_index` | 151 | 133 |
| `Ptr::store` | 49 | 未进入 >=5 的汇总项 |

这证明 `Ptr` 的 load/store/bounds 路径实际出现在采样热点中，并且优化构建消除了显著的 store 栈样本；单次低频采样不能给出稳定的精确热点百分比，也不能单独证明全部加速来源。

## 三种候选方案

### A. 打印阶段识别单字段 store

本轮采用。修改 `PrintRustlight.ml`，识别 `Pfield(Pderef(ptr, Tstruct), field, primitive_type)`。优点是改动小且不触及 Runtime；风险通过“单语句、无副作用 base place、RHS 先求值、primitive field”限制控制。它可复用于所有满足该结构的 benchmark，而不依赖名称。

### B. Runtime scoped mutation API

`runtime/ptr.rs` 已有 `with_mut`，覆盖 Heap、Borrowed 和 Erased owner，并复用原边界及动态借用状态。因此无需增加或修改 Runtime API。原型只是更准确地使用已有接口。

### C. 普通 Rust 结构体/引用

可能消除更多 `Ptr`、引用计数和动态检查，但需要证明 allocation identity、独占性、别名、逃逸和借用存活范围。当前 Static-first/StaticSplit 证据不足以授予这种表示，本轮未实现。

## 安全前置条件与 fallback

- 仅处理通过 `Ptr` 解引用得到的 Rust struct 的 primitive integer/float 字段。
- 指针字段、聚合字段、union 和非 `Ptr` lvalue 保持原路径。
- 不跨 statement 合并，不跨函数或控制流延长借用。
- RHS 先求值，保持别名读取和副作用相对于字段 store 的顺序。
- `with_mut` 继续执行 index=0 的 allocation bounds、对齐相关路径和共享动态 borrow 检查。
- 同一条语句不生成额外 raw reference 或 `unsafe`。
- 关闭 `-fstruct-access` 时输出保持 Runtime-only。

该原型目前在打印阶段按 Rustlight place 形状判断，并非来自新的 Coq 证明或 Access Decision。若将其升级为默认优化，建议增加结构化 decision/诊断计数，并证明 SimplExpr/Rustlight 的赋值求值顺序假设。

## 回归测试

新增 `tests/struct_access/` 和 `tests/test_struct_access.sh`，覆盖：

- 单字段读写；
- 同一对象连续多字段更新；
- 两个不同对象；
- 两个可能别名的指针及别名写入；
- 字段更新间的函数调用；
- pointer-valued field 的完整 fallback；
- RHS 函数副作用。

每项均编译运行 C、默认 Rust 和优化 Rust，逐字节比较 stdout，并验证默认代码没有 `with_mut`、优化代码命中、unsafe 数量不变。7/7 通过。

完整验证：Python 25/25；Ptr Runtime 10/10；StaticDirect/readonly 49/49；StaticSplit 保守回退 12/12；结构体访问 7/7。三种全量模式均为 24 PASS，只有已知的 vmach 运行失败。

## 探索性性能

数据目录为 `.experiments/p02f-struct-access-20261127/`，包含 `raw_samples.csv`、`summary.json`、三种全量回归 CSV/JSON 和静态命中表。该数据不是 SCP 正式性能数据。

同一机器、同一输入、`gcc -O3`、`rustc -O`，5 次预热、10 次交错测量：

| 构建 | median | 相对本次 C |
|---|---:|---:|
| C | 33.840 ms | 1.000x |
| Runtime-only Rust | 1175.540 ms | 34.738x |
| `-fstruct-access` Rust | 932.832 ms | 27.566x |

优化 Rust median 比 Runtime-only 降低 20.65%。Runtime-only 数量级复现了 P0-2C 的 34.703x。10 次样本的 Rust 标准差分别为 3.94 ms 和 2.55 ms。

扫描 25 个 benchmark 时，有 6 项生成至少一个 scoped field update：binarytrees 1、chomp 1、knucleotide 9、lists 2、nbody 16、sha1 3。静态命中不等于动态热点，本轮只对 nbody 做了性能实验。

## 是否建议推广

建议保留为实验开关并进一步审查，而不是立即默认开启。它已经有严格差分、别名/副作用测试和 nbody 的真实收益，且复用 Runtime 的安全检查。下一步最有价值的是把该模式前移为显式、可诊断的访问 decision，并用 profiler 验证其他 5 个命中程序；直接转换为普通 Rust struct 则应等待更强的 provenance/alias 证明。它与 Static-first 是互补的 Runtime fallback 优化，不依赖或替代 StaticSplit。
