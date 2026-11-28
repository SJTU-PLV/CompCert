# P0-2G：结构体字段更新语义审计与优化消融预运行

## 状态与结论

本轮首先收窄了 `-fstruct-access`：只有 mutable `Tslice` 表示的稳定局部
`Ptr` 变量、primitive integer/float 字段、单条 Rustlight `Sassign` 才能使用
`with_mut`。复杂 pointer place、raw/immutable pointer、嵌套字段、pointer/aggregate
字段均完整回退。

四种正确性配置均为 24 PASS / 1 个已知的 vmach `RUST_RUNTIME_FAIL`：

- Runtime-only；
- `-fstatic-direct`；
- `-fstruct-access`；
- `-fstatic-direct -fstruct-access`。

当前机器在实验时使用电池供电并持续放电，工作树按任务要求保留未提交修改，且
观察到显著后台 CPU 活动。因此项目现有正式结果门禁中的 clean worktree 不满足，
环境稳定性也不足。本轮没有生成或声称 24 项、30 次的正式 SCP 性能结果；只保存
了 4 个代表程序、每配置 3 次的交错预运行，用于验证消融构建和测量流程。

## 语义审计

### Clight/Rustlight 求值顺序

`Clight2Rustlight.v::transl_stmt` 对 `Sassign e1 e2` 先调用
`cexpr_to_place e1`，再调用 `cexpr_to_pexpr e2`。在 SimplExpr 后，函数调用等副作用
已成为独立 statement，Rustlight 的 RHS 是 pure expression；本原型不处理带有
statement-level call 的复合表达式。

原打印路径：

```rust
let mut tmp = p.load(0);
tmp.field = rhs;
p.store(0, tmp);
```

优化路径：

```rust
let value = rhs;
p.with_mut(0, |object| object.field = value);
```

对稳定局部 `p`，lvalue address 的求值只是读取局部 Ptr，不含索引、解引用、全局
访问或调用。RHS 在 mutable dynamic borrow 前完成，所以 RHS 通过别名读取或前置
statement 修改同一对象时，不会在 borrow 期间嵌套访问。字段 store 仍在 RHS 后发生。

### `load/store/with_mut`

三种 owner 的检查关系如下：

| Owner | `store` | `with_mut` | 审计结论 |
|---|---|---|---|
| Heap | `actual_index`、共享 `borrow_flag.borrow_mut()`、`RefCell` mutable borrow | 相同，然后传入元素的 `&mut T` | 检查一致 |
| Borrowed | shared borrow flag、signed offset、len check、`ptr::write` | 相同范围/borrow check，然后临时 `&mut T` | 已初始化且有效 `T` 时一致 |
| Erased | shared borrow flag、byte range/alignment 由 cast/`checked_erased_index` 保证、`ptr::write` | 相同检查，然后临时 `&mut T` | 有效对齐且已初始化 `T` 时一致 |
| Null | store panic | store panic | 均拒绝；错误文本/发生时点不作为 UB C 的等价保证 |

`load` 要求 `T: Clone` 并复制完整结构体；生成的含 Ptr 字段结构体会克隆其 Rc owner。
`store` 随后替换完整对象。`with_mut` 只写 primitive field，不克隆或替换其他字段。
对 C 的 shallow field assignment，后者更直接；但“消除 Rust 管理对象的 Clone/Drop
是否完全不可观察”尚未形式化。因此本轮仍将开关保持默认关闭。

### 等价性分级

**由代码直接确认：**

- RHS 在 scoped mutable borrow 前求值；
- 不跨 statement 合并；
- bounds、offset、Erased byte-range 和共享动态 borrow flag 未删除；
- primitive field 的 Rust 赋值不会改变其他字段；
- 未新增 `unsafe`。

**可论证但尚未形式化：**

- 对 SimplExpr 后的 pure RHS 和稳定局部 pointer base，转换保持受支持程序的字段赋值；
- 实际别名的两个 Ptr 在 RHS 借用结束后才进行 mutable field store。

**依赖前置条件：**

- pointee 必须是已初始化、对齐、有效的 Rust `Tstruct`；
- mutable `Tslice` 的来源和 Ptr owner 必须满足 Runtime 既有不变量；
- C 程序不能依赖 invalid/null/out-of-bounds pointer、未初始化 padding/field、volatile、
  data race 或 pointer-integer provenance 等未支持行为；
- Clone/Drop/Rc 属于翻译 Runtime 的内部管理效果，不得被 C 程序观察。

**仍不确定/未证明：**

- 尚无 Coq 语义保持定理；
- printer pattern 仍不是跨 Clight→Rustlight occurrence 的显式 Access Decision；
- 原 Runtime `from_ref_const` 仍提供可写 API，这是已有整体安全风险，不由本优化修复；
- panic 的诊断文本和 invalid-pointer 程序中的 RHS 副作用顺序可能不同。这类源程序不在
  定义良好、受支持的等价范围内，不能用一次 C 输出验证。

## 收窄的触发条件

实现位于 `PrintRustlight.ml`，当前同时要求：

1. target 精确为 `Pfield(Pderef(Plocal ... Tstruct), field)`；
2. local pointer 类型为 `Tslice Mutable`，即现有 Runtime `Ptr<T>` 路径；
3. field 是 Rustlight integer、long 或 float；
4. 不处理 nested field、raw pointer、immutable pointer 或复杂 pointer place；
5. 每个 Rustlight assignment 独立生成 scoped update。

这是经过审计的 printer-level decision，但不是理想的长期接口。下一步应在 Clight 分析
阶段产生 `ScopedPrimitiveFieldStore` decision，携带 function/allocation/statement identity、
mutable pointer representation 和 field type；打印器缺失 decision 时必须回退。由于当前
Clight/Rustlight occurrence mapping 尚未覆盖 struct field store，本轮没有做高风险的大型
重构。

## 新增测试

`tests/struct_access/` 现在覆盖：

- 单字段及连续多字段；
- 多种 primitive 字段；
- 两个对象、两个实际别名 pointer；
- RHS 调用及修改同一别名对象的前置调用；
- 含 pointer field 的结构体仅更新 primitive field；
- stack Borrowed owner、malloc Heap owner、数组内部 offset；
- 复杂 pointer place 与 nested struct field 的 fallback。

`tests/runtime_ptr.rs` 另外验证 Borrowed、Erased owner 的 scoped mutation、越界拒绝及
alias 共享 borrow flag。结果：Runtime 13/13，struct-access 11/11。所有定义良好案例均
比较 C、默认 Rust、优化 Rust stdout 和退出码；优化前后 unsafe 数量相同。

## 四组正确性回归

结果保存在 `.experiments/p02g-ablation-20261128/`：

| 配置 | PASS | 已知失败 | CSV/JSON |
|---|---:|---:|---|
| Runtime-only | 24 | vmach 1 | 一致 |
| Static-first | 24 | vmach 1 | 一致 |
| Struct-access | 24 | vmach 1 | 一致 |
| Combined | 24 | vmach 1 | 一致 |

Python 25/25、Ptr Runtime 13/13、StaticDirect/readonly 49/49、StaticSplit fallback
12/12、struct-access 11/11 均通过。

## 审计后的静态覆盖

收窄后实际生成 `with_mut` 的 benchmark 为：binarytrees 1、knucleotide 8、lists 2、
nbody 9、sha1 3。chomp 和 nbody 的 7 个复杂 place 命中被保守撤销。100 个
benchmark×variant 翻译全部成功。完整 load/store/offset/clone/with_mut/unsafe/源码大小
计数保存在 `static_operation_counts.csv`。这些是静态调用点，不代表动态热点占比。

## 消融预运行（不可用于论文正式数值）

条件：1 次预热、3 次正式样本、C 与四种 Rust 配置随机交错，seed 20261024。机器处于
电池供电、后台负载不受控；样本太少，未计算 bootstrap CI。

| Benchmark | Runtime-only | Static-first | Struct-access | Combined |
|---|---:|---:|---:|---:|
| almabench | 77.14x | 72.52x (-5.99%) | 77.65x (+0.65%) | 72.87x (-5.53%) |
| nbody | 32.88x | 33.09x (+0.67%) | 26.30x (-20.01%) | 26.41x (-19.67%) |
| sha3 | 226.88x | 144.32x (-36.39%) | 230.28x (+1.49%) | 146.29x (-35.52%) |
| siphash24 | 33.85x | 29.30x (-13.43%) | 33.92x (+0.21%) | 29.34x (-13.31%) |

括号为相对 Runtime-only median 的变化。微小正负变化均应视为噪声，不能据此主张性能
回归或收益。原始数据位于 `pilot/raw_samples.csv` 和 `pilot/summary.json`。

## 正式实验尚未完成的原因和最小后续步骤

现有 `performance.py` 只表示 `c`/`rust` 两种 implementation，不能在同一 block 内交错
四个 Rust variant。若分别运行四个 experiment，容易引入时间漂移，也不满足本任务要求。
正式消融前应做一次兼容扩展：配置中声明 immutable variant 名称及 ccomp flags；prepare
为每个 variant 生成独立 Rust/可执行文件；execution 每个 block 随机排列 C+四 variants；
analyzer 对每 variant 计算相对同一 C 的 median slowdown 和 bootstrap CI。旧配置缺少
variants 时必须继续映射为单一 `rust`，以保持 P0-2C 格式可重建。

正式运行还需要：提交/固定当前源码以满足 clean-worktree 门禁、接通稳定电源、关闭高
CPU 后台任务、记录 power/thermal state，然后执行 5 次预热和至少 30 次正式测量。本轮
没有绕过 `formal_results` 或用预运行替换 P0-2C。

## 可支持与不可支持的 SCP 主张

当前可支持：两类优化均保持所测 24 项严格行为一致；scoped field store 在 nbody 的受控
探索实验中有明显收益；Static-first 与 struct-access 针对不同访问模式，可以组合。

当前不能支持：优化对任意 C 程序语义保持；完整内存安全；四配置全量几何平均改善；
微小 benchmark 变化为真实性能效应；StaticSplit 值得因本轮数据继续投入。StaticSplit
仍为真实 benchmark 零命中，当前更值得先完善显式 struct access decision 和正式消融框架。
