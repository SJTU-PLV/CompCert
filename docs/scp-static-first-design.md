# P0-2E.1：Static analysis first, Runtime fallback 设计分析

## 1. 范围与结论

本轮仅做代码审计和方案设计，没有修改 `Clight2Rustlight.v`、Split Tree 算法、Runtime、打印器或 benchmark。分析基于当前 commit `86d4ff8e`、正式性能实验 `.experiments/scp-performance-20261024-094331-13540`、当前生成 Rust，以及本地论文 `refer/2412.15042v1.pdf`。

结论是：**值得实现，但不能直接启用现有 `SplitTreeOcaml.ml`。** 推荐顺序是：

1. 先做 allocation 级、只支持局部固定数组的 `StaticDirect` 原型；
2. 用 sha3 的 `bc[5]` 和类似局部数组验证收益与正确性；
3. 再增加函数摘要，使 sha3 的 `st[25]`、fftw 的 I/O slice 和 nbody 的 `bodies` 能跨函数保持静态表示；
4. 最后重新实现经过类型化、可失败返回的 `StaticSplit`，而不是接上当前使用 `Obj.magic` 和 `failwith` 的 OCaml 草稿。

Static/Dynamic 的选择必须至少以整个 allocation 和独立借用作用域为单位。只要一个可变 allocation 仍有活跃普通 Rust 借用，就不能同时从同一对象构造独立 `Ptr<T>` 路径；否则 Rust 静态借用和 Runtime 的 `borrow_flag` 会成为两套不相知的别名状态。

## 2. 当前翻译流水线

独立 `-drustlight` 路径在 `driver/Driver.ml` 中执行：

```text
Csyntax
  -> SimplExpr.transl_program
  -> Clight2Rustlight.transl_program
  -> PrintRustlight.print_if
  -> .rs
```

`driver/Compiler.v` 的正式路径同样直接调用 `Clight2Rustlight.transl_program`。当前不存在位于 Clight 与 Rustlight 之间或 Rustlight 与打印器之间的静态指针分析 Pass。

### 2.1 当前指针表示

`Clight2Rustlight.v` 将：

- C 数组映射为 `Rusttypes.Tarray`；
- C 指针映射为 `Rusttypes.Tslice`；
- 参数指针初始标记为 `PtrBorrowed`；
- 普通局部指针初始标记为 `PtrUnknown`；
- `malloc` 结果标记为 `PtrHeap`；
- `&x` 标记为 `PtrBorrowed`。

这个 origin 分析只区分 `PtrUnknown/PtrNull/PtrBorrowed/PtrHeap` 等粗粒度来源。它没有记录：

- allocation identity；
- 数组完整长度或子区间；
- 字节偏移与元素偏移；
- 指针是否逃逸；
- 同一 allocation 上的别名关系；
- 借用的开始和结束；
- 函数参数之间的关系；
- cast 后的元素类型和有效位模式条件。

虽然类型名叫 `Tslice`，`PrintRustsyntax.ml` 当前会把它打印为 `Ptr<T>`，而非 `&[T]` 或 `&mut [T]`。因此仅把某个 Rustlight 节点的类型改为 `Tslice` 并不能得到普通 Rust slice。

Runtime `Ptr<T>` 保存 `PtrOwner`、元素 offset 和可选 len。Heap owner 使用 `Rc<RefCell<Box<[T]>>>`，Borrowed/Erased owner共享 `Rc<RefCell<()>>` 借用标志。`offset` 会 clone owner；`load/store` 执行分支、溢出和边界检查及动态借用；`cast` 用字节范围保留 allocation identity。这些机制解释了为什么 Runtime fallback 覆盖面较广，也解释了静态路径可能减少的开销。

## 3. Split Tree 当前真实状态

### 3.1 Coq 文件实现了什么

`SplitTree.v` 只有以下数据结构操作：

- `Leaf/Node` 二叉树；
- `PTree` root map；
- `empty`；
- `add_leaf`；
- `add_item`；
- `find_opt`；
- 遍历叶节点。

它没有实现：

- 指针表达式识别；
- symbolic offset；
- offset 比较器；
- flow-sensitive 更新；
- CFG join；
- split_at_mut 代码生成；
- 借用结束或树重置；
- overlap 检测；
- 函数摘要；
- fallback 分类；
- 正确性定理。

`TranslationEnv.v` 定义了 split-tree scope 栈和变量类型 scope 栈，但 `Clight2Rustlight.v` 顶部对它和 SplitTree 的 `Require Import` 被注释，翻译函数也没有使用这个环境。

### 3.2 OCaml 文件实现了什么

`SplitTreeOcaml.ml` 是一个未接入流水线的独立草稿。它能：

- 为常量整数 offset 建立二叉 split tree；
- 构造 `Smethod_call(..., split_at_mut, ...)`；
- 用 `Ppair` 接收左右 slice；
- 记录部分 derived pointer 到 base pointer 的映射；
- 解析某个常量绝对 offset 所在叶节点。

但它不能作为当前 Pass 直接使用，原因包括：

1. 仓库内没有任何调用点，Makefile 中复制到 extraction 的规则也被注释。
2. 它自定义的 `tree/base_ptr_state/internal_env` 与 `SplitTree.v` 的树不是同一表示。
3. 它用 `Obj.magic` 把 `forest` 和 `pointer_to_base_map` 塞入两个不同 Coq 类型的 map，破坏类型安全。
4. slice 元素类型硬编码成 mutable `i32`。
5. `usize` 被硬编码成 `u64`，不具备目标架构可移植性。
6. 只接受 `Z.to_int` 后的常量 offset，没有 symbolic solver 或溢出检查策略。
7. 找不到 derived pointer offset 时假定 0，这不是保守结论。
8. 越界或树不一致时使用 `failwith`，没有回退到 Runtime。
9. `flush_assignments_for_vars` 有意不生成赋值，且会清空 pending 状态；借用作用域恢复没有完整实现。
10. 分支、循环、CFG join、函数调用、指针逃逸和树的生命周期均未处理。
11. 没有分析 split 产生的区域是否确实不重叠，也没有证明 base 在子借用存活期间不再使用。

因此，现有 Split Tree **不能直接支持静态优先翻译**。可复用的是概念、Rustlight 的 `Ppair/Smethod_call` 形状和少量树搜索代码；不能复用其环境编码和错误处理。

## 4. Rustlight 表达能力

Rustlight 已有：

- `Tarray`；
- `Tslice`；
- `ParrayIndex`；
- `Ppair`；
- `Smethod_call`；
- `Eref` 和可变性/origin 字段。

打印器也已经能够：

- 把非 Ptr 的 `ParrayIndex` 打印成 `array[index]`；
- 打印 pair pattern；
- 打印普通 method call；
- 打印 `[T; N]`。

但有三个限制：

1. `Tslice` 当前统一打印为 `Ptr<T>`，没有明确的 native slice 类型。
2. `ParrayIndex` 的 index 只能是 `ident`，不是任意表达式；SimplExpr/SimplLocals 后很多索引已有临时变量，因此最小原型仍可使用，但一般方案应允许 expression index。
3. Rustlight 的语义、place 辅助函数和证明中对 `Ppair/ParrayIndex` 存在 TODO 或不完整分支；把它们用于新 Pass 前要审计相关语义和类型检查。

### 是否必须修改 Rustlight 类型

- **最小原型可以不修改 AST constructor**：用现有 `Tarray + ParrayIndex` 处理局部固定数组；用一个 OCaml side table 标记哪些 `Tslice` 应打印为 native slice，仅用于原型验证。
- **可维护实现建议增加明确表示**，例如 `Tnative_slice mut elem region`，或给 `Tslice` 增加 representation kind：`NativeSlice | RuntimePtr`。否则同一个 `Tslice` 在 AST 中表示 slice、打印时却表示 `Ptr<T>`，分析不变量无法显式表达。
- `split_at_mut` 本身不需要新 statement constructor，现有 `Smethod_call + Ppair` 足够。

## 5. 与 Fromherz/Protzenko 的对照

论文 Section 2.3 的可复用思想是：

- 每个 C base pointer 维护 flow-sensitive split tree；
- 叶节点表示当前仍可使用的 slice；
- 新派生指针在对应叶节点上执行 `split_at_mut`；
- 后续访问根据绝对 offset 映射到当前叶节点和相对 offset；
- symbolic solver 比较 `n`、`n+8` 等 offset；
- 非指针算术形式的 base 使用可作为结束旧 split tree、重新开始借用作用域的信号。

论文方案不能直接照搬的部分：

- 它假设目标 chunks 不重叠；真实 alias 会导致编译错误或运行时越界。
- symbolic solver 不完整，不利用路径条件；失败时论文实现会警告、要求源代码改写，最后还使用“offset 单调递增”的启发式。
- HACL 案例实际进行了 `(void)base` 注解、表达式规范化和 in-place alias wrapper 等源代码改写。
- split tree 依赖其 Mini-C→Rust slice 表示；本项目的 `Tslice` 已被 Runtime `Ptr<T>` 占用。
- 论文的 mutability analysis 是 Rust 代码上的后处理，只添加由 Rust 编译器验证的 annotation；本项目的新 Pass 会改变内存表示和访问语义，风险更高。

本项目可采用其 tree 和 symbolic order 思想，但应改变失败策略：比较失败、alias 不明或作用域不明时单调降级为 Runtime，不能采用未经证明的单调 offset 启发式。

## 6. 建议的分析事实与选择粒度

Pass 为每个 allocation equivalence class 维护：

```text
Origin = LocalArray(id, elem_ty, N)
       | GlobalArray(id, elem_ty, N, readonly)
       | Heap(site, elem_ty, symbolic_len)
       | Parameter(function, position)
       | Field(base, field, range)
       | Unknown

Offset = Const(k)
       | Affine(c + Σ ai*xi)
       | Unknown

Escape = NoEscape | KnownCalls(summary-set) | Return | Store | FFI | Integer | Unknown
Cast   = SameType | ByteView | CompatibleView | TypePun | Unknown
Access = Read(range) | Write(range) | Address(range)
```

另维护：allocation 长度、元素大小、alignment、mutability、live range、调用图/SCC、may-alias 关系，以及每个程序点可用的 symbolic facts。

表示选择以 allocation class 为单位做单调固定点：

```text
StaticDirect  --事实不足/逃逸--> Dynamic
StaticSplit   --比较失败/重叠--> Dynamic
任何已知 UB 或 Runtime 也无法忠实表示的模式 --> Unsupported
```

已经降级的 allocation 不得因后续局部事实重新升级。函数参数的表示由调用图固定点共同决定：所有调用点和被调函数摘要均满足条件才使用 native slice，否则整个参数类降级为 Runtime。

## 7. 四层分类

### 7.1 StaticDirect

前置条件：

- allocation 来源已知，类型、alignment 和有效范围已知；
- 同类型访问，或只做 Rust 可以安全表达的 read-only byte conversion；
- 没有指针→整数→指针；
- 没有返回、存入未知内存或传给无摘要函数；
- mutable 情况下没有两个可能重叠且同时存活的独立引用；
- 所有跨函数调用都有兼容 slice 摘要；
- 整个 allocation 在该作用域内统一采用 native 表示。

可接受模式：

- `a[i]`、`*(a+i)`；
- 固定数组 decay 后只做索引；
- read-only shared aliases；
- 已知长度的 `&[T]`/`&mut [T]` 参数；
- 循环中的动态 index；安全性由 slice bounds check 保证，不要求编译期证明每个 index 值，只要求 slice 本身具有真实完整边界。

撤销条件：未知调用、FFI、cross-type mutable cast、address escape、整数往返、可能重叠 mutable alias、无法建立长度。

目标代码：

```rust
let mut a = [0u64; 25];
a[i as usize] ^= x;

fn f(a: &mut [u64]) {
    a[i as usize] = value;
}
```

### 7.2 StaticSplit

除 StaticDirect 条件外，还要求：

- 同一 allocation 上存在两个或更多同时存活的 mutable derived regions；
- symbolic solver 能证明边界顺序和区间不重叠；
- split boundary 位于真实 slice 范围内；
- 子 slice 存活时 base 和祖先 slice 不再被访问；
- 控制流 join 处有一致的树状态，或在 join 前结束全部子借用并重建新作用域；
- derived slice 不逃逸当前已知生命周期。

目标代码（nbody 的 `j>i`）：

```rust
let (left, right) = bodies.split_at_mut(j as usize);
let b = &mut left[i as usize];
let b2 = &mut right[0];
// 使用 b、b2；离开作用域后恢复 bodies
```

offset 不可比较、区域可能重叠或 base 仍被使用时，整个 allocation 降级为 Dynamic。

### 7.3 Dynamic

保持现有 `Ptr<T>` Runtime。典型情况：

- heap 长度或 provenance 只能运行时得知；
- unknown/indirect call；
- FFI 和 callback；
- 跨类型 mutable view；
- struct 中长期保存的 pointer；
- pointer 返回或存储；
- may-alias mutable 参数；
- symbolic offset 无法比较；
- control-flow join 无法恢复统一借用状态。

代码保持：

```rust
let p: Ptr<T> = ...;
p.offset(i).store(0, value);
let x = p.load(i);
```

Dynamic 是静态证明失败的正常结果，不是翻译失败。

### 7.4 Unsupported

仅用于现有 Runtime 也不能忠实保持语义，或源程序行为不在受支持的定义良好子集内：

- pointer→integer→pointer 后要求恢复 provenance；
- 形成 allocation 之前的指针；
- 已知越界、未对齐 typed access 或无效位模式；
- 依赖重叠 mutable references 的长期同时存活；
- C UB，例如对负有符号值左移。

Unsupported 不应被自动标成 PASS，也不应通过 unsafe 或忽略检查变成 Static。

## 8. Static 与 Dynamic 的边界不变量

最小实现采用以下硬规则：

1. 一个 allocation 在一个借用作用域中只能有一种访问表示。
2. Static native borrow 存活期间，不允许为同一 allocation 构造 `Ptr<T>`。
3. Dynamic→Static 只允许在证明没有遗留 Runtime alias、且新 native reference 来源有效时发生；MVP 禁止这种转换。
4. Static→Dynamic 只允许在全部 native borrow 已结束的边界；MVP 通过预分析避免运行中转换，而不是现场桥接。
5. FFI boundary 默认使 allocation 全部降级为 Dynamic。
6. read-only immutable slice 可共享，但任何可能写入的别名都会触发 mutable alias 检查或降级。
7. fallback 必须在代码生成前完成，不能生成到一半发现失败后拼接两种表示。

最安全的实现方式是先分析完整函数/调用图，得到不可变的 representation plan，然后再翻译。

## 9. Benchmark 候选分析

下表中的 Runtime 调用数是生成 Rust 的**静态调用点数**，不是动态次数，也不是 profiler 热点占比。

| 程序 | 主要来源和操作 | 逃逸/跨函数/cast/alias | 静态机会 | 初始分类 |
|---|---|---|---|---|
| sha3 | local `st[25]`、`bc[5]`、`temp[144]`、`md[64]`；全局只读 round tables；177 load/102 store/112 offset/162 clone/23 cast | `st` 传给 `keccakf`；in/md 跨函数；memcpy/memset；byte pointers；无整数往返 | `bc` 和只读 tables 可立即 direct；`st` 可在函数摘要后变成 `&mut [u64]`；in/md/temp 的 libc 边界先保留 Dynamic | 混合：StaticDirect 候选 + Dynamic |
| fftw | global `i[1024]`、`o[1024]`、`s[8]`；函数中 I/O/stride 参数和 pointer increment；23/9/11/32/4 | 参数跨函数；`is` 与 `os` 在调用点是同一只读数组；I/O 长度由 v/stride 决定；I/O 是否 alias 需调用图证明 | whole-program 下可把 I:&[f64]、O:&mut[f64]、stride:&[i64]；动态 index 保留 slice check | 函数摘要后 StaticDirect，否则 Dynamic |
| fftsp | calloc 的 xr/xi；dfft 参数；复杂动态索引；29/26/26/59/3 | `px=x-1`、`py=y-1` 形成 allocation 前指针；heap；跨函数 | 不能直接 slice 化该指针技巧；需要先规范化索引或单独证明等价变换 | Unsupported for static；现状 Runtime fallback |
| nbody | global `bodies[5]`；b=&bodies[i]，b2=&bodies[j]，且 j>i；66/16/29/18/5 | 跨 advance/energy/offset_momentum；无整数往返；同类型 | read-only energy 可 direct；advance 的 b/b2 可 split_at_mut；字段更新还能合并 load/store | StaticSplit 高价值候选 |
| sha1 | local `data[80]`；context 内 state/length/buffer；51/25/31/30/43 | context 跨多个函数；void*/u8*/u32* byte views；memcpy；union endianness | `data[80]` rounds 可 direct；context byte copies/casts 暂留 Dynamic | 局部 StaticDirect + Dynamic |
| qsort | malloc a/b；递归 quicksort；libc qsort callback；12/6/6/22/7 | heap；void* comparator cast；FFI；callback；递归跨函数 | 自有 quicksort 的 a allocation 理论上可 Vec/slice；b 经过 libc qsort 必须 Dynamic/FFI | Dynamic，后续可分 allocation 优化 a |
| integr | 标量积分循环和函数指针；1 load | callback/function pointer，无数组热路径 | static pointer pass 几乎无收益 | Dynamic callback，其他标量 |
| perlin | global p[512]/permutation[256]；15 load/2 store | init 写全局，随后只读；全局 mutable phase 与线程/alias 需分析 | 若证明 init-before-use 且之后只读，可 direct；不是 MVP | StaticDirect 候选但需全局 phase analysis |
| mandelbrot | 标量计算；argv pointer；stdout 输出；1 load | FFI/stdout；无数组计算热点 | static pointer pass 几乎无收益；性能主要含输出 | Dynamic boundary，其他标量 |

### 地址逃逸和整数往返

- sha3/fftw/nbody 的核心数组没有 pointer→integer→pointer。
- sha1 有大量跨类型指针视图，但不是整数往返。
- qsort 指针进入 libc 和 callback，属于 FFI escape。
- fftsp 的关键问题是 base 前负 offset，而非整数往返。
- vmach 才是已知 pointer-integer provenance 丢失案例，本轮不作为优化候选。

## 10. 最小可行原型：局部固定数组 StaticDirect

### 10.1 首选场景

从 sha3 的 `keccakf` 局部数组开始：

```c
uint64 t, bc[5];
bc[i] = st[i] ^ st[i + 5] ^ st[i + 10] ^ st[i + 15] ^ st[i + 20];
```

当前生成形式包含反复构造 Runtime pointer：

```rust
(Ptr::from_ref(&mut bc[..]).offset(i as isize)).store(
    0,
    st.clone().load(i as usize) ^ ...
);
```

第一阶段目标只优化 `bc`：

```rust
let mut bc = [0u64; 5];
bc[i as usize] = st.load(i as usize) ^ ...;
```

第二阶段在建立 `keccakf` 参数摘要后再优化 `st`：

```rust
fn keccakf(st: &mut [u64]) {
    let mut bc = [0u64; 5];
    bc[i as usize] = st[i as usize]
        ^ st[(i + 5) as usize]
        ^ st[(i + 10) as usize]
        ^ st[(i + 15) as usize]
        ^ st[(i + 20) as usize];
}
```

### 10.2 静态条件

MVP 只接受：

- Clight `fn_vars` 中的固定大小 `Tarray`；
- 元素类型不含 pointer/union；
- 只通过 `a[i]`、`*(a+i)`、`&a[i]` 在当前函数内使用；
- 地址不返回、不存储、不传参、不传 FFI；
- 不做 cross-type cast；
- 不与其他 pointer 形成可能重叠的 mutable alias；
- 所有访问在同一 representation plan 中重写。

索引可以动态；Rust 数组索引保留 bounds check。分析无需证明每个循环界，只需保证没有绕过数组边界的其他访问形式。

### 10.3 推荐实现位置

长期正确位置是 **Clight→Rustlight 期间**：此时仍保留 C allocation、array decay、pointer expression 和函数签名信息，能够建立 provenance 和 fallback plan。到打印前，多个 C 形态已经折叠为粗粒度 `Tslice/PtrUnknown`，恢复来源更困难。

但最小原型可以不修改核心 Coq 翻译：

1. 新增 OCaml `StaticAccessAnalysis.ml`，在 `SimplExpr` 后的 Clight 上只读分析；
2. 输出 `allocation_id -> StaticDirect | Dynamic(reason)` side table；
3. 新增 OCaml Rustlight→Rustlight 小 Pass，利用 plan 将符合条件的 `Pderef(Ebinop(array,index))` 重写为 `ParrayIndex`；
4. 原型用 side table 告诉打印器 native/static representation；
5. 任意未匹配节点都保持原 Rustlight，不修改 Runtime 路径。

这会修改 Driver/新 OCaml pass/少量打印集成，但不修改 `Clight2Rustlight.v`。它是未形式化的工程原型，适合先验证性能潜力，不适合作为最终可信翻译实现。

推荐的原型文件范围：

- 新增 `clight2rustlight/StaticAccessAnalysis.ml/.mli`；
- 新增 `rustfrontend/StaticDirectRewrite.ml/.mli`；
- 小范围接入 `driver/Driver.ml`；
- 小范围增加 `PrintRustlight.ml` 的 representation query；
- 测试和文档。

MVP 不应调用 `SplitTreeOcaml.ml`，也不需要更改 Rustlight AST。验证收益后，再决定是否增加 `Tnative_slice` 并把分析移入 Coq。

### 10.4 Fallback

分析结果必须携带 reason：

```text
Dynamic(CrossFunction)
Dynamic(UnknownEscape)
Dynamic(CrossTypeCast)
Dynamic(MayAlias)
Dynamic(FFI)
Dynamic(SymbolicOrderUnknown)
```

只有整项 allocation 通过白名单规则才重写。遇到未知语法、CFG join 或 side-table 缺项时原样保留 Runtime AST。禁止在重写过程中抛异常后留下半静态程序。

## 11. StaticSplit 的后续最小设计

在 StaticDirect 稳定后，为 nbody 增加：

1. affine offset 表示；
2. 简单关系事实，例如循环结构给出的 `0 <= i < j < nbodies`；
3. live derived pointer 分析；
4. typed split tree，叶节点携带 element type、base interval、Rust variable 和 borrow scope；
5. `result` 返回：`SplitOk(plan) | NeedDynamic(reason)`，不使用异常；
6. CFG join：只有树结构等价才合并，否则在借用可结束时 reset，不能 reset 时降级；
7. base-use 检查：子 slice 活跃时禁止访问祖先。

第一版 symbolic solver 只支持常量和规范化 affine expressions；无法比较时降级。不要采用论文中的“假定单调递增”最终启发式。

## 12. 回归测试计划

### StaticDirect 正例

- 固定局部数组常量索引读写；
- 动态索引读写，Rust bounds check 保留；
- 同一数组多次读取；
- immutable shared aliases；
- struct-free primitive arrays；
- sha3 `bc[5]` 最小提取用例。

### StaticSplit 正例

- 常量边界的两个 disjoint mutable chunks；
- split 顺序与 offset 顺序不同；
- `j>i` 模式产生 `left[i]` 与 `right[0]`；
- 借用作用域结束后重新使用 base。

### 必须 fallback

- pointer 传给未知函数；
- pointer 存入 struct/global 或返回；
- cross-type mutable cast；
- pointer→integer→pointer；
- offset 无法比较；
- 可能重叠 mutable aliases；
- CFG 两分支产生不同 split tree；
- FFI/callback；
- heap allocation 长度来源不明。

### Unsupported/拒绝

- allocation 前指针；
- 已知越界；
- unaligned typed view；
- C UB 示例。

每个测试检查：分类 reason、生成代码是否含 `Ptr`、Rust 编译、stdout/exit code 严格一致、unsafe 数量。不得以 Rust 编译成功替代行为验证。

## 13. 消融实验

保留 P0-2C 目录和 12.6742× 原始结果，不覆盖。建立三个独立配置和实验目录：

- A：Runtime-only，当前 baseline；
- B：StaticDirect + Runtime fallback；
- C：StaticDirect + StaticSplit + Runtime fallback。

固定同一 commit 基线、机器、电源状态、Clang/rustc、`-O3/-O`、输入、5 warmup、30 repetitions、batch 和 seed。每项记录：

- 翻译成功率；
- Rust 编译成功率；
- 严格正确性状态；
- median slowdown 和 bootstrap CI；
- 每类 allocation/访问点数量；
- 生成代码静态 `load/store/offset/clone/cast` 数量；
- 可选的 profiler 动态调用/时间占比；
- unsafe 块数量及类别；
- 生成代码行数；
- Pass 实现代码量和分类 reason 分布。

静态调用点减少不等于动态开销减少，论文性能结论应以运行时间和 profiler 为准。建议先对 sha3、nbody、fftw 做 profiler baseline，再做 B/C。

## 14. 安全性与形式化责任

### 最终需要证明的主张

如果声称翻译保持语义或静态分类 sound，需要证明：

- origin/offset/range 抽象对 Clight 内存的保守性；
- StaticDirect index 对应同一 allocation 中同一元素；
- StaticSplit 生成 regions 两两不重叠且覆盖关系正确；
- base 和子 slice 的 live ranges 满足 Rust alias rules；
- 函数摘要在所有调用点成立；
- representation demotion 不产生混合 alias；
- fallback 程序与原 Runtime-only 翻译等价；
- CFG join/reset 不提前恢复 base；
- cast/alignment/validity 条件正确。

### 原型阶段可作为经验结果

- 分类覆盖率；
- Runtime 静态/动态调用减少；
- 24/25 正确性回归；
- slowdown 改善；
- unsafe 数量变化；
- 编译成功率和失败 reason。

Rust borrow checker只能验证生成 Rust 的引用规则，不能独自证明 C→Rust 访问对应关系和语义保持。

## 15. 研究价值

### 可消除的热点

- sha3：固定数组 state/bc 的反复 `Ptr` 访问；
- fftw：已知 call graph 下的 input/output/stride slice；
- nbody：disjoint pair 的 Runtime load/store/clone；
- sha1：局部 message schedule `data[80]`；
- perlin：在完成全局 phase 分析后的只读 table。

### Split Tree 不能解决的问题

- pointer-integer provenance；
- cross-type byte/type-punning views；
- FFI callback；
- malloc/free ownership和变长 heap；
- in-place-or-disjoint API；
- allocation 前指针；
- struct 中长期保存的指针；
- 未知调用和复杂 control-flow lifetime；
- 完整对象重复复制，这需要字段更新/聚合优化，不是 split tree 问题。

### 相对论文方案的实际增量

仅复用 split tree 不是理论创新。可能形成技术增量的是：

- 静态 native representation 与 allocation-aware Runtime fallback 的统一分类；
- 不要求修改 C 源码、不使用 monotonic-offset 猜测的保守降级；
- 显式的 Static/Dynamic 借用边界不变量；
- 在同一工具中对 coverage、正确性、安全边界和性能做消融；
- 将现有 Runtime 作为复杂 C idiom 的兼容层，而不是全有或全无地拒绝翻译。

若没有 soundness 论证，这应描述为混合工程策略和经验结果，不能包装成新的已证明静态分析理论。

## 16. 推荐下一步

建议实现，第一步只做以下范围：

1. 新增只读 Clight allocation/use collector；
2. 只分类 fixed local primitive arrays；
3. 只做 `StaticDirect`，未知情况 100% 回退；
4. 选择 sha3 `bc[5]` 的通用模式作为首个端到端案例；
5. 记录 classification reason 和重写数量；
6. 运行所有正确性回归和小规模性能对照；
7. profiler 确认收益后，再增加函数摘要和 nbody StaticSplit。

不要先修改 `SplitTree.v`，也不要先尝试把当前 `SplitTreeOcaml.ml` 接入。最先需要建立的是可信的 provenance/escape/representation plan；split tree 只是 StaticSplit 的后端数据结构，不能替代前置安全分析。
