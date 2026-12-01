# SCP 论文证据清单

本文将 Clight2Rust 当前可以由源码、Coq 定义、测试和实验支持的主张，与尚未证明或不应作出的主张分开记录。基线源码为 `c2rust-light` 的 `4a48f0e2a96b428882805661baa5bbf789a25df2` 加当前待冻结 P0-2J/P0-2K diff；正式引用前应替换为提交后的新 commit 和 tag。

## 1. 形式化定义与实际翻译边界

### 1.1 已存在的 Coq/Rocq 定义

- `clight2rustlight/Clight2Rustlight.v` 定义 Clight→Rustlight 的生成器、变量环境、粗粒度 pointer origin、类型映射、函数和程序翻译。
- `rustfrontend/Rusttypes.v` 和 `rustfrontend/Rustlight.v` 定义 Rustlight 类型、place/expression/statement/function/program 结构。
- `rustfrontend/Rustlight.v` 含 place/path、prefix 与 ownership 辅助关系的若干可判定性及代数性质 lemma。
- `clight2rustlight/TranslationEnv.v` 定义作用域环境；`clight2rustlight/SplitTree.v` 定义 split-tree 数据结构及基本 map/tree 操作。

这些文件说明翻译和中间表示是以 Coq 数据类型编写的，并可由项目构建提取/调用。它们本身不构成完整翻译正确性定理。

### 1.2 当前没有的形式化结论

当前没有覆盖整个 Clight→Rustlight→打印 Rust→Runtime 链路的语义保持 theorem，也没有证明：

- 所有受支持 C 程序与生成 Rust observationally equivalent；
- 所有生成 Rust 都满足 Rust 内存模型；
- Runtime 的 unsafe 实现对任意输入均安全；
- Static-first、struct-access 或 fused access 与原路径形式化等价；
- `SplitTree.v` 已证明 non-overlap 或已接入实际翻译。

论文应表述为“Coq 中定义的翻译 + 经测试验证的工程实现/保守优化”，不能写成“已形式化证明完整语义保持”。

## 2. Runtime 指针模型

`runtime/ptr.rs` 的 `Ptr<T>` 保存 typed view 的 offset/len 与 `PtrOwner<T>`：

- `Heap`：`Rc<RefCell<Box<[T]>>>` 和共享动态 borrow flag；
- `Borrowed`：裸 base、长度与共享 borrow flag；
- `Erased`：字节 base/byte length、可选 keepalive 与共享 borrow flag；
- `Null`。

`load/store/offset/cast/as_ptr` 及 scoped `with_ref/with_mut` 实现 checked arithmetic、范围、byte-range、alignment 和动态借用检查。跨类型 cast 保留已知 allocation 的字节范围，不应扩大范围。Fused `load_at/store_at_with` 复用相同内部检查路径，避免构造临时派生 `Ptr`。

### 已有工程证据

- `tests/runtime_ptr.rs` 覆盖 owner、cast、长度换算、alignment、one-past、正负 offset、动态借用、keepalive、scoped mutation 和 fused/legacy 非法访问一致拒绝。
- 六配置全量正确性回归均为 24 PASS / 1 vmach 已知失败。
- 生成代码 unsafe 静态计数在本轮优化前后不增加。

### 仍需披露的安全边界

- Borrowed/raw pointer API 没有以 Rust lifetime 参数表达来源生命周期。
- `from_ref_const` 的类型仍可能暴露写接口；真正只读存储的写安全依赖翻译器不生成该操作。
- 从字节形成 `&T`/`&mut T` 仍依赖初始化、有效位模式、生命周期和 alias 前置条件；范围与对齐检查不是完整证明。
- 对同一裸地址分别构造的 Ptr 可能具有不共享的 borrow flag。
- `usize::MAX` 未知范围哨兵不能证明真实 allocation 大小。
- pointer→integer→pointer 会丢失 allocation provenance。

因此不能仅凭 Runtime panic 检查或 24 个测试通过宣称“生成代码完全 memory safe”。

## 3. Static-first 与 Runtime fallback

`clight2rustlight/StaticAccessAnalysis.ml/.mli` 和 `rustfrontend/PrintRustlight.ml` 实现默认关闭的 `-fstatic-direct`：

- `StaticDirect`：对保守证明的局部固定 primitive array 使用 native array access；
- `NativeReadOnlySlice`：对所有调用点一致、只读、不逃逸的参数使用 `&[T]`；
- pointer canonicalization：只追踪已知 base 和 checked constant element offset；
- Required Range：验证 caller allocation、call-site base offset 与 callee 访问区间；
- Access Decision：分析器提供结构化 native/fallback 决策，打印器消费决策；
- 任一条件不满足时 allocation/function 整体回退到 Runtime `Ptr<T>`。

当前真实命中为 sha3、almabench 和 siphash24。独立测试验证 native 路径和 fallback 分类，并检查默认模式保持 Runtime 输出。

### 正确性边界

这是保守 OCaml 分析和 Rust borrow checker/差分测试共同支持的工程结果，不在当前 Coq translation theorem 中。它不支持一般 CFG fixed point、一般 symbolic range、复杂 mutable alias、pointer/integer round trip、任意跨类型 cast 或完整跨函数所有权推理。

## 4. Scoped struct-access

默认关闭的 `-fstruct-access` 将满足严格结构条件的 primitive struct scalar field store 从完整结构体 `load/modify/store` 改为现有 `Ptr::with_mut` 的 scoped mutation。RHS 在 mutable borrow 前求值，不跨 statement 合并，不假设不同 C pointer 不别名；复杂 pointer place、嵌套/不支持字段等完整回退。

证据包括 `tests/struct_access/`、Runtime scoped mutation 测试、六配置 24/25 回归，以及 nbody、binarytrees、knucleotide 等静态命中。它尚未形式化证明，且不能推广为一般 struct ownership conversion。

## 5. Fused Checked Access

默认关闭的 `-ffused-ptr-access` 只授权稳定局部 Ptr base、一次纯 scalar delta、立即访问且不保存派生 pointer 的形态。

关键语义条件：

- Oadd 读取保留旧路径的 `delta as usize` 与失败行为，只移除 receiver clone；
- signed subtraction 才使用 checked signed `load_at`；
- fused store 仅用于 primitive `Copy` target；聚合值回退；
- checked offset 在 RHS 前执行，最终 bounds/alignment/borrow 检查在 RHS 后执行；
- Heap/Borrowed/Erased 复用旧 `load_from/store_from` 检查；
- cast、复杂 base、未知 delta、逃逸和不支持类型完整回退；
- 不增加 unsafe，不改变 allocation representation。

证据包括 `tests/fused_ptr_access/`、24 项 Runtime 测试、六配置回归以及 5,040 条正式执行样本的完整规模探索性消融。等价性目前是代码审计与可证伪测试支持的工程论证，不是 Coq theorem。

## 6. 正确性与性能实验

### 6.1 正确性

- 25 个 benchmark 均翻译并通过 Rust 编译。
- 24 个严格比较 stdout bytes 和 exit code 后 PASS。
- vmach 为唯一 `RUST_RUNTIME_FAIL`。
- Runtime-only、Static-first、Struct-access、Combined、Fused-only、Combined+Fused 六配置结果一致。

这说明所测输入上的行为一致性，不代表对所有输入、所有定义良好 C 程序或全部 C 语义的证明。

### 6.2 探索性六配置消融

`.experiments/scp-six-variant-full-exploratory/` 保存 5,040 条有效正式执行样本、720 个完整七实现 block、9,360 条编译/翻译样本及 10,000 次 paired bootstrap。几何平均 slowdown：

- Runtime-only 12.819081×；
- Static-first 12.408675×；
- Struct-access 12.662266×；
- Combined 12.266575×；
- Fused-only 8.768618×；
- Combined+Fused 8.275455×。

Combined+Fused 相对 Runtime-only 减少 35.444247%，paired bootstrap 95% CI 为 [35.135517%, 35.718341%]。

该轮 `formal_results=false`：工作树不干净、开始/结束供电状态不同且后台负载未受控。它支持优化效应方向和下一步假设，不能作为最终受控 SCP 数字。完整限制见 `docs/scp-six-variant-fused-ablation.md`。

## 7. vmach 已知失败

`docs/benchmark-p0-1.7b.md` 记录：vmach 将数组内部 pointer 转为整数，之后再恢复 pointer。`from_raw_parts(..., usize::MAX)` 无法恢复原 allocation base、完整范围与共享 borrow state，合法的数组内部向前移动因此被当作 before-allocation。

同时源程序包含负 signed integer 左移 UB，并依赖 pointer/long 往返的实现定义行为。因此当前决定是不放宽 Runtime 检查、不为 benchmark 特判，并在 Limitations 中明确排除 pointer-integer provenance round trip 和含 UB 的程序。

## 8. Split Tree / Scylla 路线差异

`SplitTree.v` 当前只有 tree/map 基础数据结构；旧 `SplitTreeOcaml.ml` 未接入，并包含 `Obj.magic`、硬编码类型、非保守错误处理及缺失 alias/CFG/fallback 证明，不能直接启用。StaticSplit MVP 对 25 个真实 benchmark 的实际命中为零。

参考的 slice-first/Split Tree 工作优先为 C pointer 区域建立 native slice 与 non-overlap split；本项目当前路线是 Runtime-first，并用 allocation 级保守分析选择 StaticDirect/ReadOnlySlice，否则回退 Runtime。真正技术增量只能表述为这种“静态证据优先、动态 Runtime fallback”的组合实现及其实证评估，不能把参考工作的 tree/symbolic solver 直接复用包装成新理论，也不能声称支持任意 C 或达到未验证的覆盖率。

## 9. SCP 可写主张

在冻结版本和最终正式实验完成后，可以谨慎支持：

1. 一个以 Coq 定义的 Clight→Rustlight 翻译为核心、配合 Rust Runtime 的轻量框架。
2. 严格 benchmark 基础设施区分翻译、编译、运行、输出与退出码，并保留可追溯原始数据。
3. 保守 Static-first、scoped struct access 和 fused checked access 均具有完整 Runtime fallback，默认关闭且未降低所测 24/25 正确性结果。
4. Fused access 在保留既有动态检查的同时减少临时 Ptr/owner clone；完整消融显示其对多个真实程序有跨 benchmark 收益。
5. 对不支持 provenance、复杂 alias 和 UB 程序有明确失败/限制分类，而不是静默标记 PASS。

## 10. 不应作出的主张与证据缺口

不能写：

- “完整证明 C→Safe Rust 语义保持/内存安全”；
- “所有生成代码都是纯 Safe Rust”或“Runtime unsafe 已形式化验证”；
- “24/25 通过证明一般正确性”；
- “bootstrap CI 是语义正确性证明”；
- “C `-O3` 与 Rust `-O` 是严格等价优化级别”；
- “探索性 35.44% 改善就是最终正式 SCP 数字”；
- “Split Tree 已实现或真实 benchmark 已获益”；
- 未经 profiler 证明就把 clone、RefCell 或 bounds check 的单项占比写成确定热点。

主要待补证据：

1. 干净 commit/tag 上、稳定 AC/热状态/后台负载下重复六配置正式实验；
2. 记录 commit、配置/ccomp/Runtime checksum 和环境确认，取得 `formal_results=true`；
3. 对关键热点做 profiler/IR 证据，区分 owner clone、动态 borrow、bounds 与启动/IO；
4. 如提出更强安全主张，需要为 Runtime unsafe 前置条件、translation relation 和三类优化建立形式化语义/精化证明；
5. 扩展输入或测试集，以降低单输入 benchmark 对外部有效性的限制。
