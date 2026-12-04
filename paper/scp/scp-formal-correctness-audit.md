# Clight2Rust 形式化正确性与可信边界审计

审计基线：`c2rust-light`，commit `381a7233bdf0543752e3803dd115d88094c6bdde`，tag `scp-fused-ablation-v1`。本文只陈述可由该版本源码、原始 TASE 稿件和已保存实验支撑的事实。`paper/clight2rustlight/` 在审计时为未跟踪的用户论文材料；未将其视为冻结源码的一部分，也未改动其中内容。

## 1. 审计结论

Clight2Rust 当前是一个“在 Rocq 中定义核心 Clight→Rustlight 翻译、由 OCaml 打印器和带 `unsafe` 内核的 Rust Runtime 实现执行语义、由保守静态分析选择优化路径”的原型编译器。它不是一个已经证明端到端语义保持或内存安全的 verified compiler。

能够准确支持的最强结论是：

1. 源语言和目标 Rustlight AST、类型/布局辅助关系以及核心翻译函数由 Rocq 定义；
2. 冻结版本在六种配置下均完成 25 个程序的翻译和 Rust 编译，并在所测输入上得到 24 个严格行为一致结果；
3. Static-first、scoped struct-access 和 fused checked access 都有保守触发条件、Runtime fallback 和可证伪测试，但尚无对应的语义保持定理；
4. `Ptr<T>` 对多类非法访问执行动态拒绝，但其内部 `unsafe`、裸指针生命周期、有效位模式、provenance 和 FFI 前置条件尚未被形式化验证。

因此，论文应使用“Rocq-defined translation”“checked trusted runtime”“tested observational agreement on the benchmark inputs”等措辞，而不是“verified translation”“complete semantic preservation”或“fully memory-safe generated programs”。

## 2. 原 TASE 稿件实际主张与实际证明

完整稿件位于 `paper/clight2rustlight/main_final.tex`，对应 PDF 位于同一目录。原稿的研究问题是：如何以较轻量的方式把 CompCert Clight 子集迁移为可由 Rust 编译器接受的 Rust，并用 `Ptr<T>` 动态处理 C 指针算术和别名。

原稿的实际技术路线包括：Clight 作为源 IR、Rustlight 作为目标 IR、Rocq 中的翻译函数、OCaml Rust 打印器、`Ptr<T>` Runtime、libc/callback 包装，以及基准上的编译与输出比较。原稿在 Introduction 明确写道“does not yet come with a full semantics preservation proof”，Conclusion 又将完整 Clight→Rustlight 语义保持列为 future work。因此原论文没有给出 Clight2Rust 的端到端语义保持定理。

需要在 SCP 版本纠正或收窄的原稿表述：

- 原稿把“improved Split Tree algorithm”写为已实现贡献，并称静态 split 与 Runtime fallback 已组合；当前 `Clight2Rustlight.v` 并未导入 `TranslationEnv`/`SplitTree`，`SplitTree.v` 只有数据结构和基本操作，旧 `SplitTreeOcaml.ml` 未接入。该贡献在冻结源码中不能成立。
- 原稿报告 24 个 benchmark 全部成功、`vmach` 为 OK、成功率 100%。严格基础设施显示当前集合为 25 项，24 PASS，`vmach` 因 provenance/源程序 UB 问题失败。
- 原稿的 1.70× 来自旧计时流程，不能与当前严格、批量、交错、保留原始样本的结果直接并列。当前 Runtime-only 两次完整探索实验约为 12.82×；两轮均 `formal_results=false`。
- “safe Rust”只能解释为生成代码主要调用 safe API、显式 `unsafe` 集中在 trusted runtime/FFI/少数打印路径，而不是整个程序已获得 Rust 内存模型下的机器检查安全证明。
- CompCert 自身的 C→assembly 语义保持定理不覆盖新加入的 Clight→Rustlight→打印 Rust 路径。

## 3. 核心翻译的形式化状态

### 3.1 `clight2rustlight/Clight2Rustlight.v`

该文件定义了：

- `to_rusttype` 等类型映射；
- pointer origin、变量/临时量环境与翻译 monad；
- `cexpr_to_place`、`cexpr_to_pexpr`；
- `transl_stmt`、`transl_function`、`transl_fundef`、`transl_program`；
- 不支持语句的显式错误路径。

它包含 `fresh_atom`、`malloc_id`、`free_id` 等 `Parameter`。文件中没有针对上述翻译函数的 `Theorem` 或 `Lemma`，也没有源/目标状态关系、trace relation、forward/backward simulation 或 memory injection 证明。故它提供的是可提取/可执行的形式化定义，而非经过证明的编译 pass。

### 3.2 `rustfrontend/Rustlight.v`

该文件主要定义 Rustlight 语法、place/path、prefix、ownership 辅助关系和相应代数性质。可核实的 lemma 包括 `unary_operation_eq`、`binary_operation_eq`、`pexpr_place_eq`、`place_eq`、`paths_contain_trans`、`is_prefix_trans` 等。

审计发现至少以下未完成证明：

| 定义/引理 | 行附近 | 状态 | 范围 |
|---|---:|---|---|
| `local_of_paths_of_place` | 632 | `Admitted` | place/path 辅助性质 |
| `is_prefix_valid_owner`（前一组定义） | 716 | `Admitted` | ownership prefix 辅助性质 |
| `in_parent_paths_is_prefix` | 1027 | `Admitted` | parent path 与 prefix 的联系 |

文件后半存在同名或相关 lemma 的另一组实现，但不能据此自动消除前述常量对使用者的公理依赖；需要 `Print Assumptions` 或依赖图才能确认具体 theorem 是否依赖 admitted 常量。本轮未建立该依赖图。

### 3.3 `rustfrontend/Rusttypes.v`

该文件定义 Rustlight 类型、布局、composite environment、链接和 calling convention，并证明大量通用布局/链接性质，例如：

- `alignof_pos`、`sizeof_pos`；
- `field_offset_in_range`、`field_offset_no_overlap`、`field_offset_aligned`；
- `build_composite_env_consistent`、`build_composite_env_charact`；
- `link_build_composite_env`、`link_match_program`。

`alignof_stable`（约 1579 行）为 `Admitted`。这些 lemma 是 Rustlight 类型与布局基础设施的局部性质，不陈述 Clight2Rustlight 翻译的行为保持，也不覆盖 Runtime 或打印器。

### 3.4 相关 Rust frontend 证明文件

仓库还含 Rust→Clight 或 Rust IR 相关语义/证明基础设施，例如 `RustIRsem.v`、`Clightgenspec.v`、`MoveCheckingDomain.v`。它们不能反向当作 Clight→Rustlight 的证明。

对目录作机械扫描（仅统计行首的 `Admitted.`、`Axiom`/`Conjecture` 和 `Parameter`，不等同于逻辑依赖分析）得到：`clight2rustlight/` 的 3 个 `.v` 文件含 0 个 `Admitted`、0 个显式 `Axiom`/`Conjecture`、6 个 `Parameter`；`rustfrontend/` 的 29 个 `.v` 文件含 105 个 `Admitted`、59 个显式 `Axiom`/`Conjecture`、8 个 `Parameter`。105 个 admitted 分布于 `Clightgenproof.v`（11）、`Clightgenspec.v`（6）、`ElaborateDropProof.v`（1）、`InitAnalysis.v`（5）、`InitDomain.v`（1）、`MoveCheckingDomain.v`（5）、`MoveCheckingFootprint.v`（31）、`MoveCheckingSafe.v`（28）、`RustIRgenProof.v`（1）、`Rustlight.v`（3）、`Rustlightown.v`（1）、`Rusttypes.v`（1）和 `Rusttyping.v`（11）。这些文件大多属于更广的 Rust frontend；数量不能直接解释为 Clight2Rustlight 的“105 个证明缺口”，但足以否定“仓库无 admitted，因此完整验证”的推断。

具有代表性的未完成项包括：

- `Clightgenspec.v`：`alignof_match`、`sizeof_match`、`field_offset_rec_match`、`sizeof_struct_match_aux`、`sizeof_variant_match`、`transl_composites_meet_spec_aux` 为 `Admitted`；
- `MoveCheckingDomain.v`：`valid_owner_place_footprint`、`get_loc_footprint_map_progress`、`place_dominator_local`、`place_dominator_strict_prefix`、`sem_wt_subpath` 为 `Admitted`。

这些事实说明“仓库内存在大量证明”与“本项目的 C→Rust 路径已验证”是不同命题。

### 3.5 Split Tree

`clight2rustlight/SplitTree.v` 定义 node/tree/map、`empty`、插入和查询等操作，并声明 `Parameter print_tree`；没有 non-overlap、partition completeness、borrow soundness 或代码生成语义定理。`TranslationEnv.v` 维护 split tree/变量作用域，但未被当前核心翻译导入。故当前形式化程度是“数据结构定义”，不是“已证明 Split Tree 算法”。

## 4. 形式化证据总表

| 对象 | 位置 | 陈述/作用 | 状态 | 假设或缺口 | 覆盖 Runtime/打印器/优化 |
|---|---|---|---|---|---|
| `transl_program` | `Clight2Rustlight.v` | Clight program 到 Rustlight program 的计算定义 | 已定义，无正确性 theorem | `fresh_atom` 等参数；无 simulation relation | 否 |
| `transl_stmt` 等 | 同上 | 表达式、语句、函数翻译 | 已定义 | 支持子集外返回错误；无行为证明 | 否 |
| Rustlight AST/types | `Rustlight.v`, `Rusttypes.v` | 目标语法、类型、布局 | 已定义 | 不等同于完整 Rust 语义 | 否 |
| path/prefix lemma | `Rustlight.v` | ownership 辅助关系 | 部分证明 | 至少 3 个 `Admitted` | 否 |
| layout/composite lemma | `Rusttypes.v` | 类型布局与链接辅助性质 | 多数证明 | `alignof_stable` admitted | 否 |
| RustIR semantics | `RustIRsem.v` | 另一 Rust IR 的语义组件 | 已定义/有局部证明 | 未见与 `transl_program` 的连接 theorem | 否 |
| Rust→Clight spec/proof | `Clightgenspec.v` 等 | 另一方向的生成规格 | 部分证明 | 多个 admitted | 否 |
| Split tree | `SplitTree.v` | tree/map 基础数据结构 | 仅定义 | 无安全/语义 theorem，未接入 | 否 |
| `Ptr<T>` | `runtime/ptr.rs` | 执行时指针表示与检查 | 手写 Rust + tests | 内部 unsafe 未形式化 | 是，但非 Coq |
| Static-first | `StaticAccessAnalysis.ml` + printer | 保守 native array/read-only slice 决策 | 工程实现 + tests | 无 Coq theorem | 通过打印器实现 |
| struct-access | `PrintRustlight.ml` | scoped field mutation | 工程实现 + tests | 无显式形式化 decision/theorem | 依赖 Runtime |
| fused access | Runtime + printer | 合并立即派生指针访问 | 工程实现 + tests | 无等价性 theorem | 是 |

“是否已证明”只表示源文件中存在完成的 proof term；本轮没有对所有 theorem 执行 `Print Assumptions`，因此不能保证任何上层 theorem 不依赖其他公理。该项应标为 unknown，而不是默认“无假设”。

## 5. Runtime 语义与安全前置条件

### 5.1 `Ptr<T>` 表示

`runtime/ptr.rs` 的 `Ptr<T>` 保存 owner、元素偏移和可选长度。owner 分为：

- `Heap`：`Rc<RefCell<Box<[T]>>>` 及共享 borrow flag；
- `Borrowed`：`NonNull<T>`、长度及共享 borrow flag；
- `Erased`：`NonNull<u8>`、byte length、可选 `Rc<dyn Any>` keepalive 及共享 borrow flag；
- `Null`。

`offset` 使用 checked signed arithmetic；`load`/`store`、`with_ref`/`with_mut` 对实际索引、byte range、alignment 和动态 borrow 做检查。`cast` 按字节范围换算 typed view，保留可用的 keepalive 和 borrow state。one-past pointer 可以形成，但解引用被范围检查拒绝。

### 5.2 保证分层

| 层次 | 当前可以支持的保证 |
|---|---|
| Rust 类型系统 | native array/slice 的安全索引；safe API 调用处的类型检查；`Rc`/`RefCell` 的语言库不变量；closure 的词法借用 |
| Runtime 动态检查 | 已知范围内的 bounds/byte-range/alignment；checked offset；null 拒绝；共享 borrow flag 与 Heap `RefCell` 的运行时借用冲突 |
| 翻译器/调用者前置条件 | 裸地址真实有效；Borrowed 生命周期足够长；raw length 正确；存储已初始化且具有 `T` 的有效位模式；const 对象不经写接口；所有别名共享相容的 borrow identity；FFI 签名正确 |
| 尚未证明 | 所有生成程序不会触发 Rust UB；panic 与 C 行为的对应；任意 cast 的有效位模式；free/use-after-free 精确语义；多线程；printer 正确性；全部优化等价性 |

### 5.3 主要风险边界

- `Borrowed` 没有把来源 lifetime 编码到 `Ptr<T>` 类型，逃逸后可能悬垂；安全性依赖翻译器。
- `from_ref_const` 的底层表示可进入通用写 API；真正只读的保证依赖不生成写操作。
- `from_raw_parts`、callback trampoline 和 FFI 依赖外部指针、长度、对齐和初始化前置条件。
- `Erased` 的 typed reference 构造还依赖目标类型有效位模式；alignment/range 检查不是有效值证明。
- `usize::MAX` 的未知范围哨兵不能证明真实 allocation 上界。
- 从同一裸地址独立创建的 owner 可能不共享 borrow flag。
- pointer→integer→pointer 无法恢复 CompCert block identity；`vmach` 展示了这一已知限制。
- Runtime 内部和 `stdio.rs`/`callback.rs` 使用 `unsafe`。callback 全局槽、重入、panic 恢复和线程安全仍属于可信边界。

## 6. 三类新增优化的正确性边界

### 6.1 Static-first

翻译前，`driver/Driver.ml` 在 `-fstatic-direct` 下对 SimplExpr 后 Clight AST 运行 `StaticAccessAnalysis.analyze_program`；`PrintRustlight.ml` 消费 `Access Decision`。

`StaticDirect` 仅选择函数内固定长度 primitive array；`NativeReadOnlySlice` 要求参数只读、不逃逸、无不兼容调用点；pointer canonicalization 只追踪明确 allocation 和 checked constant element offset；Required Range 验证 `0 <= B+L` 且 `B+U <= N`。任一未知点导致 allocation/function 级 Runtime fallback。

证据是结构化 decision、针对性正负测试、Rust borrow checker、六配置 24/25 回归和 sha3/almabench/siphash24 的实际生成代码。没有 Coq 定理，且不支持一般 CFG fixed point、符号范围、一般 mutable alias 或 pointer-integer round-trip。

论文建议表述：“a conservative OCaml analysis selects native representations only when explicit provenance, range and call-effect checks succeed; otherwise it retains the checked Runtime representation.”

### 6.2 Scoped struct-access

`-fstruct-access` 在打印阶段识别稳定 `Ptr` place 上的 primitive scalar field store，把整结构体 `load/modify/store` 改为 `with_mut` scoped mutation。RHS 先求值，随后建立 mutable borrow；不跨 statement 合并，不假定不同 C 指针无别名，复杂 place 完整回退。

该优化不改变 allocation representation，但改变了访问粒度。其证据来自求值顺序代码审计、alias/副作用测试、Runtime scoped borrow 测试和 24/25 回归；没有形式化 observational-equivalence theorem。论文不能推广为“一般结构体所有权恢复”。

### 6.3 Fused Checked Access

`-ffused-ptr-access` 为稳定局部 Runtime `Ptr`、一次纯 scalar delta、立即 load/store 的结构化表达式生成 `load_at`/`store_at_with`。它消除临时派生 `Ptr` 及 owner clone/drop，但复用原有 checked arithmetic、bounds、byte range、alignment 和 dynamic borrow 路径。

关键前置条件包括：base/delta 单次求值；不保存或传递派生 pointer；无 pointer cast/integer round-trip；Oadd 的 unsigned 解释与旧路径一致；store 仅处理 primitive `Copy` 值；offset 失败发生在 RHS 之前，而最终 store 检查发生在 RHS 之后。复杂 base、多层派生、cast-tainted local 和聚合 store 回退。

证据是 Runtime 单元测试、C/Rust 集成测试、六配置 24/25 回归、两轮完整探索消融。它没有增加生成代码中的 `unsafe`，但调用的是已有 unsafe Runtime；没有 Coq 等价性证明。

## 7. 当前可以与不可以提出的正确性主张

可以：

- 核心翻译函数由 Rocq 数据类型和函数定义；
- 对受支持程序，工具显式区分翻译/编译/运行失败并执行 byte-exact stdout 与 exit-code 比较；
- 所测 25 项中 24 项在六配置下对给定输入行为一致；
- 三类优化均默认关闭、有保守 fallback，并在现有测试中没有降低通过数；
- fused access 保留已列出的 Runtime 检查路径。

不可以：

- 完整 Clight→Rust 语义保持已经证明；
- 所有定义良好 Clight 程序都能翻译；
- 所有生成 Rust 在 Rust 内存模型下无 UB；
- 动态 panic 精确模拟所有 C UB 或定义良好行为；
- Rustlight→Rust 打印器正确；
- Split Tree 已实现或已证明；
- 24/25 测试、rustc 接受或 bootstrap CI 构成形式化证明。

## 8. 最值得补充的理论工作

优先级最高的不是立刻证明完整 C→Rust，而是建立并证明一个可封闭的小定理：对 fused checked load（随后扩展到 primitive `Copy` store），在满足稳定 base、纯 delta、无逃逸以及 Runtime owner invariant 的条件下，旧路径 `clone().offset(delta).load/store` 与新路径 `load_at/store_at_with` 具有相同返回值/存储结果和相同拒绝阶段。

理由：该优化贡献了最大的跨 benchmark 性能收益；其状态空间和 API 边界明显小于全翻译模拟；可以迫使论文明确 Runtime invariant、panic/副作用可观察模型和 owner 分类。完成后可把“代码审计支持”升级为一个真实的 refinement/equivalence 结果，而不虚称全系统验证。
