# SCP 期刊扩展稿结构建议

目标是形成约 10–12 页正文的初稿骨架；最终长度、参考文献和附录配置应以 Science of Computer Programming 当期 author guidelines 为准。以下结构不直接生成论文正文，而给出每节的问题、证据和待补项。

## 0. 论文主线

最有竞争力的主线不是 Split Tree，而是：

> Runtime-first translation gives broad, checked execution support for difficult C pointer patterns; explicit static evidence and checked access fusion selectively remove representation and access overhead while retaining complete Runtime fallback.

这条主线包含两个层次：

1. **表示选择**：StaticDirect/NativeReadOnlySlice 在 allocation、provenance、range 和 call-effect 条件成立时选择 native Rust；否则保持 `Ptr<T>`。
2. **表示内优化**：scoped struct-access 和 fused checked access 不改 `Ptr<T>` 表示，在保留动态检查的条件下减少完整对象复制或临时派生 owner。

正确性主张必须始终分为 Rocq 定义、代码级安全论证、Runtime 动态检查、Rust 类型检查和 benchmark 差分证据五层。

## 1. Introduction（约 1 页）

**科学问题**：在 C pointer patterns 无法被保守静态分析完全恢复为 Rust borrow 时，如何避免“全部 raw pointer/unsafe”和“分析失败即拒绝”两极，并控制 checked Runtime 的性能成本？

**应展示**：Runtime-first、static-first selection、checked fusion 的三段图；24/25 与 35–36% 探索性消融的限定性摘要。

**源码/证据**：`Clight2Rustlight.v`、`runtime/ptr.rs`、`StaticAccessAnalysis.ml`、`PrintRustlight.ml`、六配置报告。

**相对会议版新增**：严格 correctness boundary、真实 Split Tree 状态、三类优化和消融。

**缺失**：至少一项优化的形式化 refinement；正式受控实验。

贡献列表建议严格使用贡献矩阵中的五项，不再声称 improved Split Tree。

## 2. Background and Motivation（约 1 页）

**科学问题**：Clight block/offset provenance、Rust aliasing discipline 与动态 Runtime 之间的语义张力是什么？

**内容**：

- Clight 与 CompCert proof boundary；
- Rustlight 是 target AST/形式化基础，不是本 pass 正确性 theorem；
- C pointer arithmetic/alias 示例；
- Runtime-only 热路径为何产生 owner clone、dynamic borrow、bounds/alignment 检查成本；
- Scylla slice-first/Split Trees 与本项目 Runtime-first 的路线差异。

**证据**：`Rustlight.v`、`Rusttypes.v`、`ptr.rs`、`refer/2412.15042v1.pdf`。

**避免**：把 CompCert C→assembly theorem转移到本路径；声称 Scylla 支持任意 C。

## 3. Baseline Clight-to-Rustlight Translation（约 1–1.25 页）

**科学问题**：受支持 Clight constructs 如何映射为 Rustlight 和 Runtime primitives？

**算法/代码**：`to_rusttype`、`cexpr_to_place`、`cexpr_to_pexpr`、`transl_stmt`、`transl_function`、`transl_program`；展示 pointer load/store/offset 的翻译片段。

**边界**：goto、复杂 lvalue/cast、标准库覆盖、初始化和 callback 特例；`fresh_atom` 等参数；打印器位于 Coq 外。

**会议版基础**：本节主要复述但必须纠错；把“formalized”限定为“defined in Rocq”。

**缺失**：source/target operational relation 与 simulation theorem。

## 4. Checked Pointer Runtime（约 1.25–1.5 页）

**科学问题**：怎样在 safe call surface 后维护 allocation identity、view range、liveness 和 dynamic borrow？

**算法/代码**：`PtrOwner::{Heap,Borrowed,Erased,Null}`；`Ptr { offset, len }`；`offset/load/store/cast/with_ref/with_mut`；one-past 与解引用的区分。

**保证表**：Rust type system、Runtime checks、translator preconditions、unproved properties四列。

**会议版新增深度**：byte-based cast length、Erased keepalive、borrow flag、known/unknown range 和 provenance failure 的真实分析。

**缺失**：unsafe implementation soundness、Borrowed lifetime、const-write、valid bit pattern、FFI contract。

## 5. Hybrid Static-first Representation Selection（约 1.5 页）

**科学问题**：哪些 allocation 能安全移出 Runtime 表示，同时保证分析失败时不产生 native/Runtime 混用？

**算法**：

- allocation-level classification；
- call effects；
- base+constant pointer canonicalization；
- `RequiredRange=[L,U)` 与 call-site `(N,B)` 条件；
- immutable `Access Decision`；
- whole-allocation/function fallback。

**代码**：`StaticAccessAnalysis.ml/.mli`、`Driver.ml`、printer decision consumption。

**示例**：sha3 `bc[5]`；almabench/siphash24 `&[T]`。只报告真实命中。

**新增**：完整属于 SCP；说明 StaticSplit 审计命中为零，未实现 Split Tree。

**缺失**：一般 CFG fixed point、符号 range、mutable slice、跨函数 mutable alias、decision soundness theorem。

## 6. Checked Runtime Optimizations（约 1.5 页）

### 6.1 Scoped struct access

展示 `load-copy/store` 与 `with_mut`；解释 RHS 在 borrow 前求值、primitive scalar field、stable place、不跨 statement 和 fallback。

### 6.2 Fused checked pointer access

展示：

```text
p.clone().offset(d).load(0)       -> p.load_at(d)
p.clone().offset(d).store(0, rhs) -> p.store_at_with(d, || rhs)
```

给出求值/失败顺序表：base、delta、offset check、RHS、final bounds/alignment/borrow、store；分别说明 Heap/Borrowed/Erased 复用的检查路径；说明 Oadd unsigned 语义修正和 primitive `Copy` store 限制。

**科学贡献**：保持表示和动态检查，仅融合派生 pointer 与最终访问。这是期刊版最强的新技术点。

**缺失**：机器检查的旧/新路径 refinement；panic/unwind/Drop 的完整观察模型。

## 7. Correctness Boundary and Validation（约 1–1.25 页）

**核心问题**：哪些是 theorem，哪些是检查，哪些只是测试证据？

建议用表格列：

- Rocq definitions；
- 已证明的局部 Rustlight/type lemmas及 admitted；
- 无 Clight→Rustlight simulation；
- printer/Runtime/FFI TCB；
- optimization preconditions；
- strict benchmark stages；
- `vmach` provenance + signed-left-shift UB。

**实验定义**：PASS 必须翻译 exit 0、Rust 产物、编译/运行成功、byte-exact stdout 和 exit code 一致；stderr 仅诊断。

**不能写**：24/25 证明语义保持或 memory safety。

如果完成理论补充，本节加入 fused access refinement theorem、前提与 proof architecture。

## 8. Evaluation（约 1.5–2 页）

### RQ1 Compatibility and tested behavior

25 项，六配置均 24 PASS / 1 vmach fail；展示失败状态而非百分比美化。

### RQ2 Baseline cost

说明 C `-O3` 与 Rust `-O` 是实际配置但非严格同等级；ccomp/Rosetta 只影响 translation timing；短程序含进程启动成本。

### RQ3 Optimization effects

六配置：Runtime-only、Static-first、Struct-access、Combined、Fused-only、Combined+Fused；同 block 七实现随机交错，5 warmups，30 samples，paired bootstrap。

可展示两次完整探索数据：Runtime-only 12.819/12.856×，Combined+Fused 8.275/8.181×，相对下降 35.44%/36.37%。明确两轮 `formal_results=false`，不可合并为 paired dataset。

### RQ4 Coverage and tradeoffs

真实 static-first 命中、fused 350 load + 192 store 静态点、struct-access 命中；强调静态点不是动态频次。报告回退、compile/translation overhead 和性能回退案例。

**缺失**：稳定环境 `formal_results=true` 的冻结版本实验；更广程序/多输入；profiler 仅能作为辅助证据。

## 9. Related Work（约 0.75–1 页）

分组：unsafe transpilation（C2Rust）、post-hoc ownership recovery、formalized/slice-first translation（Scylla）、dynamic checked representations、LLM translation。

与 Scylla 的核心比较应围绕 representation policy 和 fallback，而非覆盖率竞赛。明确 Split Trees 尚未接入本项目。

## 10. Limitations and Threats to Validity（约 0.75 页）

- 无端到端 proof；admitted/TCB；
- Runtime unsafe、Borrowed lifetime、unknown range、const-write、valid bit pattern；
- provenance/pointer-integer round trip；
- concurrency、callback/FFI/libc；
- unsupported Clight constructs；
- benchmark/input 规模、启动/IO、Apple M4 与 Rosetta；
- 两轮性能均 exploratory；
- static-first 覆盖有限、StaticSplit 未实现。

将限制写成设计边界和未来验证任务，不把 Runtime panic 一律称为 C UB mitigation 的正确模拟。

## 11. Conclusion（约 0.4 页）

总结 Runtime-first + evidence-driven static representation + checked fusion 的系统结果。重申：当前贡献是可执行、保守 fallback、严格实证和清楚可信边界，不是完整 verified translator。

## 12. 附录/Artifact 建议

- 定理/`Admitted`/TCB 清单；
- Access Decision 和 Required Range 规则；
- fused access 求值顺序与 owner 对照；
- 24 项完整结果表和 raw-data 路径；
- commit/tag/checksum、执行命令；
- vmach 根因；
- 回归测试列表。

## 13. 推荐写作顺序

第一节应先写 **“Checked Pointer Runtime”**，而不是 Introduction。它是会议版与所有新增优化共用的语义中心，先写清 owner、range、borrow、unsafe 和前置条件，才能准确写 Static-first 和 fused equivalence，也能防止 Introduction 再次过度承诺。

随后依次写 “Checked Runtime Optimizations” 和 “Correctness Boundary and Validation”；这三节稳定后再反向写 Introduction/Abstract。Evaluation 最后填入受控正式实验或明确保留 exploratory 标签。
