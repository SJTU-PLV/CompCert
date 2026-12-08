# TASE 2026 到 SCP 扩展贡献矩阵

> P0-3O 内容继承说明：期刊稿保留会议版的 Clight→Rustlight、place/value
> 区分、四层翻译组织和 Runtime-first 动机，并用当前源码重新核对。新架构图
> 是对会议版流水线的实质性改绘；Static-first、Required Range、Access
> Decision、scoped struct access、fused access、局部 Coq refinement 和严格消融
> 仍明确标为期刊新增。旧 Split Tree、100% PASS、旧 API 示例和 1.70× 表格未被
> 作为当前实现或当前实验复用。详见 `scp-tase-content-reuse-audit.md`。

基线：TASE 稿件 `paper/clight2rustlight/main_final.tex`；SCP 实现基线 `381a7233bdf0543752e3803dd115d88094c6bdde` / `scp-fused-ablation-v1`。

## 1. 原会议版贡献的重新界定

会议稿的可保留核心是：以 Clight 为输入、在 Rocq 中定义 Clight→Rustlight 翻译、用 `Ptr<T>` Runtime 承接 C pointer arithmetic/alias，并生成可执行 Rust。会议稿没有语义保持证明，且其 Split Tree 已实现、100% 成功率和 1.70× 性能表述与冻结源码/严格实验不一致。SCP 版不应简单追加新实验，而应同时完成：

1. 修正会议版实现边界；
2. 明确 trusted computing base 和 correctness boundary；
3. 将新的 hybrid representation planning 与 checked access fusion 作为可复现增量；
4. 用严格的失败分类和六配置消融替代旧的宽松结论。

## 2. 贡献矩阵

| 技术或结论 | TASE 2026 已有 | SCP 新增 | 形式化程度 | 实验证据 | 论文建议定位 |
|---|---|---|---|---|---|
| Clight→Rustlight | Rocq 中定义核心翻译，会议稿已有 | 修正支持子集、失败路径和可信边界的描述 | 计算定义；无 simulation theorem | 25 项均翻译并 rustc 编译 | 基础系统，非新理论贡献 |
| Rustlight/types | 使用既有 Rustlight AST/类型 | 完整披露 admitted 与未连接证明 | 局部 lemma，存在 admitted | 构建可用 | 形式化基础，不宣称端到端验证 |
| `Ptr<T>` Runtime | 核心会议版贡献 | owner/cast/provenance/unsafe 边界审计，修复跨类型长度等工程问题 | 手写 Rust；无 Runtime soundness proof | Runtime tests；24/25 | 会议贡献的加固与精确定义 |
| Split Tree | 会议稿声称 improved Split Tree 已组合 | 实际审计表明未接入；StaticSplit 真实命中 0 | 只有数据结构，无安全定理 | 独立可行性审计 | 纠正为未实现/未来工作，不能列既有贡献 |
| 严格 benchmark verification | 旧脚本/宽松输出与翻译状态 | byte-exact stdout、exit code、stage status、timeout、CSV/JSON、隔离目录 | 非形式化 | 单元测试；完整可追溯结果 | SCP 实验方法贡献/基础设施 |
| StaticDirect | 无 | 固定 primitive local array 的 native access | 保守 OCaml 分析，无 Coq theorem | sha3 命中；24/25 | hybrid static-first 的第一层 |
| NativeReadOnlySlice | 无 | 跨函数只读 slice、call effects、统一调用点表示 | 无 Coq theorem | almabench、siphash24 命中；回归测试 | static-first 的跨函数扩展 |
| pointer canonicalization | 无 | known base + checked constant element offset | 无 Coq theorem | 正负/fallback tests | range/provenance 证据组件 |
| Required Range | 无 | `[L,U)` 与 caller `(N,B)` 检查 | 数学条件明确，未机器证明 | 边界测试；真实命中保持 | correctness-oriented static evidence |
| Access Decision | 无 | allocation/function/occurrence 决策供打印器消费 | 工程接口，不是证明对象 | identity/fallback tests | 防止分析/代码生成分歧的工程贡献 |
| Scoped struct-access | 无 | primitive field 的 scoped `with_mut` 更新 | 代码审计，无 Coq theorem | nbody 等命中；六配置 24/25 | 局部访问优化，避免称 ownership recovery |
| Fused Checked Access | 无 | `load_at`/`store_at_with`，保留检查并消除临时 owner clone | 最强为审计+测试；无 refinement theorem | 542 静态命中；两轮完整消融 | SCP 最有竞争力的性能/系统贡献 |
| 严格正确性结果 | 会议稿称 24/24、100% | 25 项中 24 PASS，vmach 明确失败 | 测试证据 | 六配置一致 | 可信失败报告，不是一般 correctness proof |
| 六配置消融 | 无 | Runtime/static/struct/combined/fused/combined+fused | 统计证据 | 两轮 full-scale exploratory | 支持优化因果归因；需披露非正式环境 |
| 性能改进 | 旧报告 1.70× | Runtime-only 约 12.82×；combined+fused 约 8.18–8.28×，减少约 35–36% | 非形式化 | 两次独立完整探索复测 | 可报告可复现方向/效应；不可称受控正式最终值 |
| provenance 限制 | 未作为确定失败突出 | vmach pointer/integer round-trip 丢失 allocation identity，且源含 UB | 根因分析，无完整模型 | 可重现 Runtime failure | Limitations 的关键案例 |
| 安全性表述 | “safe Rust”较强 | 区分 Rust 类型保证、动态检查和 translator preconditions | 明确 TCB | tests + audit | 必须收窄，避免过度声明 |

## 3. 与 Scylla / Split Tree 的区别

本地参考为 `refer/2412.15042v1.pdf`。该工作（Scylla）采用 slice-first/type-directed 路线：优先把 C pointer 表示为 slice，以 Split Trees 和 `split_at_mut` 管理可写的不重叠区域，并配合符号比较、mutability analysis 及必要的源程序改写/标注。其适用范围是结构化、可分析的 C 子集；复杂 pointer-integer idiom、untagged union、不可证明别名等并非任意支持。

Clight2Rust 冻结版本的实际差异是：

| 维度 | Scylla | Clight2Rust SCP 基线 |
|---|---|---|
| 默认表示 | native slice/reference first | checked `Ptr<T>` Runtime first |
| 静态分析失败 | 拒绝、提示或要求重写/标注 | 保守回退到 Runtime（若 Runtime 模型支持） |
| 可写分区 | Split Trees / `split_at_mut` | 未实现完整 StaticSplit |
| 只读/简单数组 | slice-based | StaticDirect/NativeReadOnlySlice 有限选择 |
| 复杂 alias | 静态子集外受限 | 以动态 borrow/bounds 检查承接部分模式 |
| 性能路线 | 尽量 native/zero-cost | checked Runtime，再用 static-first/fusion 降开销 |
| 新的系统点 | — | 显式 Access Decision + Runtime fallback；不改变表示的 checked access fusion |
| 证明状态 | 论文中形式化其翻译子集 | 本项目尚无端到端 translation theorem |

Clight2Rust 的真实增量不是“改进了 Split Tree”，而是研究 Runtime-first 架构如何通过保守静态选择和语义受限的 checked fusion，在不扩大不安全代码和不取消动态检查的情况下恢复部分性能。该定位与 Scylla 互补，而不是声称覆盖更广或证明更强。

## 4. 新增内容是否足以构成 SCP 扩展

从工程和实证角度，增量是实质性的：严格实验基础设施、三层优化、六配置消融、独立复测、24/25 一致回归、明确 failure/TCB 边界，远超过简单增加若干 benchmark。

从理论角度，目前仍偏弱：Static-first、struct-access、fused access 都没有机器检查的 refinement theorem；原稿声称的 Split Tree 也必须撤回。若 SCP 审稿重点是形式化正确性，仅靠约 36% 的探索性性能改善不足以抵消 proof gap。

建议将论文定位为“formally specified core + checked hybrid runtime + evidence-guided semantics-preserving engineering optimizations”，并补充至少一个窄而可信的形式化结果。最优选择是 fused checked access 的 owner-parameterized refinement；次选是 Required Range 决策的 soundness（native slice access 不越出原 allocation）。

## 5. SCP 可支持的贡献陈述

建议贡献列表：

1. 对 Clight-to-Rustlight 的 Runtime-first 翻译及其真实 trusted boundary 进行精确化，并提供严格、阶段化、可追溯的行为验证基础设施。
2. 提出 allocation-level static-first 选择：在 provenance、range、escape 和 call effects 有证据时采用 native array/read-only slice，否则完整回退 checked Runtime。
3. 提出两个保持 Runtime 表示的局部优化：scoped struct field mutation 与 fused checked pointer access；后者消除派生 `Ptr`/owner clone，同时保留既有动态检查和失败顺序条件。
4. 通过六配置交错消融和独立完整复测展示各优化的互补性；在当前机器/输入上 combined+fused 相对 Runtime-only 的几何平均时间下降约 35–36%。
5. 公开报告 vmach/provenance、unsafe Runtime、printer、FFI、未知长度和未实现 StaticSplit 等限制。

必须附加限定：两轮均为 full-scale exploratory、`formal_results=false`；24/25 是所测输入结果；没有完整语义保持证明。

## 6. 不应写入的主张

- “我们实现并证明了改进的 Split Tree。”
- “Clight2Rust 对 CompCert Clight 完整且正确。”
- “所有生成程序都是完全 Safe Rust/没有 UB。”
- “CompCert 的证明自动覆盖我们的 Rust 后端。”
- “100% benchmark success”或隐藏 vmach。
- “1.70× 是当前严格测量结果。”
- “35–36% 是受控正式环境下的最终值。”
- “Scylla 可自动转换任意 C 的 95%”或本项目普遍优于 Scylla。
- “静态调用点计数证明动态热点占比。”

## 7. 投稿前证据缺口优先级

1. **理论**：fused checked access refinement theorem，或至少机器检查的核心模型。
2. **实验**：稳定环境下冻结 commit 的正式六配置复测，取得真实 `formal_results=true`；不能将当前探索数据改标签。
3. **实现—模型连接**：明确 Rustlight primitive 与 Runtime API/打印 Rust 的 correspondence；目前 printer 是 TCB。
4. **安全**：对 `Borrowed` lifetime、`from_ref_const` 写接口、Erased valid bit pattern、unknown range sentinel 建立契约或验证。
5. **外部有效性**：增加独立程序/输入或说明当前 CompCert microbenchmark 的代表性限制。
