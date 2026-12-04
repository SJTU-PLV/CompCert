# Clight2Rust SCP 扩展稿导师审阅说明

## 论文信息

英文题目暂定为：**Hybrid Static Selection and Checked Runtime Access Fusion for Lightweight C-to-Rust Translation**。

TASE 会议版的核心工作是：以 CompCert Clight 为输入，定义 Clight→Rustlight 的轻量翻译框架，并通过 `Ptr<T>` Runtime 支持难以直接映射到 Rust 所有权系统的 C 指针程序。会议版提供了形式化中间语言、翻译实现与初步实验，但不应被表述为已证明整个编译器端到端语义保持。

## SCP 版本的主要新增内容

1. **严格实验基础设施。** 修复 benchmark 的返回码、stdout、输出文件及错误分类；明确 24 个受 Git 跟踪的顶层程序中 23 个通过，`vmach` 因 pointer/integer provenance 丢失而失败。
2. **混合 Static-first 路径。** 对可保守证明的局部数组与跨函数只读访问生成原生数组/只读 slice；Required Range、pointer canonicalization 与 Access Decision 负责整 allocation 回退。真实命中包括 `sha3`、`almabench` 和 `siphash24`。
3. **受控的局部访问优化。** Scoped struct-access 避免结构体字段更新时的整对象复制；Fused Checked Access 合并派生指针临时对象与最终访问，同时保留 bounds、alignment、byte-range 和动态借用检查。
4. **正确性边界与机器检查证据。** 独立 Coq 模型证明支持范围内 fused load/store 的抽象 refinement；另有可观察 closure capture 反例、CaptureSilent 条件定理和 Rustlight AST-level eligibility 定理。真实 Runtime、OCaml printer 与抽象模型的完整 correspondence 仍是明确的 proof obligation。
5. **完整消融。** 三轮 full-scale exploratory 实验在共同 23 项性能 cohort 上，Combined+Fused 相对 Runtime-only 的几何平均执行时间分别降低 36.7368%、37.5923% 和 37.4786%。三轮均为 `formal_results=false`，论文不会将其描述为严格受控正式实验。

## 需要导师重点确认的三个问题

1. 以“Runtime-first + 保守 Static-first fallback + checked access fusion”为期刊技术主线，相对会议版的增量是否足够集中、清晰？
2. 当前形式化边界是否表述得足够诚实：证明覆盖抽象模型与 AST eligibility，但不覆盖端到端翻译器和真实 Rust Runtime？是否需要在投稿前再补一个更强的 correspondence lemma？
3. 三轮一致但未受严格环境控制的探索性全量实验，是否足以支撑 SCP 的性能结论；若不足，是否值得补一次受控复测？

## 当前已知限制与下一步

- `vmach` 不在当前受支持的定义良好子集内；不计划为单个 benchmark 扩大 provenance 模型。
- StaticSplit 仅完成可行性审计，未作为已实现贡献。
- 论文目前约 20 页，使用技术草稿 `article` 模板；需核对 SCP 最新模板和页数要求。
- 导师审阅后应优先完成：贡献主线收敛、模板迁移、措辞核验，以及是否进行受控性能复测的决定。

## 邮件正文草稿

老师您好，

Clight2Rust 的 SCP 扩展稿和可复现研究包已经整理出第一版。相比 TASE 会议版，新增内容主要包括保守的 Static-first 翻译、结构体字段 scoped access、保留 Runtime 检查的 Fused Checked Access，以及对应的消融实验和受限 Coq refinement 证明。当前 24 个受跟踪 benchmark 中 23 个端到端通过，`vmach` 的 provenance 限制已明确记录。三轮共同 23 项的完整探索性实验中，组合优化相对 Runtime-only 的几何平均执行时间降低约 36.7%–37.6%，但实验均明确标记为非严格受控。论文也明确说明 Coq 证明覆盖的是抽象模型和 AST-level eligibility，而不是整个真实 Rust Runtime 或端到端语义保持。

想请您重点帮忙审阅三点：期刊版技术增量是否足够集中；形式化正确性边界的表述是否合适；以及投稿前是否有必要再补一次严格受控的性能实验。论文 PDF、artifact manifest、复现说明和证据清单均已放在仓库中。

谢谢老师！
