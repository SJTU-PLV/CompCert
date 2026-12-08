# Clight2Rust SCP 扩展稿导师审阅说明

**英文题目：** *Hybrid Static Selection and Checked Runtime Access Fusion for Lightweight C-to-Rust Translation*

## 研究问题与期刊增量

本工作研究：当 C 指针无法可靠映射为 Rust 原生引用时，如何在保留保守 Runtime fallback 的同时，恢复一部分原生 Rust 表示和执行效率。

TASE 2026 会议版 *Clight2Rust: Translating a Subset of C into Safe Rust with a Small Trusted Runtime* 已包含 Clight→Rustlight 翻译和 `Ptr<T>` Runtime。SCP 版本新增：

1. **Static-first translation：** 只有在 provenance、escape、call effect 和 Required Range 均可证明时，才将整个 allocation 表示为原生数组或只读 slice；否则完整回退到 Runtime。
2. **Checked Runtime optimizations：** scoped struct-access 避免字段更新时复制整个结构体；Fused Checked Access 消除临时派生 `Ptr`，但保留 checked arithmetic、bounds、byte-range、alignment 与动态借用检查。
3. 严格 benchmark 判定、显式 cohort 门禁、六配置消融、三轮独立复测，以及 CaptureSilent closure 授权审计。

## 正确性与性能证据

- Git 跟踪的 24 个顶层程序中，六种 Rust 配置均为 **23 PASS + 1 个 `vmach` 已知失败**。失败涉及 pointer/integer round-trip provenance；测试通过只表示固定输入上的行为一致。
- 独立 Coq 模型证明支持范围内 fused load/store refinement，并给出 closure capture 不静默时的反例和 CaptureSilent 条件定理。它**没有**证明完整 OCaml printer、真实 Rust Runtime 或端到端 Clight→Rust 语义保持。
- 三轮共同 23 项、完整规模但非严格受控的探索性实验中，Combined+Fused 仍为 C 时间的 **8.881--9.020 倍**；相对当前 Runtime-only Rust 基线的几何平均执行时间分别降低 **36.7368%、37.5923%、37.4786%**。全部 manifest 均为 `formal_results=false`。会议版报告的 1.70 倍使用不同且不能完整恢复的协议和 Runtime 版本，不能作为直接对照。

## 请导师重点确认

1. “Runtime-first + 保守 Static-first + checked access fusion”是否构成足够集中且区别于会议版的期刊主线？
2. 当前形式化边界是否表述得足够准确，是否还需要补充更强的实现 correspondence 才适合投稿？
3. 三轮一致但非严格受控的性能证据是否足够，还是投稿前必须补一次受控复测？

## 投稿前事项

论文已迁移到 Elsevier `elsarticle`，当前导师审阅版为 33 页并可稳定编译；扁平 LaTeX 源码包也已在独立目录验证。经费、CRediT、利益冲突和 AI 辅助使用声明已经依据作者提供的事实正式填写。投稿前仍需全体作者批准最终稿及投稿行为，核对会议论文最终 DOI/页码，并为 Artifact 建立永久 URL；这些事项保留在独立的作者确认清单中，不再作为 PDF 内部提示。

## 邮件正文草稿

老师您好，Clight2Rust 的 SCP 扩展稿和可复现 Artifact 已整理完成。期刊版在会议版 Clight→Rustlight 与 `Ptr<T>` Runtime 基础上，新增 Static-first、结构体 scoped access、Fused Checked Access、受限 Coq refinement，以及三轮六配置消融。当前 24 个受跟踪程序中 23 个通过；共同 23 项探索性实验的组合优化收益为 36.7%–37.6%。论文明确披露尚无端到端语义保持证明，三轮性能数据也不是严格受控实验。想请您重点审阅技术增量是否足够集中、形式化边界是否合适，以及投稿前是否需要再补一次受控复测。谢谢老师！
