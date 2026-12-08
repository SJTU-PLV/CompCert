# Clight2Rust SCP 导师交接说明

论文题目为 **Hybrid Static Selection and Checked Runtime Access Fusion for
Lightweight C-to-Rust Translation**。本目录提供拟投稿 PDF、扁平 LaTeX
源码、Cover Letter、Highlights、Artifact Guide 和投稿清单。

公开 `c2rust-light` 当前指向 `2ac7e7b9…`，已包含编译器、Runtime、Coq
局部证明、测试和实验脚本。三轮性能实验对应的历史实现是
`381a7233…`；两者关系已在 Artifact Guide 中解释，不能把后续证明材料
说成历史实验当时已存在。原始性能档案约 252 MB，仍在本地保存并有
SHA-256 索引，尚无永久 DOI。

论文的实证口径是：Git 跟踪 24 个程序，23 个与 C 严格一致，`vmach`
因 provenance 问题失败；共同性能 cohort 为 23 项。三轮完整规模探索性
消融中 Combined+Fused 相对 Runtime-only 降低 36.7368%–37.5923%，相对
C 的 slowdown 为 8.881×–9.020×。三轮均保持 `formal_results=false`。

Coq 结果仅证明受限抽象模型和 AST eligibility 下的条件式局部 refinement，
不是端到端翻译正确性定理，也没有验证完整 Rust Runtime 或 OCaml printer。

请导师重点确认：

1. 会议版到期刊版的技术增量与局部证明边界是否表述充分；
2. 探索性性能证据能否作为本稿主要实验，还是需要在审稿意见后补受控复测；
3. TASE 架构图改绘的版权/许可处理，以及约 252 MB 原始数据的补充材料或
   永久归档方式。

正式点击投稿前仍需全体作者批准最终文件并确认未一稿多投。

