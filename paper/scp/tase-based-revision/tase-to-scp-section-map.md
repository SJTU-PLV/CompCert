# TASE→SCP 章节映射

| TASE 内容 | TASE 源位置 | 新 SCP 位置 | 处理 |
|---|---|---|---|
| Abstract / Introduction | `main_final.tex:98--203` | `main.tex`, `sec-introduction.tex` | 以系统为主体重写；会议贡献与期刊增量分开 |
| Background / syntax | `205--292` | `sec-background.tex` | 保留 Clight、Rustlight 语法和语义差异 |
| Type translation | `294--327` | `sec-translation.tex` §Type translation | 保留并按当前 Rustlight 类型校正 |
| Unified pointer representation | `329--470` | `sec-runtime.tex` | 保留 `(b,delta)`/`Ptr<T>` 主线，按 Heap/Borrowed/Erased 修订 |
| Motivation/example | `472--529` | `sec-overview.tex` §A running pointer example | 三个 listing 的说明角色完整保留 |
| Pointer corner cases | `531--695` | `sec-runtime.tex` §Critical pointer cases / casts | alias、offset、lifetime、cast 案例完整保留 |
| End-to-end pipeline | `697--783` | `sec-overview.tex` | 保留主链，扩展模块置于从属位置 |
| Expression algorithm | `785--836` | `sec-translation.tex` §Expression translation | 保留 `transl_expr` 解释性伪代码 |
| Statement/function/program translation | `838--857` 及相关说明 | `sec-translation.tex` 后三小节 | 展开为四级完整结构 |
| Evaluation | `859--932` | `sec-evaluation-source.tex` | 保留评价问题，替换不可复核旧数据 |
| Related Work | `934--988` | `sec-related-work-source.tex` | 保留比较轴，加入直接相关新工作 |
| Limitations / Conclusion | `990--1045` | `sec-limitations-source.tex`, `sec-conclusion.tex` | 更新真实 proof/runtime/provenance 边界 |
| — | — | `sec-static-first-source.tex` | 期刊新增：保守 native representation selection |
| — | — | `sec-checked-optimizations-source.tex` | 期刊新增：scoped/fused checked access |
| — | — | `sec-refinement-boundary-source.tex` | 期刊新增：capture-aware 局部 refinement |

新稿的章节顺序刻意让翻译与 Runtime 占据前五个技术章节；新增优化只在系统基础完成后出现。
