# TASE 内容继承报告

本报告以 `paper/clight2rustlight/main_final.tex` 的实际有效 LaTeX 环境为准，比较新稿 `paper/scp/tase-based-revision/`。注释掉的环境不计入正式内容：原文件中共有 18 个 `lstlisting` 起始标记，其中 4 个位于 `%%` 注释中；共有 2 个 `algorithm` 起始标记，其中 1 个被注释。因此原 TASE 正式内容为 2 张图、14 个有效 listing、1 个算法和 1 张实验表。

## 1. 定量保留情况

| 内容 | TASE 有效数量 | 新 SCP 数量 | 继承情况 |
|---|---:|---:|---|
| 正式 figure | 2 | 5 | 2/2 的技术角色均保留；另增性能图、可信边界图和静态范围决策图 |
| 有效 code listing | 14 | 17 | 14/14 的技术角色均保留；另增 3 个 checked-access listing |
| algorithm/pseudocode | 1 | 1 | `transl_expr` 的分支结构与说明功能保留 |
| 实验表 | 1 | 多张分层表 | 展示逻辑保留，旧数值被可复核的 24 项正确性/23 项性能数据替换 |
| Clight/Rustlight 语法 | 2 组 listing | 2 组 listing | 保留，并用当前 AST 名称校正说明 |
| 翻译层次 | 表达式、语句、函数、程序 | 四级齐全 | 完整保留为独立小节 |

## 2. 原图逐项继承

1. **C 指针到 `Ptr<T>` 的映射图**（TASE `main_final.tex:339--384`）：在新稿 `sec-runtime.tex` 中保留 allocation identity、base/offset 和 Runtime 访问关系；根据当前 `Heap`、`Borrowed`、`Erased` owner 与 byte-range 语义重绘并修正文案。
2. **端到端转换流程图**（TASE `main_final.tex:711--763`）：在新稿 `sec-overview.tex` 中保留 C→Clight→Rustlight→Rust→Executable 主链和 Runtime 链接关系；新增的 Static-first、scoped access、fused access 被置于从属的 journal extensions 区域，而不是替代主链。

两图均引用会议论文，并应在最终出版前由作者确认改编图的许可/署名方式。没有删除任何正式 TASE 图。

## 3. 原 listing 逐项继承

| TASE 位置/作用 | 新稿位置 | 处理 |
|---|---|---|
| Clight expression syntax (`247--264`) | `sec-background.tex` | 保留核心构造 |
| Rustlight expression/place syntax (`269--286`) | `sec-background.tex` | 保留核心构造 |
| dynamic-offset C example (`480--494`) | `sec-overview.tex` | 保留 |
| static translation impasse (`497--512`) | `sec-overview.tex` | 保留其说明作用，但明确为 schematic，避免把它冒充外部工具的字面输出 |
| Runtime-backed Rust (`515--528`) | `sec-overview.tex` | 保留并更新为当前 `Ptr` API 形态 |
| mutable-alias C (`541--546`) | `sec-runtime.tex` | 保留 |
| incorrect deep-copy Rust (`550--556`) | `sec-runtime.tex` | 保留反例作用 |
| `Ptr` alias-preserving Rust (`560--566`) | `sec-runtime.tex` | 保留并修订 API |
| pointer-arithmetic C (`571--578`) | `sec-runtime.tex` | 保留 |
| `Ptr::offset` Rust (`582--588`) | `sec-runtime.tex` | 保留 |
| lifetime C (`593--601`) | `sec-runtime.tex` | 保留 |
| rejected borrowed-reference Rust (`605--611`) | `sec-runtime.tex` | 保留 |
| Runtime lifetime Rust (`615--622`) | `sec-runtime.tex` | 保留并补充 borrowed lifetime obligation |
| array/cast sketch (`689--695`) | `sec-runtime.tex` | 保留其转换作用，但依据当前 Erased owner、长度换算和对齐检查修订 |

原文件另有 4 个被注释的重复 listing（`401`、`627`、`645`、`664` 附近），它们不是正式 TASE 内容，未作为“被删除的正式 listing”计算。

## 4. 算法、语法和数学定义

- TASE 唯一有效算法 `transl_expr`（`786--836`）在 `sec-translation.tex` 中保留为解释性伪代码，覆盖常量、变量、取址、解引用、二元运算和调用边界。
- 保留 Clight/Rustlight 的核心语法 listing，以及 TASE 使用的指针抽象 `(b, delta)`、类型映射和 `Ptr<T>` 表示关系。
- 保留表达式、语句、函数、程序四级翻译结构，并分别说明其 Rocq 定义与 OCaml printer/Runtime 的边界。
- 新稿没有把“Rocq 中定义的可执行翻译函数”写成语义保持定理；端到端 simulation 仍明确列为未证明义务。

原文件中被注释的 unified-pointer listing 和 Split Tree algorithm（`401`、`433` 附近）未作为正式内容继承。旧 `SplitTreeOcaml.ml` 未接入真实翻译流程，因而新稿只把 StaticSplit 作为未实现方向。

## 5. Ptr Runtime 与工具链

新稿保留并扩充了原文的核心论述：CompCert 前端产生 Clight，Rocq 翻译产生 Rustlight，OCaml printer 输出 Rust，生成程序链接 checked Runtime。`Ptr<T>` 仍是默认兼容路径。新稿进一步按当前实现区分 `Heap`、`Borrowed`、`Erased`，说明 allocation identity、element offset、length/byte range、alignment、dynamic borrow、keepalive 和 cast 前置条件。

## 6. 修订或未直接沿用的内容

1. **旧 Split Tree 叙述**：原稿把它写得接近已实现主机制；实际 legacy OCaml prototype 未接入，故新稿删除该实现主张，只保留相关工作和 future-work 定位。
2. **旧 Runtime 细节**：owner、length、cast 和借用描述按 `runtime/ptr.rs` 的现状修正，避免继承已过时表示。
3. **旧正确性结论**：原稿的全通过/100% 表述被 24 个受跟踪程序、23 PASS、1 个 `vmach` provenance 失败替换。
4. **旧性能数值**：TASE 的 1.70x 与当前协议、源码和统计不可同口径重建，故不进入当前结果表。新稿保留“翻译能力、可编译性、行为一致性、Runtime 成本”的评价问题，但采用三轮共同 23 项 cohort 的数据。
5. **旧宽泛安全/验证措辞**：改为 Rust 类型系统保证、Runtime 动态检查、编译器前置条件和未证明义务的分层陈述。
6. **旧实验表的具体数值**：未保留；原因不是删减主体，而是其统计口径不可与当前 artifact 对齐。程序级结果和消融表使用可追溯数据重建。

没有删除任何有效正式 figure、listing 或 algorithm。未直接沿用的主要是错误、过时或无法复核的结论与数值。

## 7. 期刊新增内容的插入位置

- Static-first 表示选择：位于完整翻译和 Runtime 章节之后，作为 Runtime-first 架构上的保守增强。
- Scoped structure-field access 与 Fused Checked Access：位于 checked Runtime optimizations 章节，先说明原访问路径，再说明局部改写。
- closure capture 反例、CaptureSilent 与局部 Coq refinement：位于 correctness/refinement 章节，并明确只覆盖抽象模型与受限 eligibility。
- 严格正确性、六配置消融、三轮探索性复测、Static-first coverage 和 profiling：位于 Evaluation，分层报告证据。

## 8. 总体结论

新稿首先介绍 Clight2Rust 的问题、Clight/Rustlight 定义、完整四级翻译和 `Ptr<T>` Runtime，之后才引入期刊优化与局部证明。原 TASE 的系统主体、所有有效技术图、listing 角色和算法均已恢复。期刊扩展不再被叙述为一套与原系统平行的新框架。

## 9. 参考文献继承

按 `main_final.tex` 的实际 `\cite{...}` 使用统计，TASE 正文共有 25 个唯一引用键。新稿已逐键覆盖这 25 个引用；缺失于现有 SCP bibliography 的会议引用被单独保存在 `tase-based-revision/tase-additional-references.bib`，并在 Introduction 或 Related Work 的对应技术语境中引用。新稿另保留期刊扩展直接需要的文献，因此总引用集合大于会议稿，而不是用新文献替换会议稿文献。
