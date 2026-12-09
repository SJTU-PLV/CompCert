# 导师审阅一页说明：TASE 主体恢复与投稿合规

本轮按照“以 TASE 原论文为技术主干”的意见重新组织了 SCP 稿件。新稿不再以 Fused Checked Access 作为全文起点，而是依次说明 C→Clight→Rustlight→Rust 的完整链路、Rocq 中定义的四级翻译、Rustlight IR 和 `Ptr<T>` checked Runtime。原 TASE 的两张正式图、14 个有效代码 listing 的技术角色、`transl_expr` 算法、Clight/Rustlight 语法以及表达式/语句/函数/程序四级翻译均已恢复。

期刊新增内容放在系统基础之后：Static-first 被定位为 Runtime-first 架构上的保守表示选择；scoped struct access 和 fused access 被定位为保留检查语义的局部优化；closure capture 反例和 CaptureSilent refinement 被定位为优化的局部正确性证据，而不是端到端编译器证明。Evaluation 先报告 24 个受跟踪程序中 23 PASS、`vmach` 失败，再报告共同 23 项 performance cohort 的六配置消融。TASE 的 1.70x 因无法与当前协议同口径复核，未用作当前基线。

原稿中需要修正的内容包括：未接入的 Split Tree 不能写成已实现机制；旧 `Ptr` owner/length/cast 描述需按当前 Runtime 更新；“100%/全部通过”和宽泛安全/验证措辞需收窄；旧性能表需用可追溯结果替代。新稿明确区分 Rocq executable definitions、局部 Coq refinement、Runtime 动态检查和尚未证明的 printer/Runtime correspondence。

本轮进一步逐项核对了会议原稿、当前实现与新版正文。Clight/Rustlight
语法、表达式/语句/函数/程序四级翻译、两张系统图、14 个有效 listing 的
技术角色、Algorithm 1 和 `Ptr<T>` 的 alias/offset/lifetime/cast 设计均被保留。
为避免误导，Rustlight listing 被明确标为摘录，Algorithm 1 被明确标为解释性
伪代码；当前 `cexpr_to_pexpr`/`cexpr_to_place`、Heap/Borrowed/Erased owner
和 cast/range 检查以真实实现为准。Rocq 可执行定义不被表述为端到端语义
保持定理。

投稿合规方面，作者、单位和通信邮箱沿用 TASE；Funding、CRediT、利益冲突、
AI 使用和 Data/Code Availability 已正式填写。两个 GitHub 固定 commit 链接
已核验可访问，原始性能数据 ZIP 已列入附件清单，但投稿时仍必须实际上传。

建议导师重点确认三点：（1）系统主体与期刊增量的篇幅和主次是否合适；
（2）Springer 会议章节的具体 LTP/CTS 是否授权向 Elsevier 复用两张改绘图、
算法和 listings——公开政策不足以证明已经获准，必要时须通过 RightsLink 或
book permissions 取得书面许可；（3）在三轮性能数据均为 exploratory 的情况
下，实验主张是否还需进一步收窄。全体作者仍须最终批准稿件、声明、cover
letter 和投稿行为。

最终排版检查仅调整了 Runtime owner、Static-first decision/example 和 fused
conversion 表格的列宽、断行、字号与行距，未改变任何技术结论或数值。最新版
Elsevier 稿为 38 页；引用和交叉引用均已解析，源码 ZIP 可独立编译。TASE
图文复用许可仍在投稿清单中标为作者必须处理的事项。
