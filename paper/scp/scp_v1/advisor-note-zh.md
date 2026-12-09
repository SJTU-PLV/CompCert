# Clight2Rust SCP 新稿导师说明

本稿不是在旧 SCP 文本上继续重写，而是从 TASE 的
`paper/clight2rustlight/main_final.tex` 重新建立。TASE 的研究动机、Clight
与 Rustlight 语法、`Ptr<T>` 设计、mutable aliasing / pointer arithmetic /
lifetime extension 三组案例、系统流程图、四阶段翻译和 Algorithm 1 均直接保留。

只对已由源码或实验确认的事实错误作了修订：生产路径并未接入完整 Split
Tree；Rocq 中存在翻译定义但没有端到端语义保持定理；正确性口径为 24 个受
跟踪程序中 23 PASS、`vmach` 失败；TASE 的 1.70x 与当前协议不可直接比较。

期刊新增内容接在原系统完整介绍之后：保守 Static-first 选择、结构体字段
scoped mutation、Fused Checked Access、closure-capture 风险及局部条件式
Rocq refinement，以及共同 23 项 cohort 上的六配置消融、coverage 和 profiling。
每项新增技术先从原 Runtime 生成代码的具体额外工作讲起，再给方案与 fallback，
避免用术语替代动机。

请重点审阅三点：一是会议原文保留与必要事实修订的界线；二是局部 Coq 证明的
主张是否足够克制；三是三轮均为 `formal_results=false` 的探索性实验是否适合
当前投稿表述。TASE 图文复用许可仍需作者依据出版协议最终确认。

