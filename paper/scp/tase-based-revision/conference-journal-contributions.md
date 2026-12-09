# 会议版与期刊版贡献对照

| 技术内容 | TASE 2026 会议版 | SCP 扩展 | 证据边界 |
|---|---|---|---|
| Clight→Rustlight | Rocq 中定义的可执行翻译 | 修正实现描述并恢复四级翻译叙事 | 有定义，无端到端 simulation theorem |
| Rustlight IR | 核心表达式/place/类型结构 | 与当前 printer 和扩展决策接口对齐 | printer correctness 未证明 |
| `Ptr<T>` Runtime | Runtime-first 指针表示与动态访问 | 当前 Heap/Borrowed/Erased、cast、range/alignment/borrow 语义的精确说明 | 依赖构造器、翻译器和调用者不变量 |
| Static-first | 无 | allocation-level `StaticDirect` 与 read-only slice，完整 Runtime fallback | 23 candidates 中 5 accepted；无一般 alias proof |
| Scoped struct access | 无 | 受限字段更新使用 scoped Runtime borrow | 工程审计与回归测试；无全局 Coq theorem |
| Fused Checked Access | 无 | 融合派生 offset 与最终 checked access，减少临时 owner clone/drop | 不跳过 bounds/range/alignment/borrow checks |
| Capture-aware refinement | 无 | 可观察 capture 反例、CaptureSilent 条件式抽象 refinement | 局部 Coq 模型；非真实 Rust/OCaml 端到端证明 |
| 实验 | 旧 benchmark 与 1.70x 报告 | 严格 cohort、六配置消融、三轮 23 项复测、profiling | 三轮均为 exploratory，`formal_results=false` |
| 已知失败 | 原文未准确反映 | `vmach` 的 pointer/integer provenance 限制 | 23/24 tested compatibility |
| Split Tree | 原叙述易被理解为系统机制 | 明确未实现；仅作 feasibility/future work | 不列为现有贡献 |

期刊增量的技术主线是“在不放弃原 Runtime fallback 的前提下，引入保守 representation selection 和不削弱动态检查的局部访问优化”，而非替换 Clight2Rust 的翻译器主线。
