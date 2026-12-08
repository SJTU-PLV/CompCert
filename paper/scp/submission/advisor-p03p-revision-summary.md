# Clight2Rust SCP 导师审阅稿：P0-3P 修订摘要

## 本轮新增证据

1. **Static-first 覆盖率审计。** 对三轮性能实验的共同 23 项 cohort
   重放现有静态分析诊断，共识别 23 个固定局部数组 allocation candidate：
   5 个采用 native representation，18 个完整回退到 `Ptr<T>` Runtime。
   5 个接受项包括 `sha3` 的 1 个原生局部数组，以及为 `almabench` 和
   `siphash24` 两个只读 slice 参数提供存储的 4 个 caller allocation。
   18 个回退项的 retained primary reason 为
   `CallReceivesAllocation` 16 个、`UnsupportedElementType` 2 个。论文明确
   说明实现只保存一个 primary reason，不能将该表解释成所有潜在拒绝原因的
   多标签统计。91 个 allocation access、18 个 slice access 和 4 个 slice
   call 均为静态 decision 数量，不是动态热点次数。

2. **Static-first 正反例层次。** 现有 regression suite 已覆盖整数/浮点数组、
   多 allocation、重复调用、interior/backward constant offset，以及 escape、
   unknown call、alias、cast、pointer--integer round trip、one-past、范围不足等
   fallback。论文将这些明确标为 synthetic validation，不纳入 23 项性能
   cohort，也不将其表述为独立项目的外部有效性证据。

3. **Fused Access 机制分析。** 使用 macOS `sample` 对 `fftsp`、`sha3`、
   `nbody`、`lists` 做了定向短时采样，并结合既有 P0-3H 消融和生成代码静态
   计数。`fftsp` 中 offset site 从 26 降到 2、receiver clone 从 59 降到
   6，支持“消除立即消费的派生 `Ptr` owner clone/drop”这一机制解释；最终
   `load_from`、`store_from` 和 erased-index check 仍保留。`sha3` 同时体现
   Fused 与 Static-first 的互补性。`nbody` 的收益来自 struct-access，
   `lists` 没有 eligible fused site，二者构成负对照。短时采样只用于定性
   机制核对，不报告 Runtime 子操作的精确周期占比。

## 论文叙事调整

- Introduction 将 **Fused Checked Access、求值/失败顺序和
  CaptureSilent eligibility** 提升为核心技术主线；Static-first 被定位为
  命中范围较窄但具有完整 Runtime fallback 的混合表示选择。
- Abstract 与 Conclusion 压缩了重复的 limitation 列举，保留正面的已支持
  结论，同时继续明确局部 Coq refinement 不是端到端编译器正确性定理。
- Evaluation 新增 evidence-layer 小节，分别界定：24 项固定输入正确性、
  23 项 exploratory 性能、Static-first 静态 coverage/synthetic tests、
  4 项 targeted profiling。
- 性能口径保持不变：Combined+Fused 为 C 的 `8.881×–9.020×`，相对当前
  Runtime-only 的几何平均执行时间降低 `36.74%–37.59%`。两者分别是绝对
  slowdown 与相对优化收益，未作混用。

## 建议导师重点审阅

1. Fused Access 是否已成为足够清晰的期刊版主线，而不是零散工程优化集合。
2. Static-first 仅接受 5/23 allocation candidate 的结果是否需要在正文进一步
   弱化“generality”措辞，或保留为保守 fallback 的证据。
3. 在没有端到端语义保持证明、且三轮实验均为 exploratory 的前提下，当前
   proof boundary 与 empirical claim 是否已达到 SCP 可接受的诚实程度。

本轮未修改编译器、Runtime、Coq、benchmark 或历史实验数据，也未执行新的
完整性能实验。
